;;; util.lisp --- Utilities

;; Copyright (C) 2010, 2011, 2013, 2016-2017, 2020-2022 Didier Verna

;; Author: Didier Verna <didier@didierverna.net>

;; This file is part of Declt.

;; Permission to use, copy, modify, and distribute this software for any
;; purpose with or without fee is hereby granted, provided that the above
;; copyright notice and this permission notice appear in all copies.

;; THIS SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES
;; WITH REGARD TO THIS SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF
;; MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE AUTHOR BE LIABLE FOR
;; ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES
;; WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN
;; ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF
;; OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THIS SOFTWARE.


;;; Commentary:



;;; Code:

(in-package :net.didierverna.declt.assess)
(in-readtable :net.didierverna.declt)


;; ==========================================================================
;; Introspection
;; ==========================================================================

;; #### NOTE: SB-INTROSPECT:FIND-DEFINITION-SOURCES-BY-NAME may return
;; multiple sources (e.g. if we were to ask it for methods) so we take the
;; first one. This is okay because we actually use it only when there can be
;; only one definition source.

;; #### NOTE: CCL's FIND-DEFINITION-SOURCES returns a list of entries of the
;; form ((TYPE . NAME) SOURCE ...) where SOURCE is either a source note, or
;; directly a file name. Also, CCL may record logical pathnames (e.g. for
;; files loaded from Quicklisp), which would never be EQUAL to the physical
;; ones that ASDF knows about, so we need to translate them.
#+ccl
(defun ccl-source-pathname (sources)
  "Return the physical pathname of the first of CCL's SOURCES, or NIL.
The second value is the position of the toplevel form defining it, if known.
See `source-by-name' for the meaning of positions."
  (when-let* ((source (second (first sources)))
	      (file (if (ccl:source-note-p source)
		      (ccl:source-note-filename source)
		      source)))
    (values (translate-logical-pathname (pathname file))
	    (when (ccl:source-note-p source)
	      (ccl:source-note-start-pos
	       (ccl::source-note-toplevel-note source))))))

;; #### NOTE: there are two situations in which we need to read the toplevel
;; forms of a Lisp file: finding their positions and finding the packages they
;; define. Symbols are then read into a temporary package, so that we don't
;; pollute the ones that we are looking at. This means that IN-PACKAGE forms
;; are not obeyed, but we still need to know about them in order to resolve an
;; unqualified readtable name.
(defun scanning-readtable (&optional readtable)
  "Return a copy of READTABLE (the standard one by default) for scanning files.
In this copy, #. is inert (its form is read but not evaluated)."
  (let ((readtable (copy-readtable readtable)))
    (set-dispatch-macro-character #\# #\.
      (lambda (stream subchar arg)
	(declare (ignore subchar arg))
	(read stream t nil t)
	nil)
      readtable)
    readtable))

(defun scan-toplevel-form (form package)
  "Scan toplevel FORM for changes to the current package or readtable.
PACKAGE is the package current before FORM. Return the one current after it.
If FORM is an IN-READTABLE one, set *READTABLE* accordingly."
  (flet ((formp (name)
	   (and (consp form)
		(symbolp (car form))
		(string= (symbol-name (car form)) name))))
    (cond ((formp "IN-PACKAGE")
	   (or (find-package (second form)) package))
	  ((formp "IN-READTABLE")
	   (let ((name (second form)) (foundp t))
	     (when (eq (symbol-package name) *package*)
	       (multiple-value-setq (name foundp)
		 (find-symbol (symbol-name name) package)))
	     (when-let (readtable (and foundp (find-readtable name)))
	       (setq *readtable* (scanning-readtable readtable))))
	   package)
	  (t package))))

;; #### NOTE: SBCL doesn't reliably give the position of a definition. Some
;; sources have a character offset (actually, a byte offset), but it points to
;; the end of the previous form, and the others have none. However, all of
;; them have the number of the toplevel form, so we find its position by
;; reading the file. The positions are cached for the duration of an
;; assessment (see `assess'), which binds this variable.
#+sbcl
(defvar *toplevel-form-positions* nil
  "A hash table mapping Lisp file pathnames to toplevel form positions.")

#+sbcl
(defun skip-to-form (stream)
  "Skip whitespace, comments and false feature conditionals in STREAM.
Return the position of the next form."
  (loop :for position := (progn (peek-char t stream nil)
				(file-position stream))
	:for char := (read-char stream nil)
	:do (cond ((eql char #\;)
		   (read-line stream nil))
		  ((and (eql char #\#) (eql (peek-char nil stream nil) #\|))
		   (read-char stream)
		   (funcall (get-dispatch-macro-character #\# #\|)
		     stream #\| nil))
		  ((and (eql char #\#)
			(member (peek-char nil stream nil) '(#\+ #\-)))
		   (let* ((sign (read-char stream))
			  (featurep
			    (sb-int:featurep
			     (let ((*package* (find-package :keyword)))
			       (read stream)))))
		     (unless (if (char= sign #\+) featurep (not featurep))
		       (let ((*read-suppress* t))
			 (read stream)))))
		  (t
		   (file-position stream position)
		   (return position)))))

;; #### WARNING: forms are read with the standard readtable, unless the file
;; contains IN-READTABLE forms. Reading stops at the first error, in which case
;; the positions found so far are returned.
#+sbcl
(defun pathname-toplevel-form-positions
    (pathname &aux (*package* (make-package (symbol-name (gensym)) :use nil))
		   (*readtable* (scanning-readtable))
		   (package (find-package :cl-user))
		   (positions (make-array 0 :adjustable t :fill-pointer t)))
  "Return a vector of the positions of Lisp file PATHNAME's toplevel forms."
  (unwind-protect
      (ignore-errors
	(with-open-file (stream pathname :external-format :utf-8)
	  (loop :for position := (skip-to-form stream)
		:for form := (read stream nil stream)
		:until (eq form stream)
		:do (vector-push-extend position positions)
		:do (setq package (scan-toplevel-form form package)))))
    (delete-package *package*))
  positions)

#+sbcl
(defun toplevel-form-position (pathname number)
  "Return the position of the NUMBERth toplevel form in Lisp file PATHNAME."
  (let ((positions (or (when *toplevel-form-positions*
			 (gethash pathname *toplevel-form-positions*))
		       (let ((positions (pathname-toplevel-form-positions
					 pathname)))
			 (when *toplevel-form-positions*
			   (setf (gethash pathname *toplevel-form-positions*)
				 positions))
			 positions))))
    (when (and number (< number (length positions)))
      (aref positions number))))

#+sbcl
(defun sbcl-source-pathname (source)
  "Return the pathname of SBCL's definition SOURCE, or NIL.
The second value is the position of the toplevel form defining it, if known.
See `source-by-name' for the meaning of positions."
  (when-let (pathname (sb-introspect:definition-source-pathname source))
    (values pathname
	    (toplevel-form-position
	     pathname
	     (first (sb-introspect:definition-source-form-path source))))))

;; #### PORTME.
(defun source-by-name (name type)
  "Return source pathname and position for NAMEd object of TYPE.
The position, which may be NIL, is the byte offset in the file of the start of
the toplevel form defining the object."
  #+sbcl
  (when-let (sources (sb-introspect:find-definition-sources-by-name name type))
    (sbcl-source-pathname (first sources)))
  ;; #### NOTE: CCL records setf expanders under the accessor's name.
  #+ccl
  (ccl-source-pathname
   (ccl:find-definition-sources
       (if (and (eq type :setf-expander) (consp name)) (second name) name)
     (ecase type
       (:constant 'ccl::constant)
       (:variable 'variable)
       (:symbol-macro 'ccl::symbol-macro)
       (:setf-expander 'ccl::setf-expander)
       (:method-combination 'method-combination)
       (:type 'type)
       (:structure 'structure)))))

;; #### PORTME.
(defun source-by-object (object)
  "Return OBJECT's source pathname and position.
See `source-by-name' for more information."
  #+sbcl
  (when-let (source (sb-introspect:find-definition-source object))
    (sbcl-source-pathname source))
  ;; #### NOTE: CCL doesn't record the source of structure classes (nor of
  ;; typed structure descriptions) under the object itself, but only under the
  ;; structure's name.
  #+ccl
  (ccl-source-pathname
   (typecase object
     (structure-class
      (ccl:find-definition-sources (class-name object) 'structure))
     (simple-vector
      (ccl:find-definition-sources (ccl::sd-name object) 'structure))
     (otherwise (ccl:find-definition-sources object)))))

(defun source-position-line (pathname position)
  "Return the line number (starting at 1) of POSITION in file PATHNAME.
POSITION is a byte offset, as returned by `source-by-name'. Return NIL if
POSITION is NIL or beyond the end of the file."
  (when (and pathname position)
    (with-open-file (stream pathname :element-type '(unsigned-byte 8))
      (let ((bytes (make-array position :element-type '(unsigned-byte 8))))
	(when (= (read-sequence bytes stream) position)
	  (1+ (count (char-code #\Newline) bytes)))))))

;; #### PORTME.
(defun variable-kind (symbol)
  "Return SYMBOL's variable kind.
Only :constant, :special, and :macro (for symbol macros) are of interest."
  #+sbcl
  (sb-int:info :variable :kind symbol)
  #+ccl
  (cond ((constantp symbol) :constant)
	((ccl::proclaimed-special-p symbol) :special)
	((nth-value 1 (macroexpand-1 symbol)) :macro)))

;; #### PORTME.
(defun setf-expander (symbol)
  "Return SYMBOL's setf expander, or NIL.
A short form expander is a list the CAR of which is the name of its update
function."
  #+sbcl
  (sb-int:info :setf :expander symbol)
  ;; #### NOTE: for the short form of DEFSETF, CCL only stores the name of the
  ;; update function, so we wrap it in a list.
  #+ccl
  (let ((expander (ccl::%setf-method symbol)))
    (if (and expander (symbolp expander)) (list expander) expander)))

;; #### NOTE: recent versions of CCL keep the lambda list of a compiler macro,
;; a type, a long form setf expander, or a long form method combination, as
;; written, with the expander function that the definition creates. Older
;; versions don't, in which case we have nothing better than NIL: CCL:ARGLIST
;; would only return the arguments of the expander function itself. As SBCL
;; does, we remove the &whole and &environment parameters.
#+ccl
(defun recorded-lambda-list (function)
  "Return the lambda list recorded with expander FUNCTION, or NIL."
  (when (typep function 'ccl:compiled-lexical-closure)
    (setq function (ccl::closure-function function)))
  (let ((lambda-list (getf (ccl::%lfun-info function) 'ccl::arglist '%none)))
    (unless (eq lambda-list '%none)
      (do ((tail lambda-list (cdr tail))
	   (result '()))
	  ((atom tail) (nreconc result tail))
	(if (member (car tail) '(&whole &environment))
	  (setq tail (cdr tail))
	  (push (copy-tree (car tail)) result))))))

;; #### PORTME.
(defun function-lambda-list (function)
  "Return FUNCTION's lambda list.
FUNCTION may be a function, a generic function, or a macro function."
  #+sbcl
  (sb-introspect:function-lambda-list function)
  ;; #### WARNING: CCL only keeps the lambda lists of macros (by name) and
  ;; generic functions. For ordinary functions, it reconstructs one from the
  ;; compiled code (which loses default values, and supplied-p parameters),
  ;; unless the definition was saved, which happens when the code is compiled
  ;; with CCL:*SAVE-DEFINITIONS* (or CCL:*FASL-SAVE-DEFINITIONS* for files)
  ;; set to T. For compiler macros, we only get it from recent versions of
  ;; CCL (see `recorded-lambda-list').
  #+ccl
  (let ((name (ccl:function-name function)))
    (cond ((and (consp name) (eq (first name) 'compiler-macro-function))
	   (recorded-lambda-list function))
	  ((and (symbolp name) (eq function (macro-function name)))
	   (values (ccl:arglist name)))
	  (t
	   (let ((expression (function-lambda-expression function)))
	     (if (and (consp expression) (eq (first expression) 'lambda))
	       (second expression)
	       (values (ccl:arglist function))))))))

;; #### PORTME.
(defun function-declared-type (name)
  "Return the type specifier proclaimed for function NAME, or NIL.
NAME may be a symbol or a SETF function name. Derived types are ignored."
  #+sbcl
  (when (eq (sb-int:info :function :where-from name) :declared)
    (sb-kernel:type-specifier (sb-int:info :function :type name)))
  #+ccl
  (ccl::proclaimed-ftype name))

;; #### PORTME.
(defun combination-by-name (name)
  "Return the method combination object for NAME, or NIL.
This object represents the method combination as a general entity, as opposed
to any of its instantiations with specific options."
  #+sbcl
  (gethash name sb-pcl::**method-combinations**)
  ;; #### NOTE: in CCL, this is an information vector, except for the standard
  ;; method combination, which doesn't have any (and is a regular instance).
  #+ccl
  (if (eq name 'standard)
    ccl::*standard-method-combination*
    (ccl::method-combination-info name)))

;; #### NOTE: CCL's structure descriptions (CCL::SD-... accessors) are used for
;; both typed and CLOS structures. They don't have a dedicated object
;; representing a slot, and the reader names are kept in a separate list, so
;; we reconstruct slot descriptions for them.
#+ccl
(defun structure-slots (description)
  "Return structure DESCRIPTION's slots.
Each slot is a list of the form (NAME TYPE READER-NAME)."
  (mapcar (lambda (slot reader-name)
	    (list (ccl::ssd-name slot) (ccl::ssd-type slot) reader-name))
      ;; Typed structures may have an extra slot for their name, which is
      ;; identified by a number instead of a symbol.
      (remove-if-not #'symbolp (ccl::sd-slots description)
		     :key (lambda (slot) (ccl::ssd-name slot)))
    (ccl::sd-refnames description)))




;; ==========================================================================
;; ASDF
;; ==========================================================================

(defun reorder-dependency-def (dependency-def)
  "Reorder information in DEPENDENCY-DEF so that the system is always first.
More specifically:
- simple component names are returned as-is,
- :version expressions are returned as (system :version version-specifier),
- :feature expressions are returned as (... :feature feature-expression),
- :require expressions are returned as (system :require).

Note that because a feature expression is defined recursively, the first
element in the reordered list may be another reordered sub-list rather than a
simple component name directly. In any case, the system name will always be
in the deepest first position."
  (typecase dependency-def ;; RTE to the rescue!
    (list (ecase (car dependency-def)
	    (:feature
	     (list (reorder-dependency-def (third dependency-def))
		   :feature (second dependency-def)))
	    (:version
	     (list (second dependency-def)
		   :version (third dependency-def)))
	    (:require
	     (list (second dependency-def) :require))))
    (otherwise dependency-def)))

(defun reordered-dependency-def-system (reordered-dependency-def)
  "Extract the system name from REORDERED-DEPENDENCY-DEF.
See `reorder-dependency-def' for more information."
  (typecase reordered-dependency-def
    (list (reordered-dependency-def-system (car reordered-dependency-def)))
    (otherwise reordered-dependency-def)))




;; ==========================================================================
;; Miscellaneous
;; ==========================================================================

(defun one-liner-p (string)
  "Return T if STRING is non empty and does not span multiple lines."
  (and string (not (or (zerop (length string)) (find #\Newline string)))))


;; #### NOTE: the functions below are relatively robust, without using the
;; whole regexp artillery.
(defun validate-email
    (string
     &aux (string (string-trim '(#\Space #\Tab) string))
	  (@-position (position #\@ string)))
  "Check that STRING is of the form nonblank@nonblank, after trimming.
Return that string, or issue a warning and return NIL."
  (if (and @-position (> @-position 0) (< @-position (1- (length string))))
    string
    (warn "Invalid email address: ~A." string)))

(defun parse-contact-string
    (string &aux (pos-< (position #\< string)) (pos-> (position #\> string)))
  "Parse STRING of the form \"My Name <my@address>\".
Both name and address are optional. If only an address is provided, the angle
brackets may be omitted.
If neither a name nor an address can be extracted, return NIL. Otherwise,
return the list (\"My Name\" . \"my@address\"). In such a case, either the CAR
or the CDR may be null, but not both."
  (when (one-liner-p string)
    (cond ((and pos-< pos-> (< pos-< pos->))
	   (let ((name (if (zerop pos-<)
			 ""
			 (string-trim '(#\Space #\Tab)
				      (subseq string 0 (1- pos-<)))))
		 (email (validate-email (subseq string (1+ pos-<) pos->))))
	     (when (zerop (length name)) (setq name nil))
	     (when (or name email) (cons name email))))
	  ((position #\@ string)
	   (let ((email (validate-email string) ))
	     (when email (cons nil email))))
	  (t
	   (let ((name (string-trim '(#\Space #\Tab) string)))
	     (unless (zerop (length name)) (list name)))))))

(defun |parse-contact(s)| (|contact(s)|)
  "Parse CONTACT(S) as either a contact string, or a list of such.
Return a list of parsed contacts. See `parse-contact-string' for more
information."
  (when (stringp |contact(s)|) (setq |contact(s)| (list |contact(s)|)))
  (remove nil
	  (mapcar #'parse-contact-string
	    (remove-duplicates |contact(s)| :from-end t :test #'string=))))

;;; util.lisp ends here
