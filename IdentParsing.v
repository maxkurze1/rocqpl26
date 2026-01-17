(* Credits:
  The first part of the file is taken from mit-plv [1].
  The original implementation for the conversion of an identifier
  to a string was done by Clément Pit-Claudel [2].

  [1]: https://github.com/mit-plv/coqutil/blob/1f7c323c1dfe96498019e2d9a159337deb1b436e/src/coqutil/Tactics/ident_to_string.v
  [2]: https://github.com/mit-plv/koika/blob/bf45efb383c2babef49852dd9c9e1072fb88adc3/coq/IdentParsing.v*)

  From Stdlib Require String.
  From Ltac2 Require Import Ltac2.
  Import Ltac2.Option Ltac2.Constr Ltac2.Constr.Unsafe.

  Module Import Private.
    Import Lists.List Ascii BinNat.
    Local Ltac2 rec list_constr_of_constr_list xs :=
      match! xs with cons ?x ?xs => x :: list_constr_of_constr_list xs | nil => [] end.
    Local Definition f : ltac:(do 256 refine (ascii->_); exact unit) := ltac:(intros;exact tt).
    Definition app : unit := ltac2:(
      let args := eval cbv in (map (fun n => ascii_of_N (N.of_nat n)) (seq 0 256)) in
      refine (make (App 'f (Array.of_list (list_constr_of_constr_list args))))).
  End Private.

  Ltac2 constr_string_of_string (s : string) :=
    let asciis := match kind (eval red in app) with App _ x => x | _ => Control.throw No_value end in
    let scons := 'String.String in
    let l := String.length s in
    let rec f i :=
      if Int.equal i l then 'String.EmptyString else
      make (App scons (Array.of_list [Array.get asciis (Char.to_int (String.get s i)); f (Int.add i 1)])) in
    f 0.

  Ltac2 constr_string_of_ident (i : ident) := constr_string_of_string (Ident.to_string i).

  (* a marker to make sure we are always matching the correct binder *)
  Module Import IdentToString.
    Inductive ITS := its.
  End IdentToString.

  (* let-statement is necessary to circumvent the problems which occur
      when referring to constructors in matches *)
  (* I somehow couldn't find a way to get rid of this indirection
    I haven't been able to construct a preterm with a given ident in a binding position
    e.g. Notation "a" := ltac2:(... preterm:(let $a : .. := .. ) ...).
    Thus, I am using the custom entry ident_to_string' which directly parses as the preterm that I want *)
  Ltac2 ident_of_let () := match! goal with
    [ n := _ : ITS |- _ ] => constr_string_of_ident n end.
  Notation ident_of_let := ltac2:(let s := ident_of_let () in exact $s) (only parsing).

  Declare Custom Entry ident_to_string'.
  (* This notation basically produces something like `let str : unit := tt in "str"` *)
  Notation "a" := (let a : ITS := its in ident_of_let)
    (in custom ident_to_string' at level 0, a ident, only parsing).
  Notation "a" := (a) (in custom ident_to_string' at level 0, a ident, only printing).

  (* the entry 'ident_to_string' is provided as a utility that can be used in custom Notations;
    it parses an ident and return a clean string
      (i.e. without any additional constructs - the let gets removed beforehand) *)
  Declare Custom Entry ident_to_string.
  Ltac2 zeta_exact (t : preterm) := let t := open_constr:($preterm:t) in
                                    let t := eval cbv zeta in $t in exact $t.
  (* this level of notation exists to clean up the wrapping 'let' construct *)
  Notation "a" := ltac2:(zeta_exact a) (in custom ident_to_string at level 0, a custom ident_to_string', only parsing).
  Notation "a" := (a) (in custom ident_to_string at level 0, a custom ident_to_string', only printing).

  (* this utility notation additionally serves as an example of the custom entry ident_to_string *)
  Notation "'ident_to_string!' a" := (a) (at level 10, a custom ident_to_string, only parsing).

  (* in case [a] cannot be parsed as [custom ident_to_string] (e.g. because of conflicts with other notations)
    this notation may be used to still convert it to a string, although it won't be cleaned up *)
  Notation "'ident_to_string!!' a" := (let a : ITS := its in ident_of_let) (at level 10, a ident, only parsing).
  Notation "'ident_to_string!!!' a b" := (let a : ITS := its in b) (at level 10, a ident, only parsing).

  (* this function is provided as a companion to [ident_to_string!!] in order to clean up the
    generated term at a higher level (i.e. at a higher notation that does not bind [a] directly) *)
  Ltac2 rec clean_ident_to_string (t : constr) :=
    match! t with
    | let a : ITS := its in ?a =>
      let a' := (clean_ident_to_string a) in
      open_constr:($a')
    | ?a ?b =>
      let a' := (clean_ident_to_string a) in
      let b' := (clean_ident_to_string b) in
      open_constr:($a' $b')
    | ?a => open_constr:($a)
    end.
  Ltac2 exact_clean_its (t : constr) :=
    let t' := clean_ident_to_string t in exact $t'.

  Module IdentParsingTest.
    Import Strings.String.
    Open Scope string_scope.
    Definition test := ident_to_string! hello.
    Goal test = "hello". reflexivity. Qed.

    (* test global ident collision *)
    Definition test2 := ident_to_string! test.
    Goal test2 = "test". reflexivity. Qed.
    (* Note: it really is a clean string - without any let/match-statements *)
    (* Print test2 *)

    (* test constructor collision *)
    (* note: this test would make problems when using a match statment for parsing *)
    Inductive test_ind := test_cons1 | test_cons2.
    Definition test3 := ident_to_string! test_cons1.
    Goal test3 = "test_cons1". reflexivity. Qed.

    (* custom notation *)
    Notation "'some_ident:' a" := (a) (at level 0, a custom ident_to_string).
    Definition test4 := some_ident: this_notation_works.
    Goal test4 = "this_notation_works". reflexivity. Qed.

    (* custom notation that parses [a] as constr and fails to produce the correct string *)
    Notation "'some_ident2:' a" := (ident_to_string! a) (at level 0, a constr at level 0, only parsing).
    Definition test5 := some_ident2: this_notation_doesn't_work.
    Fail Definition test5' : test5 = "this_notation_doesn't_work" := eq_refl.

    (* custom notation that works (and parses [a] as constr) *)
    Notation "'ident:' a" := (ident_to_string!! a) (at level 0, a constr at level 0, only parsing).
    Definition test6 := ident: hello_again.
    (* Notice that this term still contains a let statement *)
    (* Print test6. *)
    Goal test6 = "hello_again". reflexivity. Qed.

    (* But we can use a wrapping notation to clean it up *)
    Notation "'ident_pair:(' a1 ',' a2 ')'" := ltac2:(exact_clean_its constr:(pair $preterm:a1 $preterm:a2)) (at level 0, a1 constr, a2 constr, only parsing).
    Definition test7 := ident_pair:( ident:Hello , ident:Again ).
    (* Notice: no let-bindings anymore *)
    (* Print test7. *)
    Goal test7 = ("Hello","Again"). reflexivity. Qed.
  End IdentParsingTest.
