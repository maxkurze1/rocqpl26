From Stdlib Require Import Bool Nat String List Lia.
Import ListNotations.
Open Scope string_scope.

From Tutorial Require Import IdentParsing.

Inductive type : Type :=
  | unit_t
  | bits_t (sz: nat)
  | enum_t (sig: list string)
  | struct_t (sig: list (string * type))
  | array_t (τ: type) (len: nat).

From Stdlib Require Vector.

(* Rocq Types representing the behaviour of the corresponding MiniKoika type *)
Fixpoint type_denote τ : Type :=
  match τ with
  | unit_t => unit
  | bits_t sz => {i : nat | i < 2^sz}
  | enum_t sig => {i : nat | i < length sig}
  | struct_t sig => fold_right (fun '(nm,τ') acc => type_denote τ' * acc)%type unit sig
  | array_t τ' len => Vector.t (type_denote τ') len
  end.
Coercion type_denote : type >-> Sortclass.

(* 'd' -> decimal literals *)
(* Most problems regarding annoying higher order types can be hidden by automation.
 * For example: it's not necessary to explicitly/manually proof that a given number can
 * actually be represented in the given bit-length. We can automate such proofs using lia.
 *)
Notation "sz 'd num" := (exist _ num (ltac:(cbn;lia) : num < 2^sz)) (at level 0).

Example example_bits   : bits_t 8 := 8'd4.
Example example_unit   : unit_t := tt.
Example example_struct : struct_t [("a", bits_t 4); ("b", bits_t 6)] := (4'd2, (6'd8, tt)).


(* This tutorial presents a simplified version of the Koika language
 * (called "MiniKoika"). In this language every syntax element is an
 * expression (termed "action").
 *
 * This language definition is intrinsically typed, which means that every
 * well-typed Rocq term of type `action` represents a well-type Koika
 * program. I.e. whenever one constructs a koika abstract syntax tree (AST)
 * in Rocq it may not contain:
 * 1. (koika-)type mismatches
 * 2. invalid (koika-)variable references (e.g. out of scope / undeclared idents)
 *
 * To ensure these properties, every syntax element carries additional
 * information, called 'attributes', about the koika language on the
 * Rocq type level. Specifically, these attribute are defined in a manner
 * s.t. Rocq's type checker verifies their validity and thereby also checks
 * the semantics of the koika language.
 *
 * For the above properties this is realized by:
 * 1. attaching a koika 'type' (ret) to every syntax element and being specific
 *    about the type when defining constructs/operator (e.g. the If-condition
 *    has to be 'bits_t 1' or the operands of an Add need to have the same size)
 * 2. attaching a list of all identifiers (v_ctx) that are in scope to each element
 *    and forcing variable references / assignments to prove that their ident. is
 *    part of that list. Also note how this list is modified by the binding
 *    construct. (The remainder of this tutorial will refer to `v_ctx` as
 *    'variable context' or 'scope')
 *)
Inductive action {v_ctx : list (string * type)} : forall ret : type, Type :=
  | Fail tau                                 : action tau
  | Var (v: string) {tau: type}
    (Hin: In (v, tau) v_ctx)                   : action tau
  | Const (tau: type)
    (cst: type_denote tau)                   : action tau
  | Assign (v: string) {tau: type}
    (Hin: In (v, tau) v_ctx)
    (ex    : action                  tau )   : action unit_t
  | Seq {tau1 tau2}
    (a1    : action                  tau1)
    (a2    : action                  tau2)   : action tau2
  | Bind {tau tau'} (v: string)
    (ex    : action                  tau )
    (body  : @action ((v, tau)::v_ctx) tau') : action tau'
  | If {tau}
    (cond  : action          (bits_t   1))
    (tr fl : action                  tau )   : action tau
  (* arith *)
  | Add {sz}
    (a1 a2 : action          (bits_t  sz))   : action (bits_t sz)
  | Mul {sz}
    (a1 a2 : action          (bits_t  sz))   : action (bits_t sz)
  (* bit vector operations *)
  | Concat {sz1 sz2}
    (a1    : action          (bits_t sz1))
    (a2    : action          (bits_t sz2))   : action (bits_t (sz1 + sz2))
  (* bool *)
  | Lt {sz}
    (a1 a2 : action          (bits_t  sz))   : action (bits_t 1)
  | Eq {tau}
    (a1 a2 : action                  tau )   : action (bits_t 1)
  | Neg
    (a : action              (bits_t   1))   : action (bits_t 1)
  .
Arguments action : clear implicits.

(* To give you a feeling of the language, here are some simple example terms
 * together with a 'pretty-printed' representation (in comments) for easier comprehension
 *)

(* This term will always trigger an abort *)
(* <{ fail }> *)
Example example_fail : action [] unit_t :=
  Fail unit_t.

(* This term shows an example variable reference *)
(* <{ a }> *)
Example example_var  : action [("a", bits_t 2)] (bits_t 2) :=
  Var "a" (in_eq ("a", bits_t 2) []).

(* Another variable reference which accesses a variable which is futher
 * down in the scope *)
(* <{ b }> *)
Example example_var2 : action [("a", bits_t 2); ("b", unit_t)] (unit_t) :=
  Var "b" (in_cons ("a", bits_t 2) ("b", unit_t) [("b", unit_t)] (in_eq ("b", unit_t) [])).

(* A simple arithmetic example showing an addition *)
(* <{ 2'd0 + 2'd1 }> *)
Example example_add  : action [] (bits_t 2) :=
  Add (Const (bits_t 2) 2'd0) (Const (bits_t 2) 2'd1).

(* <{ if 1'd0
        then fail
        else 8'd1 }> *)
Example example_if   : action [] (bits_t 8) :=
  If (Const (bits_t 1) 1'd0) (Fail (bits_t 8)) (Const (bits_t 8) 8'd1).

(* <{ 4'd0 ++ 2'd0 }> *)
(* Note how this example type checks! We will return to it later. *)
Example example_concat : action [] (bits_t 6) :=
  (Concat (Const (bits_t 4) 4'd0) (Const (bits_t 2) 2'd0)).

(* Here is also a slightly more complex example, combining multiple constructs *)
(* if a < b
    then a
    else b *)
Example example_min  : action [("a", bits_t 8); ("b", bits_t 8)] (bits_t 8) :=
  If (Lt
        (Var "a" (in_eq ("a", bits_t 8) [("b", bits_t 8)]))
        (Var "b" (in_cons ("a", bits_t 8) ("b", bits_t 8) [("b", bits_t 8)] (in_eq ("b", bits_t 8) []))))
    (Var "a" (in_eq ("a", bits_t 8) [("b", bits_t 8)]))
    (Var "b" (in_cons ("a", bits_t 8) ("b", bits_t 8) [("b", bits_t 8)] (in_eq ("b", bits_t 8) []))).

(* ↑ That term already looks quite blown up, and it was definitely unpleasant to write.
 * So we absolutely need a way to automatically infer these member proofs. Looking at the
 * variable context `[("a", ...); ("b", ...)]` it seems quite obvious that `"a"` and `"b"`
 * are in scope, so at least for these trivial cases it should be easy to automate, right?
 *
 * Fortunately, as a byproduct of writing our syntax in an intrinsically typed style we do not
 * only 'inherit' the type checking capabilities of Rocq but also parts of its type inference.
 *
 * Thus we can first of all rewrite the `example_var2` s.t. it reads a bit easier.
 *)

Example example_var3 : action [("a", bits_t 2); ("b", unit_t)] _ :=
  Var "b" (in_cons _ _ _ (in_eq _ _)).

(* Note that we didn't even have to specify the return type of this expression, Rocq just inferred
 * that type for us from the type of the variable reference, which in turn infers its type from the
 * given variable scope.
 *
 * Alright, now to get some real automation one might consider to use type classes to infer these
 * containment proofs as suggested in the previous experience report
 * https://people.csail.mit.edu/bthom/coqpl21.pdf
 *)
(* Existing Class In.
Existing Instance in_cons.
Existing Instance in_eq. *)
Class VarInCtx v τ (Γ : list (string * type)) := var_in_ctx : In (v,τ) Γ.
Hint Mode VarInCtx + - + : typeclass_instances.
Instance VarInCtxHd v τ Γ : VarInCtx v τ ((v,τ)::Γ) := in_eq _ _.
Instance VarInCtxTl v τ v' τ' Γ : VarInCtx v τ Γ -> VarInCtx v τ ((v',τ')::Γ) := in_cons _ _ _.
(* Arguments var_in_ctx {v τ Γ} {VarInCtx} : assert. *)

(* Note, how this approach relieves us from constructing the proof of 'in_eq' and 'in_cons'
 * invocations - which makes our code easier to write and easier to maintain (consider
 * adding another variable at the top of the scope) *)
Example example_var4 : action [("a", bits_t 2); ("b", unit_t)] _ :=
  Var "b" var_in_ctx.
Example example_var5 : action [("a", bits_t 2); ("b", unit_t)] _ :=
  Var "a" var_in_ctx.


(* Example example_var6 : action [("a", bits_t 2); ("b", bits_t 2); ("c", bits_t 4)] _ :=
  (Add (Const (bits_t 4) 4'd0) (Concat (Var "a" var_in_ctx) (Var "b" var_in_ctx))). *)

(* However, as Rocq's typeclass inference only runs after the main type checking is done
 * this might lead to unification errors.
 *
 * Consider the following example:
 *)
(* Set Typeclasses Debug. *)

(* Example example_var6 : action [("a", bits_t 2); ("b", bits_t 2)] _ :=
  (Add (Concat (Var "a" _) (Var "b" _)) (Const (bits_t 4) 4'd0)). *)

(* To understand where this error came from, we need to take a closer look at the
 * nitty gritty details of Rocq's type checking.
 *
 * In case you don't have the time to work through this example, you may skip
 * it by taking the following intuition and jump to the conclusion:
 *  The first subterm (Concat _ _) is inferred to have some unknown (koika-)type
 *  `bits_t (?sz_a + ?sz_b)`. This type remains unknown because the type class
 *  will only infere it after type checking is done. Then this term needs unify
 *  with the type of the the second subterm `bits_t 4`, because the addition
 *  requires both bit-vectors to have the same length. However, as ?sz_a and ?sz_b
 *  are unknown, Rocq cannot unify both types, which produces the error.
 *
 * ================================ SKIP HERE ================================
 *
 * Now comes the more complete examination of this example:
 *
 * Rocq's type checker can be understood as a DFS traversal of the term's AST.
 * I.e. it first considers the innermost leftmost term. (Note: theoretically that is `"a"`,
 * but for simplicity I consider the whole term `(Var _ (var_in_ctx "a")` as one)
 *
 * Now, to introduce their existential variables, suppose `Add` and `Concat` have the following types:
 *   `Add    .. ..` has type `action ?v_ctx4 (bits_t ?sz3)`
 *   `Concat .. ..` has type `action ?v_ctx3 (bits_t (?sz1 + ?sz2))`
 *
 *
 * Then Rocq type checker does the following deductions:
 * 1. `(Var _ (var_in_ctx "a")` is of type `action ?v_ctx1 ?tau1`
 * 1.1. because it is a 1st argument of `Concat` its type must unify with `action ?v_ctx3 (bits_t ?sz1)`
 *      -> unification success: `action ?v_ctx3 (bits_t ?sz1)`
 *
 * 2. `(Var _ (var_in_ctx "b")` is of type `action ?v_ctx2 ?tau2`
 * 2.1. because it is a 2nd argument of `Concat` its type must unify with `action ?v_ctx3 (bits_t ?sz2)`
 *      -> unification success: `action ?v_ctx3 (bits_t ?sz2)`
 *
 * 3. `(Concat .. ..)`          is of type `action ?v_ctx3 (bits_t (?sz1 + ?sz2))`
 * 3.1. because it is a 1st argument of `Add`    its type must unify with `action ?v_ctx4 (bits_t ?sz3)`
 *      -> unification success: `action ?v_ctx4 (bits_t (?sz1 + ?sz2))`
 *
 * 4. `(Const (bits_t 4) 4'd0)` is of type `action ?v_ctx5 (bits_t 4)`
 * 4.1. because it is a 2nd argument of `Add`    its type must unify with `action ?v_ctx4 (bits_t (?sz1 + ?sz2))`
 *      -> unification failure
 *
 * At this point unification fails because it is not possible to reduce the terms `(S (S (S (S O))))`
 * and `(add ?sz1 ?sz2)` but they don't match syntactically either.
 *
 * ================================ CONTINUE HERE ================================
 *
 * To solve this problem we need to make sure that the return types of variable references are known
 * during type checking. In that case it would have been possible to unify `bits_t (add 2 2)` and `bits_t 4`
 * by reduction.
 * However, to achieve this we need to solve 2 other issues:
 *
 * 1. type classes evaluate too late, so we need an alternative automation which is evaluated earlier
 *
 * 2. during the type checking of the subterms of the variable references, the variable context
 *    is not even known, it is only represented by the existentials `?v_ctx1` and `?v_ctx2`. So,
 *    we need to make sure that the context is propagated beforehand.
 *
 * Note:
 *   The 2. problem might seem a bit artificial as the context `[("a", bits_t 2); ("b", bits_t 2)]`
 *   is given explicitly here (and therefore could also have been specified elsewhere), however
 *   the exact same issue arises when using the `Bind` construct instead. The way is it defined it
 *   won't propagate its bound identifier, because Rocq would first type check the construct's body on
 *   its own and only then verify that both variable contexts align.
 *
 * To solve these issues this tutorial proposes two solutions:
 *
 * 1. A variable proof automation based on ltac/ltac2 instead of type classes, because ltac is evaluated
 *    during the type checking phase
 * 2. A modification of the type checking order based on bidirectionality hints, which allow the variable
 *    scope to be propagated/unified first
 *)

(* First, let's build some simple ltac tactic that constructs the containment proofs *)
Ltac var_in_ctx := auto using in_cons, in_eq.

(* And verify that it works as intendet *)
Example example_ltac1 : exists tau, In ("b", tau) [("a", bits_t 2); ("b", unit_t)].
  eexists. var_in_ctx. Defined.
Example example_ltac2 : exists tau, In ("a", tau) [("a", bits_t 2); ("b", unit_t)].
  eexists. var_in_ctx. Defined.

(* Also note how this automation fails when used in an AST *)
Fail Example example_var4_ltac : action [("a", bits_t 2); ("b", unit_t)] _ :=
  Var "b" ltac:(var_in_ctx).
(*
 * The ltac-in-term is evaluated at the time when normally the subterm at its place
 * would be type checked. For that the 'expected type' of the term is used as
 * the ltac goal.
 *
 * As mentioned earlier, subterms are first checked from left to right and only as
 * a last step their type is unified with the outer context. For this example that means
 * the proof goal presented to our tactic is solely derived from the signature of
 * `Var` and the knowledge obtained from typing `"b"`. Specifically, the goal looks like:
 *
 * `In ("b", ?tau) ?v_ctx`
 *
 * The 'outer context' (here the type annotation `action [...] _`) is only considered later.
 * Thus, our tactic simply chooses `in_eq : In ("b", ?tau) (("b",?tau) :: ?v_ctx')` to construct
 * the proof. Which then fails to unify once the context actually is considered.
 *
 * Consequently, to build the correct proof term, the scope needs to be known when the ltac
 * is evaluated and for that we use bidirectionality hints.
 *
 * Using these hints one may influence the order in which Rocq type checks a term.
 * In detail, they specify at which point the type checker should unify with the
 * expected type/outer context before checking further subterms.
 *
 * By specifying the hint `&` in front of all arguments we make sure that the
 * expected type, and therefore the expected variable context is always unified
 * before any subterm is type checked.
 *)
Arguments Fail   & {v_ctx} tau                  : assert.
Arguments Var    & {v_ctx} v {tau} Hin          : assert.
Arguments Const  & {v_ctx} tau cst              : assert.
Arguments Assign & {v_ctx} v {tau} Hin ex       : assert.
Arguments Seq    & {v_ctx} {tau1 tau2} a1 a2    : assert.
Arguments Bind   & {v_ctx} {tau tau'} v ex body : assert.
Arguments If     & {v_ctx} {tau} cond tr fl     : assert.
Arguments Add    & {v_ctx} {sz} a1 a2           : assert.
Arguments Mul    & {v_ctx} {sz} a1 a2           : assert.
Arguments Concat & {v_ctx} {sz1 sz2} a1 a2      : assert.
Arguments Lt     & {v_ctx} {sz} a1 a2           : assert.
Arguments Eq     & {v_ctx} {tau} a1 a2          : assert.
Arguments Neg    & {v_ctx} a                    : assert.

(* And it works! *)
Example example_var4_ltac : action [("a", bits_t 2); ("b", unit_t)] _ :=
  Var "b" ltac:(var_in_ctx).


Example example_var6 : action [("a", bits_t 2); ("b", bits_t 2); ("c", bits_t 4)] _ :=
  (Add (Concat (Var "a" ltac:(var_in_ctx)) (Var "b" ltac:(var_in_ctx))) (Const (bits_t 4) 4'd0)).

(*
 * Now, the tactic actually receives the goal `In ("b",?tau) [("a", bits_t 2); ("b", unit_t)]`
 * which contains enough information to construct the right proof
 *)

(*
 * And even the example which previously failed with type classes successfully checks now
 *)
Example example_var6_ltac : action [("a", bits_t 2); ("b", bits_t 2)] _ :=
(Add (Concat (Var "a" ltac:(var_in_ctx)) (Var "b" ltac:(var_in_ctx))) (Const (bits_t 4) 4'd0)).


(*
 * If you are interest in the difference compared to the previous deep dive,
 * we provide a detailed description of the new unification order here, which may also be
 * skipped again.
 *
 * ================================ SKIP HERE ================================
 *
 * Now with bidirectionality hints the type checking goes as follows:
 *
 * Again, suppose `Add` and `Concat` have the following types:
 *   `Add    .. ..` has type `action ?v_ctx4 (bits_t ?sz3)`
 *   `Concat .. ..` has type `action ?v_ctx3 (bits_t (?sz1 + ?sz2))`
 *
 * Now Rocq does the following:
 * 1. !bidirectionality hint! unify the type of `Add .. ..` with its expected type
 *    i.e. unify `action ?v_ctx4 (bits_t ?sz3)` with `action [("a", bits_t 2); ("b", bits_t 2)] ?tau`
 *    -> unification success: `action [("a", bits_t 2); ("b", bits_t 2)] (bits_t ?sz3)`
 *
 * 2. !bidirectionality hint! unify the type of `Concat .. ..` with its expected type
 *    i.e. unify `action ?v_ctx3 (bits_t (?sz1 + ?sz2))` with `action [("a", bits_t 2); ("b", bits_t 2)] (bits_t ?sz3)`
 *    -> unification success: `action [("a", bits_t 2); ("b", bits_t 2)] (bits_t (?sz1 + ?sz2))`
 *
 * 3. !bidirectionality hint! unify the type of `Var "a" ..` with its expected type
 *    i.e. unify `action ?v_ctx1 ?tau1` with `action [("a", bits_t 2); ("b", bits_t 2)] (bits_t ?sz1)`
 *    -> unification success: `action [("a", bits_t 2); ("b", bits_t 2)] (bits_t ?sz1)`
 *
 * 3.1. type check `Var "a" .. : action [("a", bits_t 2); ("b", bits_t 2)] (bits_t ?sz1)`
 * 3.1.1. run ltac with goal: `In ("a", bits_t ?sz1) [("a", bits_t 2); ("b", bits_t 2)]`
 *        -> solves goal + unifies `?sz1` with `2`
 *
 * 4. !bidirectionality hint! unify the type of `Var "b" ..` with its expected type
 *    i.e. unify `action ?v_ctx2 ?tau2` with `action [("a", bits_t 2); ("b", bits_t 2)] (bits_t ?sz2)`
 *    -> unification success: `action [("a", bits_t 2); ("b", bits_t 2)] (bits_t ?sz2)`
 *
 * 4.1. type check `Var "b" .. : action [("a", bits_t 2); ("b", bits_t 2)] (bits_t ?sz2)`
 * 4.1.1. run ltac with goal: `In ("b", bits_t ?sz2) [("a", bits_t 2); ("b", bits_t 2)]`
 *        -> solves goal + unifies `?sz2` with `2`
 *
 * 5. !bidirectionality hint! unify the type of `Const .. ..` with its expected type
 *    i.e. unify `action ?v_ctx5 ?tau3` with `action [("a", bits_t 2); ("b", bits_t 2)] (bits_t (2 + 2))`
 *    -> unification success: `action [("a", bits_t 2); ("b", bits_t 2)] (bits_t (2 + 2))`
 *
 * 5.1. type check `Const (bits_t 4) 4'd0 : action [("a", bits_t 2); ("b", bits_t 2)] (bits_t (2 + 2))`
 *      -> success
 *
 * Note how it differes from the procedure without hints:
 *   Now during the type check of the variable references 3.1 and 4.1 the exact variable context is known.
 *   Additionally, the last check for the type of `Const .. ..` now passes because the exact value of
 *   `bits_t (2 + 2)` is known at unification time.
 *
 * ================================ CONTINUE HERE ================================
 *)

(*
 * But, note how checking breaks when swapping the operands of the `Add` operation
 *)
Fail Example example_var6_swapped : action [("a", bits_t 2); ("b", bits_t 2)] _ :=
  (Add (Const (bits_t 4) 4'd0) (Concat (Var "a" ltac:(var_in_ctx)) (Var "b" ltac:(var_in_ctx)))).

(* Unfortunately, bidirectionality hints do not only solve problems, they also introduce new ones.
 * Also consider the following failing example (and please verify again that it is the exact same
 * term as `example_concat` which already worked earlier):
 *)
Fail Example example_concat' : action [] (bits_t 6) :=
 (Concat (Const (bits_t 4) 4'd0) (Const (bits_t 2) 2'd0)).

(*
 * The problem in these snippets comes from the (koika) return type instead of the variable context
 *
 * In detail, the bidirectionality hint causes the return value to be unified too early.
 * I.e. the first step that Rocq does is to unify the type of `Concat .. ..` with its expected type.
 * (precisely: `action ?v_ctx (bits_t (?sz1 + ?sz2))` with `action [] (bits_t 6)`)
 *
 * However, we actually don't want the whole type to be unified, we only wanted this unification
 * for the variable context, not for the return type. Instead, we would prefer the return type
 * to be inferred from the subterms first and unified with its expectation only as a last step
 * (i.e. we want our (koika) return type checking/inferrence to behave just like Rocq's type checker).
 *
 * Abstracting, our problem a bit further, one could say that Rocq's type checking operates bottom-up,
 * which contrasts with our variable context that should be propagated top-down, while keeping the
 * return type unification bottom-up.
 *)

Definition delay_tau_uni' {Γ τᵢ τₒ} (a : @action Γ τᵢ) (H : τᵢ = τₒ) : @action Γ τₒ :=
  match H with eq_refl => a end.
Arguments delay_tau_uni' & {Γ τᵢ τₒ} a H : assert.
Notation delay_tau_uni a := (delay_tau_uni' a eq_refl).

Example example_concat' : action [] (bits_t 6) :=
  delay_tau_uni (Concat (Const (bits_t 4) 4'd0) (Const (bits_t 2) 2'd0)).

From Ltac2 Require Import Ltac2 Constr.
Ltac2 pretype_with_typ (t : constr) (e : preterm) :=
  Pretype.pretype Pretype.Flags.open_constr_flags_with_tc (Pretype.expected_oftype t) e.


Notation delay_tau_uni'' a := ltac2:(
  match! goal with [|- @action ?Γ ?τ] =>
    let tau := '(_) in
    let et := pretype_with_typ '(@action $Γ $tau) a in
    exact $et end).


Example example_concat'' : action [] (bits_t 6) :=
  delay_tau_uni'' (Concat (Const (bits_t 4) 4'd0) (Const (bits_t 2) 2'd0)).


(* solution: delay_tau_uni *)



(*  *)
(* Bonus material *)
(* ============================================================ *)
(* Bonus: ltac2 term cleanup for delay_tau_uni *)
(* Bonus: ltac2 solution for 2. problem *)
(* Bonus: notations for parsing - using the orginal ident_to_string trick *)
(* Bonus: cleanup for that ↑ *)






