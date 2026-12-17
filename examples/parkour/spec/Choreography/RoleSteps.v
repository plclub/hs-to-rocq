From Stdlib Require Import Lists.List.
From Stdlib Require NArith.BinNat.
From ITree Require Import ITree.
Require Import Parkour.Symbol Control.Monad.Tree.
From ParkourTheories Require Import Semantics.LocalEffects
  Choreography.PendingDeliveries Choreography.Occurrences.
Require Choreography.Choreo2.
Import Choreography.Choreo2
  (At, Mk_At, unAt, Unwrap, Choreo, Locally, Comm, Cond).
Import ListNotations.

Definition off_at {X l p} (h : l <> p) : At X l p :=
  match @Parkour.Symbol.decide l p MkSSymbol MkSSymbol with
  | Proved e => False_rect _ (h e)
  | Disproved dpf => Mk_At (fun pf => GHC.Base.absurd (dpf pf))
  end.

Definition here_at {X p} (x : X) : At X p p := Mk_At (fun _ => x).
Definition owner_unwrap (p : Symbol) : Unwrap p p :=
  fun X v => unAt v eq_refl.

Section Source.
Context {M E : Type -> Type} {Store : Type}.
Variable model : local_model M E Symbol Store.
Variable roles : list Symbol.

(* Each role has its own cursor, including each live App branch. A Bind
   continuation is retained as an actual Gallina function, never guessed. *)
Inductive cursor (p : Symbol) : Type -> Type :=
| Code : forall X, occurrence -> Choreo M p X -> cursor p X
| Returned : forall X, X -> cursor p X
| Local : forall X, occurrence -> itree E X -> cursor p (At X p p)
| Seq : forall X Y, occurrence -> cursor p X ->
    (X -> Choreo M p Y) -> cursor p Y
| Fork : forall X Y, cursor p (X -> Y) -> cursor p X -> cursor p Y.
Arguments Code {p X} _ _.
Arguments Returned {p X} _.
Arguments Local {p X} _ _.
Arguments Seq {p X Y} _ _ _.
Arguments Fork {p X Y} _ _.

(* Finite pure bookkeeping. These rules do not assert progress. *)
Inductive silent {p} : forall X, cursor p X -> cursor p X -> Prop :=
| SPure X o (x : X) : silent X (Code o (Pure x)) (Returned x)
| SBind X Y o (t : Choreo M p X) (k : X -> Choreo M p Y) :
    silent Y (Code o (Bind t k)) (Seq o (Code (child o BindPrefix) t) k)
| SApp X Y o (f : Choreo M p (X -> Y)) x :
    silent Y (Code o (App f x))
      (Fork (Code (child o AppFunction) f) (Code (child o AppArgument) x))
| SSeq X Y o (x : X) (k : X -> Choreo M p Y) :
    silent Y (Seq o (Returned x) k) (Code (child o BindBody) (k x))
| SSeqUnder X Y o t t' (k : X -> Choreo M p Y) :
    silent X t t' -> silent Y (Seq o t k) (Seq o t' k)
| SForkLeft X Y (f f' : cursor p (X -> Y)) x :
    silent (X -> Y) f f' -> silent Y (Fork f x) (Fork f' x)
| SForkRight X Y (f : cursor p (X -> Y)) x x' :
    silent X x x' -> silent Y (Fork f x) (Fork f x')
| SJoin X Y (f : X -> Y) x :
    silent Y (Fork (Returned f) (Returned x)) (Returned (f x))
| SLocalStart X o ks ss (f : Unwrap p p -> M X) :
    silent (At X p p)
      (Code o (Perf (@Locally M p X p ks ss f)))
      (Local o (interpret_local _ _ _ _ model X (f (owner_unwrap p))))
| SLocalOther X l o ks ss f (h : l <> p) :
    silent (At X l p) (Code o (Perf (@Locally M p X l ks ss f)))
      (Returned (off_at h))
| SLocalReturn X o t x :
    local_return t x ->
    silent (At X p p) (Local o t) (Returned (here_at x))
| SCommOther X l d o sh rd kl kd sl v sd
    (hl : l <> p) (hd : d <> p) (hne : l <> d) :
    silent (At X d p)
      (Code o (Perf (@Comm M p X l d sh rd kl kd sl v sd)))
      (Returned (off_at hd))
| SCommSelf X l o sh rd kl kd sl v sd :
    silent (At X l p)
      (Code o (Perf (@Comm M p X l l sh rd kl kd sl v sd)))
      (Returned v).

Inductive source_action : Type :=
| LocalAction : occurrence -> local_event E Symbol Store -> source_action
| SendAction : forall X, occurrence -> Symbol -> Symbol -> X -> source_action
| ReceiveAction : forall X, occurrence -> Symbol -> Symbol -> X -> source_action
| AnnounceAction : forall X, occurrence -> Symbol -> X -> source_action
| HearAction : forall X, occurrence -> Symbol -> Symbol -> X -> source_action.

Definition announcement X o owner (x : X) :=
  map (fun peer => Pending X ChoiceDelivery o owner peer x)
    (filter (fun peer => if List.list_eq_dec BinNat.N.eq_dec peer owner
                        then false else true) roles).

(* One real action, with closure under finite bookkeeping and live branches. *)
Inductive role_step {p} :
    forall X, cursor p X -> Store -> list pending ->
    source_action -> cursor p X -> Store -> list pending -> Prop :=
| RLocal X o t s a t' s' q :
    local_step (reply_local _ _ _ _ model) p t s a t' s' ->
    role_step (At X p p) (Local o t) s q (LocalAction o a)
      (Local o t') s' q
| RSend X d o sh rd kl kd sl v sd (h : d <> p) s q :
    role_step (At X d p)
      (Code o (Perf (@Comm M p X p d sh rd kl kd sl v sd))) s q
      (SendAction X o p d (unAt v eq_refl)) (Returned (off_at h)) s
      (q ++ [Pending X DataDelivery o p d (unAt v eq_refl)])
| RReceive X l o sh rd kl kd sl v sd (h : l <> p) s q q' x :
    take_at_occurrence DataDelivery o l p x q q' ->
    role_step (At X p p)
      (Code o (Perf (@Comm M p X l p sh rd kl kd sl v sd))) s q
      (ReceiveAction X o l p x) (Returned (here_at x)) s q'
| RAnnounce X Y o sh rd kl sl v (k : X -> Choreo M p Y) s q :
    role_step Y
      (Code o (Perf (@Cond M p X p Y sh rd kl sl v k))) s q
      (AnnounceAction X o p (unAt v eq_refl))
      (Code (child o ChoiceBody) (k (unAt v eq_refl))) s
      (q ++ announcement X o p (unAt v eq_refl))
| RHear X Y l o sh rd kl sl v (k : X -> Choreo M p Y)
    (h : l <> p) s q q' x :
    take_at_occurrence ChoiceDelivery o l p x q q' ->
    role_step Y (Code o (Perf (@Cond M p X l Y sh rd kl sl v k))) s q
      (HearAction X o l p x) (Code (child o ChoiceBody) (k x)) s q'
| RSeq X Y o t t' (k : X -> Choreo M p Y) s q a s' q' :
    role_step X t s q a t' s' q' ->
    role_step Y (Seq o t k) s q a (Seq o t' k) s' q'
| RLeft X Y (f f' : cursor p (X -> Y)) x s q a s' q' :
    role_step (X -> Y) f s q a f' s' q' ->
    role_step Y (Fork f x) s q a (Fork f' x) s' q'
| RRight X Y (f : cursor p (X -> Y)) x x' s q a s' q' :
    role_step X x s q a x' s' q' ->
    role_step Y (Fork f x) s q a (Fork f x') s' q'
| RSilent X t u t' s q a s' q' :
    silent X t u -> role_step X u s q a t' s' q' ->
    role_step X t s q a t' s' q'.

#[universes(template)]
Inductive returns {p X} : cursor p X -> X -> Prop :=
| Returns x : returns (Returned x) x
| ReturnsSilent t u x : silent X t u -> returns u x -> returns t x.

End Source.

Arguments Code {M E p X} _ _.
Arguments Returned {M E p X} _.
Arguments Local {M E p X} _ _.
Arguments Seq {M E p X Y} _ _ _.
Arguments Fork {M E p X Y} _ _.
