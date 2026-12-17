Require Import Choreography.Choreo2 Control.Monad.Tree Parkour.Codec
  Parkour.Symbol.

(* Use the generated At eliminator with the correct owner evidence. *)
Definition owner_unwrap (l : Symbol) : Unwrap l l :=
  fun X x => @unAt X l l x eq_refl.

Definition off_role {X l p} (ne : l <> p) : At X l p :=
  Mk_At (fun e => False_rect X (ne e)).

Definition communication_head {M p A} (c : Choreo M p A)
    : option (Symbol * Symbol) :=
  match c with
  | Perf (@Comm _ _ _ l r _ _ _ _ _ _ _) => Some (l, r)
  | _ => None
  end.

Definition encodes {M p A} (c : Choreo M p A) (s : GHC.Base.String) :=
  match c with
  | Perf (@Comm _ _ X _ _ sh _ _ _ _ _ _) =>
      exists x : X, @show X sh x = s
  | _ => False
  end.

Definition decodes {M p A} (c : Choreo M p A) (s : GHC.Base.String) :=
  match c with
  | Perf (@Comm _ _ X _ _ _ rd _ _ _ _ _) =>
      exists x : X, @read X rd s = Some x
  | _ => False
  end.
