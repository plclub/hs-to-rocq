Require Import Parkour.Symbol Control.Monad.Tree.
From ParkourTheories Require Import Semantics.LocalEffects
  Choreography.Occurrences Choreography.RoleSteps.
Require Choreography.Choreo2.

(* A structural receive barrier. It inspects actual prefix syntax and never
   invokes its continuation, so ignoring an argument cannot erase a receive. *)
Fixpoint waiting_code {M p X} (t : Choreography.Choreo2.Choreo M p X) : Prop :=
  match t with
  | Perf e =>
      match e with
      | @Choreography.Choreo2.Comm _ _ _ l d _ _ _ _ _ _ _ =>
          l <> p /\ d = p
      | _ => False
      end
  | Bind t _ => waiting_code t
  | _ => False
  end.

Fixpoint waiting_cursor {M E p X} (t : @cursor M E p X) : Prop :=
  match t with
  | Code _ c => waiting_code c
  | Seq _ t _ => waiting_cursor t
  | _ => False
  end.

Definition action_occurrence {E Store} (a : @source_action E Store) : occurrence
  :=
  match a with
  | LocalAction o _ | SendAction _ o _ _ _ | ReceiveAction _ o _ _ _
  | AnnounceAction _ o _ _ | HearAction _ o _ _ _ => o
  end.

Definition acting_role {E Store} (a : @source_action E Store) : Symbol :=
  match a with
  | LocalAction _ (LocalEvent p _ _ _ _) => p
  | SendAction _ _ p _ _ | ReceiveAction _ _ _ p _
  | AnnounceAction _ _ p _ | HearAction _ _ _ p _ => p
  end.

Fixpoint waiting_at_code {M p X} (path : occurrence)
    (t : Choreography.Choreo2.Choreo M p X) (o : occurrence) : Prop :=
  match t with
  | Perf e =>
      match e with
      | @Choreography.Choreo2.Comm _ _ _ l d _ _ _ _ _ _ _ =>
          l <> p /\ d = p /\ path = o
      | _ => False
      end
  | Bind t _ => waiting_at_code (child path BindPrefix) t o
  | _ => False
  end.

Fixpoint waiting_at_cursor {M E p X} (t : @cursor M E p X)
    (o : occurrence) : Prop :=
  match t with
  | Code path c => waiting_at_code path c o
  | Seq _ t _ => waiting_at_cursor t o
  | _ => False
  end.
