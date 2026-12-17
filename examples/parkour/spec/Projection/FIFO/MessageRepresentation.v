From Stdlib Require Import Lists.List.
From ParkourTheories Require Import Choreography.Occurrences
  Choreography.PendingDeliveries
  Projection.SessionPaths Network.Mailboxes.
Require Import Parkour.Codec.
Import ListNotations.

(* Ghosts retain the ACTUAL sender dictionary. Neither source pending entries
   nor raw network queues are changed. In particular kind is not a queue key. *)
Inductive message : Type :=
| Message : forall X, delivery_kind -> occurrence -> role -> role ->
    X -> Show X -> message.

Definition pending_of (m : message) : pending :=
  match m with Message X k o s d x _ => Pending X k o s d x end.
Definition message_key (m : message) : key :=
  match m with Message _ _ o s d _ _ => (s,d,session_at o
    Choreography.Network.Root) end.
Definition message_wire (m : message) : wire :=
  match m with Message X _ _ _ _ x sh => @show X sh x end.

Fixpoint at_key (k : key) (gs : list message) : list wire :=
  match gs with
  | [] => []
  | g :: gs' =>
      if key_eq_dec (message_key g) k
      then message_wire g :: at_key k gs' else at_key k gs'
  end.

Definition represents (ps : list pending) (q : queues)
    (gs : list message) : Prop :=
  map pending_of gs = ps /\ forall k, q k = at_key k gs.

Definition announcement_messages X o owner (x : X) sh rs :=
  map (fun peer => Message X ChoiceDelivery o owner peer x sh)
    (filter (fun peer => if role_eq_dec peer owner then false else true) rs).
