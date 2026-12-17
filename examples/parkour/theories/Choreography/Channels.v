From Stdlib Require Import Lists.List.
Require Import Parkour.Symbol.
From ParkourTheories.Choreography Require Import Occurrences PendingDeliveries.
Import ListNotations.

(* This stronger FIFO test is used to compare delivery orders. The source
   machine selects by occurrence alone. *)
Definition source_lane (o : occurrence) :=
  filter (fun e => match e with AppFunction | AppArgument => true | _ => false
    end) o.

(* FIFO selection cannot skip an earlier entry on the same directed channel.
   Independent recipients/channels can receive in either order. *)
Definition same_channel (k : delivery_kind) (o : occurrence)
    (s d : Symbol) (v : pending) : Prop :=
  match v with Pending _ k' o' s' d' _ =>
    k = k' /\ source_lane o = source_lane o' /\ s = s' /\ d = d'
  end.
#[universes(template)]
Inductive take_first_on_source_channel {X} k o s d (x : X) :
    list pending -> list pending -> Prop :=
| TakeHead q : take_first_on_source_channel k o s d x (Pending X k o s d x :: q)
  q
| TakeOther v q q' :
    ~ same_channel k o s d v ->
    take_first_on_source_channel k o s d x q q' ->
    take_first_on_source_channel k o s d x (v :: q) (v :: q').
