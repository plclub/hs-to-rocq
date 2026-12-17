From Stdlib Require Import Lists.List.
Require Import Parkour.Symbol.
From ParkourTheories.Choreography Require Import Occurrences.
Import ListNotations.

(* Typed payloads, not serialized bytes. Data and announcements have separate
   channels; source paths distinguish successive uses of a channel. *)
Inductive delivery_kind := DataDelivery | ChoiceDelivery.
Inductive pending : Type :=
| Pending : forall X, delivery_kind -> occurrence -> Symbol -> Symbol -> X ->
  pending.

(* Source receives select their own occurrence, not a transport frontier. *)
#[universes(template)]
Inductive take_at_occurrence {X} k o s d (x : X) :
    list pending -> list pending -> Prop :=
| TakeAtHead q : take_at_occurrence k o s d x (Pending X k o s d x :: q) q
| TakeAtOther v q q' :
    take_at_occurrence k o s d x q q' ->
    take_at_occurrence k o s d x (v :: q) (v :: q').
