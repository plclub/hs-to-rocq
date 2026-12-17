From Stdlib Require Import Lists.List.
Require Import Parkour.Symbol.
From ParkourTheories.Choreography Require Import PendingDeliveries Channels.
Import ListNotations.

Lemma take_pending_at {X} k o s d (x : X) q q' :
  take_first_on_source_channel k o s d x q q' -> take_at_occurrence k o s d x q
    q'.
Proof.
  induction 1; [apply TakeAtHead | apply TakeAtOther; assumption].
Qed.

Lemma take_at_split {X} k o s d (x : X) q q' :
  take_at_occurrence k o s d x q q' ->
  exists front back,
    q = front ++ Pending X k o s d x :: back /\ q' = front ++ back.
Proof.
  induction 1 as [q | v q q' Htake [front [back [Hq Hq']]]].
  - exists [], q. split; reflexivity.
  - exists (v :: front), back. subst. split; reflexivity.
Qed.
