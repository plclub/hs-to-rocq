From Stdlib Require Import Lists.List.
From ParkourTheories.Network Require Import Mailboxes.
Require Import Choreography.Network.
Import ListNotations.

Lemma replace_same q k ws : replace_queue q k ws k = ws.
Proof. unfold replace_queue. destruct (key_eq_dec k k); congruence. Qed.
Lemma replace_other q k j ws :
  j <> k -> replace_queue q k ws j = q j.
Proof. intros H. unfold replace_queue. destruct (key_eq_dec j k); congruence.
Qed.
Lemma enqueue_same q k w : enqueue q k w k = q k ++ [w].
Proof. apply replace_same. Qed.
