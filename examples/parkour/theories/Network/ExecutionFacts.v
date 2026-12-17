From Stdlib Require Import Lists.List.
Require Import Choreography.Network.
From ParkourTheories Require Import Semantics.LocalEffects Network.Mailboxes
  Network.Endpoints Network.Possible Network.Execution.
Import ListNotations.

Section Machine.
Context {M E : Type -> Type} {Store : Type}.
Variable model : local_model M E role Store.
Variable participants : list role.

Lemma returns_shape A (t : @control M E A) x :
  returns model A t x -> return_shape model t.
Proof. intros H. induction H; cbn; eauto. Qed.

Lemma step_possible p A (t u : @control M E A) q s a q' s' :
  Endpoints.step model participants p A t q s a u q' s' ->
  possible model p t q s.
Proof. intros H. induction H; cbn; eauto 8. Qed.

Lemma nstep_possible n a n' :
  step model participants n a n' ->
  endpoints_possible model (@mailboxes M E Store n) (@shared_store M E Store n)
    (@endpoints M E Store n).
Proof.
  intros H. destruct H. cbn. revert pre.
  fix IH 1. intros [|e pre]; cbn.
  - left. cbn. eapply step_possible. eassumption.
  - right. apply IH.
Qed.

End Machine.

Lemma orphan_not_final {M E Store} (model : local_model M E role Store)
    (n : @configuration M E Store) k w ws :
  @mailboxes M E Store n k = w :: ws -> ~ final model n.
Proof.
  intros H [_ Hempty]. specialize (Hempty k). congruence.
Qed.
