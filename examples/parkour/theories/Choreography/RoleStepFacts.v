From Stdlib Require Import Lists.List.
From Stdlib Require NArith.BinNat.
From ITree Require Import ITree.
Require Import Parkour.Symbol Parkour.Codec Control.Monad.Tree.
From ParkourTheories Require Import Semantics.LocalEffects
  Choreography.Occurrences Choreography.PendingDeliveries
  Choreography.RoleSteps Choreography.Waiting.
Require Choreography.Choreo2.
Import Choreography.Choreo2
  (At, Mk_At, unAt, Unwrap, Choreo, Locally, Comm, Cond).
Import ListNotations.

Lemma off_at_decide {X l p} (h : l <> p) dpf :
  @Parkour.Symbol.decide l p MkSSymbol MkSSymbol = Disproved dpf ->
  @off_at X l p h = Mk_At (fun pf => GHC.Base.absurd (dpf pf)).
Proof. intros H. unfold off_at. rewrite H. reflexivity. Qed.

Lemma silent_waiting {M E Store} (model : local_model M E Symbol Store)
    p X (t u : @cursor M E p X) :
  silent model X t u -> waiting_cursor t -> waiting_cursor u.
Proof.
  intros H. induction H; cbn in *; intuition congruence.
Qed.

Lemma empty_queue_barrier {M E Store} (model : local_model M E Symbol Store)
    roles p X (t t' : @cursor M E p X) s q a s' q' :
  role_step model roles X t s q a t' s' q' ->
  q = [] -> waiting_cursor t -> False.
Proof.
  intros H. induction H; intros Hq Hw; cbn in Hw; try contradiction.
  - destruct Hw as [H _]. exact (H eq_refl).
  - subst q. inversion H.
  - eapply IHrole_step; eassumption.
  - eapply IHrole_step; [exact Hq |].
    eapply silent_waiting; eassumption.
Qed.

Lemma role_step_actor {M E Store} (model : local_model M E Symbol Store)
    roles p X (t t' : @cursor M E p X) s q a s' q' :
  role_step model roles X t s q a t' s' q' -> acting_role a = p.
Proof.
  induction 1; try reflexivity; try assumption.
  destruct H. reflexivity.
Qed.

Lemma silent_waiting_at {M E Store} (model : local_model M E Symbol Store)
    p X (t u : @cursor M E p X) :
  silent model X t u ->
  forall o, waiting_at_cursor t o -> waiting_at_cursor u o.
Proof.
  intros H. induction H; intros pos Hw; cbn in *;
    first [solve [intuition congruence] | eauto].
Qed.

Lemma waiting_action_at {M E Store} (model : local_model M E Symbol Store)
    roles p X (t t' : @cursor M E p X) s q a s' q' :
  role_step model roles X t s q a t' s' q' ->
  forall o, waiting_at_cursor t o -> action_occurrence a = o.
Proof.
  intros H. induction H; intros pos Hw; cbn in Hw; try contradiction.
  - destruct Hw as [H _]. exfalso. exact (H eq_refl).
  - exact (proj2 (proj2 Hw)).
  - apply IHrole_step. exact Hw.
  - apply IHrole_step. eapply silent_waiting_at; eassumption.
Qed.

Section Composition.
Context {M E : Type -> Type} {Store : Type}.
Variable model : local_model M E Symbol Store.
Variable roles : list Symbol.

Lemma source_seq_returns p X Y o (t : @cursor M E p X)
    (k : X -> Choreo M p Y) x y :
  returns model t x ->
  returns model (Code (child o BindBody) (k x)) y ->
  returns model (Seq o t k) y.
Proof.
  intros H. induction H; intros Hk.
  - eapply ReturnsSilent; [apply SSeq | exact Hk].
  - eapply ReturnsSilent; [apply SSeqUnder; exact H |].
    exact (IHreturns Hk).
Qed.

Lemma source_fork_returns p X Y (f : @cursor M E p (X -> Y)) t g x :
  returns model f g ->
  returns model t x ->
  returns model (Fork f t) (g x).
Proof.
  intros Hf. induction Hf; intros Ht.
  - induction Ht.
    + eapply ReturnsSilent; [apply SJoin | apply Returns].
    + eapply ReturnsSilent; [apply SForkRight; exact H | exact IHHt].
  - eapply ReturnsSilent; [apply SForkLeft; exact H | exact (IHHf Ht)].
Qed.

Lemma source_seq_step p X Y o (t : @cursor M E p X)
    (k : X -> Choreo M p Y) x s sq a t' s' sq' :
  returns model t x ->
  role_step model roles Y (Code (child o BindBody) (k x))
    s sq a t' s' sq' ->
  role_step model roles Y (Seq o t k) s sq a t' s' sq'.
Proof.
  intros H. induction H; intro Hk.
  - eapply RSilent; [apply SSeq | exact Hk].
  - eapply RSilent; [apply SSeqUnder; exact H | exact (IHreturns Hk)].
Qed.

End Composition.
