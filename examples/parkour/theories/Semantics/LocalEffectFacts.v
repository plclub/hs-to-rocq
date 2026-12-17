From ITree Require Import ITree.
From ParkourTheories.Semantics Require Import LocalEffects.

Lemma local_step_typed_trace {E Role Store A}
    (r : forall X, Role -> E X -> Store -> X -> Store -> Prop)
    p (t : itree E A) s a t' s' :
    local_step r p t s a t' s' ->
    exists (X : Type) (e : E X) (x : X) (k : X -> itree E A),
      local_view t (VisF e k) /\
      r X p e s x s' /\
      a = LocalEvent p e s x s' /\ t' = k x.
Proof.
  intros H. destruct H.
  do 4 eexists. repeat split; eassumption || reflexivity.
Qed.

(* Only terminal views are unique: a finite derivation may stop at TauF
   before another derivation crosses the same Tau. *)
Lemma terminal_view_unique {E A} (t : itree E A) v w :
  local_view t v -> local_view t w ->
  (forall u, v <> TauF u) -> (forall u, w <> TauF u) -> v = w.
Proof.
  intros H. revert w. induction H as [t v Hv | t u v Htau H IH];
    intros w Hw Nv Nw; inversion Hw; subst; try reflexivity.
  - exfalso. apply (Nv u). assumption.
  - exfalso. apply (Nw u). assumption.
  - apply IH; try assumption. congruence.
Qed.

Lemma local_return_unique {E A} (t : itree E A) x y :
  local_return t x -> local_return t y -> x = y.
Proof.
  intros Hx Hy.
  assert (RetF x = (RetF y : itreeF E A (itree E A))) as H.
  { eapply terminal_view_unique; eauto; discriminate. }
  now injection H.
Qed.

Lemma local_return_no_event {E Role S A} reply p (t : itree E A) x s a t' s' :
  local_return t x -> ~ @local_step E Role S A reply p t s a t' s'.
Proof.
  intros Hr Hs. destruct Hs as [X e k v s' Hv Hreply].
  assert (RetF x = (VisF e k : itreeF E A (itree E A))) as H.
  { eapply terminal_view_unique; eauto; discriminate. }
  discriminate.
Qed.
