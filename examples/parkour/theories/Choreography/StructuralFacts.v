From Stdlib Require Import Lists.List.
From ParkourTheories.Choreography Require Import WellFormedness
  CommunicationHead.
Require Import Choreography.Choreo2 Control.Monad.Tree Parkour.Codec
  Parkour.Symbol.

Lemma structural_head R M S A c Q :
  structural R M S A c Q ->
  forall p q (s : S p) (t : S q),
    communication_head (c p s) = communication_head (c q t).
Proof.
  intros H; induction H; intros p q ps qt;
    repeat match goal with
    | E : forall p s, _ = _ |- _ => rewrite (E p ps), (E q qt)
    end; reflexivity.
Qed.

Lemma structural_head_roles R M S A c Q :
  structural R M S A c Q ->
  forall p (s : S p) l r,
    communication_head (c p s) = Some (l,r) -> In l R /\ In r R.
Proof.
  intros H; induction H; intros p s a b;
    match goal with E : forall p s, _ = _ |- _ => rewrite (E p s) end;
    cbn; intro E; try discriminate.
  inversion E; subst; auto.
Qed.

Lemma structural_wire R M S A c Q :
  structural R M S A c Q ->
  forall l r (s : S l) (t : S r) wire,
    communication_head (c l s) = Some (l,r) ->
    l <> r -> encodes (c l s) wire -> decodes (c r t) wire.
Proof.
  intros H; induction H; intros a b ps qt wire;
    match goal with E : forall p s, _ = _ |- _ =>
      rewrite (E a ps), (E b qt)
    end; cbn; intros E ne payload; try discriminate.
  inversion E; subst.
  destruct payload as [v <-].
  exists v. apply H1; assumption.
Qed.
