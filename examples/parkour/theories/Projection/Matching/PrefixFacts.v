From Stdlib Require Import Lists.List Arith.PeanoNat.
From ParkourTheories Require Import Semantics.LocalEffects Semantics.SharedState
  Semantics.Runs Choreography.Occurrences Choreography.PendingDeliveries
  Choreography.RoleSteps Choreography.Execution Network.Mailboxes
  Network.Endpoints Network.Execution Projection.FIFO.MessageRepresentation
  Projection.SessionPaths Projection.Matching.CursorAlignment
  Projection.EndpointRunner Projection.Matching.PrefixRelation
  Projection.Matching.AlignmentFacts Projection.FIFO.RepresentationFacts
  Choreography.Channels Choreography.DeliveryFacts.
Require Import Parkour.Symbol Parkour.Codec Control.Monad.Tree.
Require Choreography.Choreo2.
Import ListNotations.
Import Choreography.Choreo2 (At, unAt, Comm, Cond, Choreo).
Arguments Choreography.Execution.positions {M E Store A} _ _.
Arguments Choreography.Execution.deliveries {M E Store A} _.
Arguments Choreography.Execution.shared_store {M E Store A} _.

Section Decorated.
Context {M E : Type -> Type} {S : Type}.
Variable model : local_model M E Symbol S.
Variable R : list Symbol.

Lemma delivery_source X kind o sender receiver (x : X) rd gs w gs' :
  delivery X kind o sender receiver x rd gs w gs' ->
  take_first_on_source_channel kind o sender receiver x
    (map pending_of gs) (map pending_of gs').
Proof.
  intros H. destruct H. apply source_take_different_keys. exact H.
Qed.

Theorem decorated_source p X t s ps a t' s' ps' na gs gs' :
  @decorated M E S model R p X t s ps a t' s' ps' na gs gs' ->
  role_step model R X t s ps a t' s' ps'.
Proof.
  intro H. induction H.
  - apply RLocal. exact H.
  - rewrite map_app. cbn. apply RSend.
  - apply RReceive; [exact h|]. apply take_pending_at.
    eapply delivery_source. exact H.
  - rewrite map_app, announcement_pending. apply RAnnounce.
  - eapply RHear; [exact h|]. apply take_pending_at.
    eapply delivery_source. exact H.
  - apply RSeq. exact IHdecorated.
  - apply RLeft. exact IHdecorated.
  - apply RRight. exact IHdecorated.
  - eapply RSilent; eassumption.
Qed.

Theorem decorated_action p X t s ps a t' s' ps' na gs gs' :
  @decorated M E S model R p X t s ps a t' s' ps' na gs gs' ->
  action_matches Choreography.Network.Root a na.
Proof.
  intro H. induction H; try assumption.
  - constructor.
  - apply MatchSend.
  - destruct H. eapply MatchReceive. exact H0.
  - apply MatchAnnounce.
  - destruct H. eapply MatchHear. exact H0.
Qed.
End Decorated.

Lemma delivery_singleton X kind o sender receiver (x : X) sh rd :
  @read X rd (@show X sh x) = Some x ->
  delivery X kind o sender receiver x rd
    [Message X kind o sender receiver x sh] (@show X sh x) [].
Proof. intro H. apply (Deliver _ _ _ _ _ _ _ sh [] []); [constructor|exact H].
Qed.

Lemma delivery_empty_impossible X kind o sender receiver (x : X) rd w gs' :
  ~ delivery X kind o sender receiver x rd [] w gs'.
Proof.
  intro H. inversion H as [sh pre post F D Eq]; subst.
  destruct pre; discriminate.
Qed.

(* Both data and choice use this same raw-key head equation. *)
Lemma delivery_fifo X kind o sender receiver (x : X) rd gs w gs' :
  delivery X kind o sender receiver x rd gs w gs' ->
  at_key (sender,receiver,session_at o Choreography.Network.Root) gs =
    w :: at_key (sender,receiver,session_at o Choreography.Network.Root) gs'.
Proof.
  intro H. destruct H. rewrite !at_key_app.
  rewrite (at_key_absent _ _ H).
  change (at_key (message_key (Message X kind o sender receiver x sh))
    (Message X kind o sender receiver x sh :: post) =
    @show X sh x :: at_key (sender,receiver,session_at o
      Choreography.Network.Root) post).
  rewrite at_key_same. reflexivity.
Qed.

Section Matching.
Context {M E : Type -> Type} {Store Input : Type}.
Variable model : local_model M E Symbol (Store * Input).
Variable stores : Symbol -> Store.
Variable input : Input.
Variable R : list Symbol.
Variable A : Symbol -> Type.
Variable c : forall p, Choreo M p (A p).

Lemma paired_source s n gs a s' na n' gs' :
  paired_step model R A s n gs a s' na n' gs' ->
  Choreography.Execution.step (shared_model model) R s a s'.
Proof.
  intro H. destruct H. eapply CStep; [eassumption| |eassumption].
  eapply decorated_source. eassumption.
Qed.

Lemma paired_network s n gs a s' na n' gs' :
  paired_step model R A s n gs a s' na n' gs' ->
  Network.Execution.step (shared_model model) R n na n'.
Proof.
  intro H. destruct H.
  destruct n as [es q st], n' as [es' q' st']; cbn in *.
  subst es es'. apply Schedule. assumption.
Qed.

Lemma paired_action s n gs a s' na n' gs' :
  paired_step model R A s n gs a s' na n' gs' ->
  action_matches Choreography.Network.Root a na.
Proof. intro H. destruct H. eapply decorated_action. eassumption. Qed.

Lemma initial_state_match :
  state_match model R A
    (@source_initial M E Store Input stores input A c)
    (@network_initial M E Store Input stores input R A c) [].
Proof.
  split; [reflexivity|]. split; [apply represents_empty|].
  exists (fun p => load (runner (c p) Choreography.Network.Root)).
  split; [reflexivity|]. intros p _.
  constructor. apply initial_alignment.
Qed.

Theorem initial_matches :
  PrefixRelation.matches model stores input R A c []
    (@source_initial M E Store Input stores input A c) []
    (@network_initial M E Store Input stores input R A c).
Proof. exists []. constructor. Qed.

Theorem prefix_state tc s tn n gs :
  matched_prefix model stores input R A c tc s tn n gs ->
  state_match model R A s n gs.
Proof. intro H. destruct H; [apply initial_state_match|assumption]. Qed.

Theorem prefix_order tc s tn n gs :
  matched_prefix model stores input R A c tc s tn n gs ->
  length tc = length tn.
Proof.
  intro H. induction H; [reflexivity|].
  rewrite !length_app. cbn. now rewrite IHmatched_prefix.
Qed.

Theorem prefix_action_order tc s tn n gs :
  matched_prefix model stores input R A c tc s tn n gs ->
  Forall2 (action_matches Choreography.Network.Root) tc tn.
Proof.
  intro H. induction H; [constructor|].
  apply Forall2_app; [exact IHmatched_prefix|].
  constructor; [eapply paired_action; eassumption|constructor].
Qed.

Theorem prefix_source_run tc s tn n gs :
  matched_prefix model stores input R A c tc s tn n gs ->
  Choreography.Execution.run (shared_model model) R
    (@source_initial M E Store Input stores input A c) tc s.
Proof.
  intro H. induction H; [constructor|].
  eapply RunSnoc; [exact IHmatched_prefix|].
  eapply paired_source. eassumption.
Qed.

Lemma network_run_snoc n tn u na v :
  Network.Execution.run (shared_model model) R n tn u ->
  Network.Execution.step (shared_model model) R u na v ->
  Network.Execution.run (shared_model model) R n (tn ++ [na]) v.
Proof.
  intros H Next. induction H; cbn.
  - eapply RunCons; [exact Next|constructor].
  - eapply RunCons; [eassumption|apply IHrun; exact Next].
Qed.

Theorem prefix_network_run tc s tn n gs :
  matched_prefix model stores input R A c tc s tn n gs ->
  Network.Execution.run (shared_model model) R
    (@network_initial M E Store Input stores input R A c) tn n.
Proof.
  intro H. induction H; [constructor|].
  eapply network_run_snoc; [exact IHmatched_prefix|].
  eapply paired_network. eassumption.
Qed.

(* No distinct action can be inserted, dropped, or reordered on one side
   alone; the snoc history contains the exact decorated operational pair. *)
Theorem prefix_last tc s tn n gs a s' na n' gs' :
  matched_prefix model stores input R A c tc s tn n gs ->
  paired_step model R A s n gs a s' na n' gs' ->
  state_match model R A s' n' gs' ->
  PrefixRelation.matches model stores input R A c
    (tc ++ [a]) s' (tn ++ [na]) n'.
Proof. intros H P S. exists gs'. eapply PrefixSnoc; eassumption. Qed.

Theorem unequal_lengths_do_not_match tc s tn n :
  length tc <> length tn ->
  ~ PrefixRelation.matches model stores input R A c tc s tn n.
Proof. intros N [gs H]. apply N. eapply prefix_order. exact H. Qed.

Theorem terminal_queues tc s tn n :
  PrefixRelation.matches model stores input R A c tc s tn n ->
  (deliveries s = [] <-> forall k, mailboxes n k = []).
Proof.
  intros [gs H]. destruct (prefix_state _ _ _ _ _ H) as [_ [[P Q] _]].
  split.
  - intro Empty. assert (G : gs = []).
    { destruct gs; [reflexivity|].
      cbn in P. rewrite Empty in P. discriminate. }
    subst gs. intro k. apply Q.
  - intro Empty. destruct gs as [|m gs]; [symmetry; exact P|].
    specialize (Empty (message_key m)).
    rewrite Q, at_key_same in Empty. discriminate.
Qed.
End Matching.
