From Stdlib Require Import Lists.List.
From ParkourTheories Require Import Semantics.LocalEffects Semantics.SharedState
  Choreography.Occurrences Choreography.PendingDeliveries
  Choreography.RoleSteps Choreography.Execution Network.Mailboxes
  Network.Endpoints Network.Execution Projection.FIFO.MessageRepresentation
  Projection.SessionPaths Projection.Matching.CursorAlignment
  Projection.EndpointRunner.
Require Import Parkour.Symbol Parkour.Codec Control.Monad.Tree.
Require Choreography.Choreo2.
Import ListNotations.
Import Choreography.Choreo2 (At, unAt, Comm, Cond, Choreo).
Arguments Choreography.Execution.positions {M E Store A} _ _.
Arguments Choreography.Execution.deliveries {M E Store A} _.
Arguments Choreography.Execution.shared_store {M E Store A} _.

(* A receive removes one recipient's exact typed message, at the head of
   its ACTUAL wire key. In particular an opposite-kind entry cannot be skipped.
   Its Show came from a prior decorated source send, not an existential codec.
   *)
#[universes(template)]
Inductive delivery X kind o sender receiver (x : X) (rd : Read X) :
    list message -> wire -> list message -> Prop :=
| Deliver sh pre post :
    Forall (fun g => message_key g <>
      (sender,receiver,session_at o Choreography.Network.Root)) pre ->
    @read X rd (@show X sh x) = Some x ->
    delivery X kind o sender receiver x rd
      (pre ++ Message X kind o sender receiver x sh :: post)
      (@show X sh x) (pre ++ post).

Section Decorated.
Context {M E : Type -> Type} {S : Type}.
Variable model : local_model M E Symbol S.
Variable R : list Symbol.

(* These are source rules with transport decorations. The send/announce
   constructors mention the actual dictionaries in the exposed source syntax.
   Context rules retain the actual residuals and continuation functions. *)
Inductive decorated {p} :
    forall X, @cursor M E p X -> S -> list pending ->
      @source_action E S -> @cursor M E p X -> S -> list pending ->
      @action E S -> list message -> list message -> Prop :=
| DLocal X o t s a t' s' ps gs :
    local_step (reply_local _ _ _ _ model) p t s a t' s' ->
    decorated (At X p p) (RoleSteps.Local o t) s ps (LocalAction o
      a)
      (RoleSteps.Local o t') s' ps (Endpoints.Local a) gs
        gs
| DSend X d o sh rd kl kd sl v sd (h : d <> p) s gs :
    decorated (At X d p)
      (Code o (Perf (@Comm M p X p d sh rd kl kd sl v sd)))
      s (map pending_of gs) (SendAction X o p d (unAt v eq_refl))
      (Returned (off_at h)) s
      (map pending_of (gs ++ [Message X DataDelivery o p d (unAt v eq_refl)
        sh]))
      (Sent p d (session_at o Choreography.Network.Root) (@show X sh (unAt v
        eq_refl)))
      gs (gs ++ [Message X DataDelivery o p d (unAt v eq_refl) sh])
| DReceive X l o sh rd kl kd sl v sd (h : l <> p) s gs gs' x w :
    delivery X DataDelivery o l p x rd gs w gs' ->
    decorated (At X p p)
      (Code o (Perf (@Comm M p X l p sh rd kl kd sl v sd)))
      s (map pending_of gs) (ReceiveAction X o l p x)
      (Returned (here_at x)) s (map pending_of gs')
      (Received l p (session_at o Choreography.Network.Root) w) gs gs'
| DAnnounce X Y o sh rd kl sl v (k : X -> Choreo M p Y) s gs :
    decorated Y (Code o (Perf (@Cond M p X p Y sh rd kl sl v k)))
      s (map pending_of gs) (AnnounceAction X o p (unAt v eq_refl))
      (Code (child o ChoiceBody) (k (unAt v eq_refl))) s
      (map pending_of (gs ++ announcement_messages X o p (unAt v eq_refl) sh R))
      (Announced p (session_at o Choreography.Network.Root) (@show X sh (unAt v
        eq_refl)))
      gs (gs ++ announcement_messages X o p (unAt v eq_refl) sh R)
| DHear X Y l o sh rd kl sl v (k : X -> Choreo M p Y)
    (h : l <> p) s gs gs' x w :
    delivery X ChoiceDelivery o l p x rd gs w gs' ->
    decorated Y (Code o (Perf (@Cond M p X l Y sh rd kl sl v k)))
      s (map pending_of gs) (HearAction X o l p x)
      (Code (child o ChoiceBody) (k x)) s (map pending_of gs')
      (Received l p (session_at o Choreography.Network.Root) w) gs gs'
| DSeq X Y o t t' (k : X -> Choreo M p Y) s ps a s' ps' na gs gs' :
    decorated X t s ps a t' s' ps' na gs gs' ->
    decorated Y (Seq o t k) s ps a (Seq o t' k) s' ps' na gs gs'
| DLeft X Y (f f' : @cursor M E p (X -> Y)) t s ps a s' ps' na gs gs' :
    decorated (X -> Y) f s ps a f' s' ps' na gs gs' ->
    decorated Y (Fork f t) s ps a (Fork f' t) s' ps' na gs gs'
| DRight X Y (f : @cursor M E p (X -> Y)) t t' s ps a s' ps' na gs gs' :
    decorated X t s ps a t' s' ps' na gs gs' ->
    decorated Y (Fork f t) s ps a (Fork f t') s' ps' na gs gs'
| DSilent X t u t' s ps a s' ps' na gs gs' :
    silent model X t u ->
    decorated X u s ps a t' s' ps' na gs gs' ->
    decorated X t s ps a t' s' ps' na gs gs'.

End Decorated.

Section Matching.
Context {M E : Type -> Type} {Store Input : Type}.
Variable model : local_model M E Symbol (Store * Input).
Variable stores : Symbol -> Store.
Variable input : Input.
Variable R : list Symbol.
Variable A : Symbol -> Type.
Variable c : forall p, Choreo M p (A p).

Definition source_initial :
    @Choreography.Execution.configuration M E ((Symbol -> Store) * Input) A :=
  Choreography.Execution.initial c
  (stores,input).
Definition network_initial :
    @Network.Execution.configuration M E ((Symbol -> Store) * Input) :=
  initialize R (fun p => runner (c p) Choreography.Network.Root) (stores,input).

(* Alignment is about residual syntax, not aggregate traces. No frontier,
   readiness or future-progress premise is built into this state relation. *)
Definition residuals
    (s :
      @Choreography.Execution.configuration M E ((Symbol -> Store) * Input) A)
    (n : @Network.Execution.configuration M E ((Symbol -> Store) * Input)) :
    Prop :=
  exists ns : forall p, @control M E (A p),
    endpoints n = map (fun p => Endpoint (A p) p (ns p)) R /\
    (forall p, In p R ->
      inhabited (aligned (shared_model model) Choreography.Network.Root
        p (A p) (positions s p)
        (ns p))).

Definition state_match
    (s :
      @Choreography.Execution.configuration M E ((Symbol -> Store) * Input) A)
    (n : @Network.Execution.configuration M E ((Symbol -> Store) * Input))
    gs : Prop :=
  Choreography.Execution.shared_store s = Network.Execution.shared_store n /\
  represents (deliveries s) (mailboxes n) gs /\ residuals s n.

(* One certificate chooses the SAME scheduled role on both machines.
   The network_step is not just a label-level fact: its active endpoint is ns p,
   and the exact residual endpoint is ns'. *)
Inductive paired_step
    (s :
      @Choreography.Execution.configuration M E ((Symbol -> Store) * Input) A)
    (n : @Network.Execution.configuration M E ((Symbol -> Store) * Input)) gs :
    @source_action E ((Symbol -> Store) * Input) ->
    @Choreography.Execution.configuration M E ((Symbol -> Store) * Input) A ->
    @action E ((Symbol -> Store) * Input) ->
    @Network.Execution.configuration M E ((Symbol -> Store) * Input) ->
    list message -> Prop :=
| PairStep p (pre post : list (@endpoint M E)) t t' s' n' a na gs' :
    In p R ->
    endpoints n = pre ++ Endpoint (A p) p t :: post ->
    endpoints n' = pre ++ Endpoint (A p) p t' :: post ->
    decorated (shared_model model) R (A p) (positions s p)
      (Choreography.Execution.shared_store s)
      (deliveries s) a (positions s' p) (Choreography.Execution.shared_store s')
      (deliveries s') na gs gs' ->
    (forall r, r <> p -> positions s r = positions s' r) ->
    Endpoints.step (shared_model model) R p (A p) t (mailboxes n)
      (Network.Execution.shared_store
      n)
      na t' (mailboxes n') (Network.Execution.shared_store n') ->
    paired_step s n gs a s' na n' gs'.

(* Prefixes extend in execution order. Each extension must reestablish
   state_match. Whether every network step admits such an extension is a
   separate proof obligation. *)
Inductive matched_prefix :
    list (@source_action E ((Symbol -> Store) * Input)) ->
    @Choreography.Execution.configuration M E ((Symbol -> Store) * Input) A ->
    list (@action E ((Symbol -> Store) * Input)) ->
    @Network.Execution.configuration M E ((Symbol -> Store) * Input) ->
    list message -> Prop
      :=
| PrefixInitial :
    matched_prefix [] source_initial [] network_initial []
| PrefixSnoc tc s tn n gs a s' na n' gs' :
    matched_prefix tc s tn n gs ->
    paired_step s n gs a s' na n' gs' ->
    state_match s' n' gs' ->
    matched_prefix (tc ++ [a]) s' (tn ++ [na]) n' gs'.

Definition matches tc s tn n : Prop :=
  exists gs, matched_prefix tc s tn n gs.

End Matching.
