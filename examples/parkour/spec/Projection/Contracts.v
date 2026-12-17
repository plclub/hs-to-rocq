From ParkourTheories Require Import Semantics.LocalEffects Semantics.SharedState
  Projection.Matching.PrefixRelation.
From ParkourTheories Require Choreography.WellFormedness
  Choreography.Execution Network.Execution.
Require Choreography.Choreo2 Parkour.Symbol.

(* The source and its generated endpoints start with the same stores and
   input. The contracts quantify over every finite network schedule. *)
Section Contracts.
Context {M E : Type -> Type} {Store Input : Type}.
Variable model : local_model M E Parkour.Symbol.Symbol (Store * Input).
Variable stores : Parkour.Symbol.Symbol -> Store.
Variable input : Input.
Variable roster : list Parkour.Symbol.Symbol.
Variable A : Parkour.Symbol.Symbol -> Type.
Variable program : forall p, Choreography.Choreo2.Choreo M p (A p).

(* Each network run has a source run that matches its particular history. *)
Definition network_run_has_source : Prop :=
  WellFormedness.well_formed roster M A program ->
  forall network_trace network,
    Network.Execution.run (shared_model model) roster
      (@network_initial M E Store Input stores input roster A program)
      network_trace network ->
    exists source_trace source,
      Choreography.Execution.run (shared_model model) roster
        (@source_initial M E Store Input stores input A program)
        source_trace source /\
      matches model stores input roster A program source_trace source
        network_trace network.

(* Readiness transfers at a matched pair even if other source runs block. *)
Definition matched_ready : Prop :=
  WellFormedness.well_formed roster M A program ->
  forall source_trace source network_trace network,
    Choreography.Execution.run (shared_model model) roster
      (@source_initial M E Store Input stores input A program)
      source_trace source ->
    Network.Execution.run (shared_model model) roster
      (@network_initial M E Store Input stores input roster A program)
      network_trace network ->
    matches model stores input roster A program source_trace source
      network_trace network ->
    (Choreography.Execution.final (shared_model model) roster source \/
      exists a next_source,
        Choreography.Execution.step (shared_model model) roster source a
          next_source) ->
    Network.Execution.final (shared_model model) network \/
      exists b next_network,
        Network.Execution.step (shared_model model) roster
          network b next_network.

(* If every reachable source state is final or can step, so is every
   reachable network state. *)
Definition epp_preserves_deadlock_freedom : Prop :=
  WellFormedness.well_formed roster M A program ->
  (forall source_trace source,
    Choreography.Execution.run (shared_model model) roster
      (@source_initial M E Store Input stores input A program)
      source_trace source ->
    Choreography.Execution.final (shared_model model) roster source \/
      exists a next_source,
        Choreography.Execution.step (shared_model model) roster source a
          next_source) ->
  forall network_trace network,
    Network.Execution.run (shared_model model) roster
      (@network_initial M E Store Input stores input roster A program)
      network_trace network ->
    Network.Execution.final (shared_model model) network \/
      exists b next_network,
        Network.Execution.step (shared_model model) roster
          network b next_network.

(* A network deadlock must have a matching source deadlock. *)
Definition deadlock_reflection : Prop :=
  WellFormedness.well_formed roster M A program ->
  forall network_trace network,
    Network.Execution.run (shared_model model) roster
      (@network_initial M E Store Input stores input roster A program)
      network_trace network ->
    (~ Network.Execution.final (shared_model model) network /\
      forall b next_network,
        ~ Network.Execution.step (shared_model model) roster network b
          next_network) ->
    exists source_trace source,
      Choreography.Execution.run (shared_model model) roster
        (@source_initial M E Store Input stores input A program)
        source_trace source /\
      matches model stores input roster A program
        source_trace source network_trace network /\
      (~ Choreography.Execution.final (shared_model model) roster source /\
        forall a next_source,
          ~ Choreography.Execution.step (shared_model model) roster source a
            next_source).

End Contracts.
