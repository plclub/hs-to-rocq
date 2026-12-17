From Stdlib Require Import Lists.List Strings.String.
From ParkourTheories.Choreography Require Import WellFormedness.
From ParkourTheories Require Semantics.LocalEffects Semantics.SharedState
  Choreography.Execution Network.Execution Projection.Matching.PrefixRelation.
Require Main Parkour.Runtime GHC.Base.
Require Import Parkour.Symbol.
Import ListNotations.

(* Both contracts use the same four participants of Main.quorumVoting. *)
Definition quorum_roles : list Symbol :=
  [GHC.Base.hs_string__ "candidate";
   GHC.Base.hs_string__ "voter1";
   GHC.Base.hs_string__ "voter2";
   GHC.Base.hs_string__ "voter3"].

Definition quorum_well_formed : Prop :=
  well_formed quorum_roles Parkour.Runtime.IO
    (fun _ : Symbol => unit) (@Main.quorumVoting).

(* Local effects may block. The corollary transfers source deadlock freedom;
   it does not assume that STM, or any other local effect, is total. *)
Definition quorum_deadlock_freedom : Prop :=
  forall (E : Type -> Type) (Store Input : Type)
    (model : LocalEffects.local_model Parkour.Runtime.IO E Symbol
      (Store * Input))
    (stores : Symbol -> Store) (input : Input),
  (forall source_trace source,
    Choreography.Execution.run (SharedState.shared_model model) quorum_roles
      (Choreography.Execution.initial (@Main.quorumVoting) (stores, input))
      source_trace source ->
    Choreography.Execution.final (SharedState.shared_model model)
      quorum_roles source \/
      exists action next_source,
        Choreography.Execution.step (SharedState.shared_model model)
          quorum_roles source action next_source) ->
  forall network_trace network,
    Network.Execution.run (SharedState.shared_model model) quorum_roles
      (@PrefixRelation.network_initial Parkour.Runtime.IO E Store Input
        stores input quorum_roles (fun _ => unit) (@Main.quorumVoting))
      network_trace network ->
    Network.Execution.final (SharedState.shared_model model) network \/
      exists action next_network,
        Network.Execution.step (SharedState.shared_model model)
          quorum_roles network action next_network.
