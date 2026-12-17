From ParkourTheories Require Projection.Contracts Protocols.ClientContracts
  Projection.Matching.PrefixRelation Tests.Projection.RunCorrespondenceTypes
  Tests.Protocols.QuorumWellFormedness Tests.Protocols.QuorumProgress.

(* Check the propositions themselves, independently of their inhabitants.
   The frozen library types take the concrete matching relation as an input. *)
Section Library.
Context (M E : Type -> Type) (Store Input : Type).
Variable model : LocalEffects.local_model M E Parkour.Symbol.Symbol
  (Store * Input).
Variable stores : Parkour.Symbol.Symbol -> Store.
Variable input : Input.
Variable R : list Parkour.Symbol.Symbol.
Variable A : Parkour.Symbol.Symbol -> Type.
Variable c : forall p, Choreography.Choreo2.Choreo M p (A p).
Import RunCorrespondenceTypes.

Definition correspondence :
  Contracts.network_run_has_source model stores input R A c =
  RunAndProgressTypes.network_run_has_source M E Store Input
    model stores input R A c (PrefixRelation.matches model stores input R A c)
  := eq_refl.

Definition readiness :
  Contracts.matched_ready model stores input R A c =
  RunAndProgressTypes.matched_ready M E Store Input
    model stores input R A c (PrefixRelation.matches model stores input R A c)
  := eq_refl.

Definition preservation :
  Contracts.epp_preserves_deadlock_freedom model stores input R A c =
  RunAndProgressTypes.epp_preserves_deadlock_freedom M E Store Input
    model stores input R A c
  := eq_refl.

Definition reflection :
  Contracts.deadlock_reflection model stores input R A c =
  RunAndProgressTypes.deadlock_reflection M E Store Input
    model stores input R A c (PrefixRelation.matches model stores input R A c)
  := eq_refl.
End Library.

Definition quorum_well_formed :
  ClientContracts.quorum_well_formed =
  QuorumWellFormedness.quorum_client_contract := eq_refl.

Definition quorum_deadlock_freedom :
  ClientContracts.quorum_deadlock_freedom =
  QuorumProgress.quorum_deadlock_freedom_expected := eq_refl.
