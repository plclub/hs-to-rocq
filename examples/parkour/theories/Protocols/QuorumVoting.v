From Stdlib Require Import Lists.List.
From ParkourTheories.Choreography Require Import WellFormedness.
From ParkourTheories Require Projection.Progress Protocols.ClientContracts.
Require Main Choreography.Choreo2 Control.Monad.Tree Data.Functor GHC.Base.
Require Import Parkour.Codec.
Import ClientContracts (quorum_roles).

Lemma bool_wire : wire_law show_bool read_bool.
Proof.
  intros []; reflexivity.
Qed.

Ltac quorum_structure :=
  first
  [ eapply WFPure; intros; reflexivity
  | eapply WFLocally;
      [ | intros; reflexivity ];
      unfold quorum_roles; cbn [In]; auto
  | eapply WFComm;
      [ | | | intros; reflexivity ];
      try (solve [unfold quorum_roles; cbn [In]; auto]); intros; apply bool_wire
  | eapply WFApp;
      [ | | intros; reflexivity ];
      quorum_structure
  | eapply WFBind;
      [ | | intros; reflexivity ];
      [ quorum_structure | intros; quorum_structure ] ].

Theorem quorum_well_formed : ClientContracts.quorum_well_formed.
Proof.
  split.
  - unfold quorum_roles.
    repeat first [apply NoDup_cons | apply NoDup_nil];
      vm_compute; intuition discriminate.
  - eexists.
    cbn [Main.quorumVoting Choreography.Choreo2.locally
      Choreography.Choreo2.op_z7eUz7eUzg__
      Choreography.Choreo2.op_z7eUzg__
      Control.Monad.Tree.par Data.Functor.void
      GHC.Base.op_zgzgze__ GHC.Base.op_zgzg__
      GHC.Base.op_zlztzg__ GHC.Base.fmap GHC.Base.op_zlzd__].
    quorum_structure.
Qed.

Theorem quorum_deadlock_freedom : ClientContracts.quorum_deadlock_freedom.
Proof.
  intros E Store Input model stores input.
  exact (Progress.epp_preserves_deadlock_freedom
    model stores input quorum_roles (fun _ => unit) (@Main.quorumVoting)
    quorum_well_formed).
Qed.
