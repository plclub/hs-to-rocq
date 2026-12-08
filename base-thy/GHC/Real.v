(* The Num and Fractional instances for Rational agree with GHC's Ratio
   Integer: values checked against GHC, and denominators checked as well,
   because Q's equality cannot tell 2/2 from 1/1 but [denominator] can.
   Values are written with Qmake (GHC.Base's notations take # and ==), and
   division as op_zs__: inside an argument of type Q, `/` would be Qdiv. *)

Require Import Coq.ZArith.ZArith.
Require Import Coq.QArith.QArith.
Require Coq.QArith.Qabs.
Require Coq.Strings.String.
Import Coq.Strings.String.StringSyntax.

Require Import GHC.Base.
Require Import GHC.Num.
Require Import GHC.Real.
Require GHC.Err.

(* negate (2 % 1) == (-2) % 1 *)
Example negate_two : GHC.Num.negate (Qmake 2 1) = Qmake (-2) 1.
Proof. reflexivity. Qed.

(* abs ((-2) % 1) == 2 % 1 *)
Example abs_minus_two : GHC.Num.abs (Qmake (-2) 1) = Qmake 2 1.
Proof. reflexivity. Qed.

(* signum ((-2) % 3) == (-1) % 1, and its denominator is 1 *)
Example signum_minus_two_thirds : GHC.Num.signum (Qmake (-2) 3) = Qmake (-1) 1.
Proof. reflexivity. Qed.

Example signum_denominator : denominator (GHC.Num.signum (Qmake (-2) 3)) = 1%positive.
Proof. reflexivity. Qed.

(* (1 % 2) / (1 % 2) == 1 % 1: reduced, so the denominator is 1, not 2 *)
Example div_half_by_half : GHC.Real.op_zs__ (Qmake 1 2) (Qmake 1 2) = Qmake 1 1.
Proof. reflexivity. Qed.

Example div_denominator :
  denominator (GHC.Real.op_zs__ (Qmake 1 2) (Qmake 1 2)) = 1%positive.
Proof. reflexivity. Qed.

(* recip ((-2) % 4) == (-2) % 1 *)
Example recip_minus_half : recip (Qmake (-2) 4) = Qmake (-2) 1.
Proof. reflexivity. Qed.

(* x / 0 and recip 0 raise in GHC; here they are the opaque error. *)
Example div_by_zero :
  GHC.Real.op_zs__ (Qmake 1 1) (Qmake 0 1)
  = GHC.Err.error (GHC.Base.hs_string__ "Ratio has zero denominator").
Proof. reflexivity. Qed.

Example recip_zero :
  recip (Qmake 0 1) = GHC.Err.error (GHC.Base.hs_string__ "Ratio has zero denominator").
Proof. reflexivity. Qed.

(* The laws, for every value. *)
Lemma negate_is_Qopp : forall q : Rational, GHC.Num.negate q = Qopp q.
Proof. reflexivity. Qed.

Lemma abs_is_Qabs : forall q : Rational, GHC.Num.abs q = Qabs.Qabs q.
Proof. reflexivity. Qed.

Lemma signum_denominator_one :
  forall q : Rational, denominator (GHC.Num.signum q) = 1%positive.
Proof. reflexivity. Qed.

Lemma div_is_Qdiv :
  forall x y : Rational, ~ Qeq y (Qmake 0 1) -> Qeq (GHC.Real.op_zs__ x y) (Qdiv x y).
Proof.
  intros x y Hy. simpl. unfold Qdiv_hs.
  destruct (Qeq_bool y (Qmake 0 1)) eqn:E.
  - apply Qeq_bool_eq in E. contradiction.
  - apply Qred_correct.
Qed.

Lemma recip_is_Qinv :
  forall x : Rational, ~ Qeq x (Qmake 0 1) -> Qeq (recip x) (Qinv x).
Proof.
  intros x Hx. simpl. unfold Qrecip_hs.
  destruct (Qeq_bool x (Qmake 0 1)) eqn:E.
  - apply Qeq_bool_eq in E. contradiction.
  - apply Qred_correct.
Qed.

(* Integral Int: div rounds toward negative infinity, as GHC's div does, and
   agrees with divMod (it used to be the remainder, Z.rem). *)
Example div_7_2 : GHC.Real.div (7%Z : Int) 2%Z = 3%Z.
Proof. reflexivity. Qed.

Example div_minus_7_2 : GHC.Real.div ((-7)%Z : Int) 2%Z = (-4)%Z.
Proof. reflexivity. Qed.

Example div_7_minus_2 : GHC.Real.div (7%Z : Int) (-2)%Z = (-4)%Z.
Proof. reflexivity. Qed.

Lemma div_is_fst_divMod : forall x y : Int, GHC.Real.div x y = fst (GHC.Real.divMod x y).
Proof. reflexivity. Qed.
