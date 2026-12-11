(* isDigit, isOctDigit, isHexDigit and isSpace agree with GHC's Data.Char.
   Char is N here, so characters are written as their code points. *)

Require Import Coq.NArith.NArith.
Require Import Coq.Lists.List.
Import ListNotations.

Require Import GHC.Base.
Require Import GHC.Unicode.

(* isDigit '/' == False, isDigit '\NUL' == False, isDigit ':' == False *)
Example isDigit_slash : isDigit 47%N = false. Proof. reflexivity. Qed.
Example isDigit_nul   : isDigit 0%N = false.  Proof. reflexivity. Qed.
Example isDigit_colon : isDigit 58%N = false. Proof. reflexivity. Qed.
Example isDigit_zero  : isDigit 48%N = true.  Proof. reflexivity. Qed.
Example isDigit_nine  : isDigit 57%N = true.  Proof. reflexivity. Qed.

(* isOctDigit '/' == False, isOctDigit '7' == True, isOctDigit '8' == False *)
Example isOctDigit_slash : isOctDigit 47%N = false. Proof. reflexivity. Qed.
Example isOctDigit_seven : isOctDigit 55%N = true.  Proof. reflexivity. Qed.
Example isOctDigit_eight : isOctDigit 56%N = false. Proof. reflexivity. Qed.

(* isHexDigit ':' == False, isHexDigit '@' == False, isHexDigit '`' == False *)
Example isHexDigit_colon    : isHexDigit 58%N = false. Proof. reflexivity. Qed.
Example isHexDigit_at       : isHexDigit 64%N = false. Proof. reflexivity. Qed.
Example isHexDigit_backtick : isHexDigit 96%N = false. Proof. reflexivity. Qed.
Example isHexDigit_F        : isHexDigit 70%N = true.  Proof. reflexivity. Qed.
Example isHexDigit_G        : isHexDigit 71%N = false. Proof. reflexivity. Qed.
Example isHexDigit_f        : isHexDigit 102%N = true. Proof. reflexivity. Qed.
Example isHexDigit_g        : isHexDigit 103%N = false. Proof. reflexivity. Qed.

(* isSpace '\NUL' == False, isSpace '\t' == True, isSpace '\r' == True,
   isSpace '\SO' == False, isSpace ' ' == True, isSpace '\160' == True *)
Example isSpace_nul  : isSpace 0%N = false.   Proof. reflexivity. Qed.
Example isSpace_bs   : isSpace 8%N = false.   Proof. reflexivity. Qed.
Example isSpace_tab  : isSpace 9%N = true.    Proof. reflexivity. Qed.
Example isSpace_cr   : isSpace 13%N = true.   Proof. reflexivity. Qed.
Example isSpace_so   : isSpace 14%N = false.  Proof. reflexivity. Qed.
Example isSpace_sp   : isSpace 32%N = true.   Proof. reflexivity. Qed.
Example isSpace_nbsp : isSpace 160%N = true.  Proof. reflexivity. Qed.

(* Every code point below 888 (where isSpace does not call iswspace), checked
   against the ranges in GHC's definitions. *)
Definition below888 : list N := map N.of_nat (seq 0 888).

Example isDigit_ranges :
  forallb (fun n => Bool.eqb (isDigit n) ((48 <=? n) && (n <=? 57))%N) below888 = true.
Proof. vm_compute. reflexivity. Qed.

Example isOctDigit_ranges :
  forallb (fun n => Bool.eqb (isOctDigit n) ((48 <=? n) && (n <=? 55))%N) below888 = true.
Proof. vm_compute. reflexivity. Qed.

Example isHexDigit_ranges :
  forallb (fun n => Bool.eqb (isHexDigit n)
                     (((48 <=? n) && (n <=? 57)) || ((65 <=? n) && (n <=? 70))
                      || ((97 <=? n) && (n <=? 102)))%N) below888 = true.
Proof. vm_compute. reflexivity. Qed.

Example isSpace_ranges :
  forallb (fun n => Bool.eqb (isSpace n)
                     ((n =? 32) || ((9 <=? n) && (n <=? 13)) || (n =? 160))%N) below888 = true.
Proof. vm_compute. reflexivity. Qed.
