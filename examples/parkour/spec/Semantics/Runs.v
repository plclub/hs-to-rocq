From Stdlib Require Import Lists.List.
Import ListNotations.

(* Lists record actions in execution order. Each step extends a completed
   prefix by one action. Readiness requires a final state or a real step. *)
Section Runs.
Context {S A : Type}.
Variable step : S -> A -> S -> Prop.

Inductive finite_run : S -> list A -> S -> Prop :=
| RunRefl s : finite_run s [] s
| RunSnoc s tr x a y :
    finite_run s tr x -> step x a y ->
    finite_run s (tr ++ [a]) y.

Variable final : S -> Prop.

Definition ready (s : S) : Prop :=
  final s \/ exists a y, step s a y.

Definition stuck (s : S) : Prop :=
  ~ final s /\ forall a y, ~ step s a y.

Definition deadlock_free (s : S) : Prop :=
  forall tr y, finite_run s tr y -> ready y.

End Runs.
