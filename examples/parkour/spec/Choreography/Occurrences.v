From Stdlib Require Import Lists.List.
Import ListNotations.

(* Source edges, deliberately independent of transport session identifiers. *)
Inductive source_edge := BindPrefix | BindBody | AppFunction | AppArgument |
  ChoiceBody.
Definition occurrence := list source_edge.
Definition child (o : occurrence) e := o ++ [e].
