From Stdlib Require Import Lists.List.
From ParkourTheories.Choreography Require Import Occurrences.
Require Import Choreography.Network.
Import ListNotations.

(* Only App extends the generated structural session. Bind and Cond retain
   their incoming session. This is a calculation on source positions, not
   an endpoint projector or a replacement for generated epp. *)
Fixpoint session_at (o : occurrence) (sid : SessionId) : SessionId :=
  match o with
  | [] => sid
  | AppFunction :: rest =>
      session_at rest (Nest (Data.Either.Left tt) sid)
  | AppArgument :: rest =>
      session_at rest (Nest (Data.Either.Right tt) sid)
  | _ :: rest => session_at rest sid
  end.
