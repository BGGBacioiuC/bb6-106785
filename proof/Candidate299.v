(* Constants recorded in head-nearest order. The text files read in tape order. *)
From Coq Require Import Bool Arith List NArith.
Require Import Code Stream299 Reach299 Frames299 Cut299 Trip299 Witness299.
Import ListNotations StreamFrame.
Open Scope list_scope.

Definition edge646 : Side := [
  false;true;false;true;true;true;false;true;true;false;false;false;true;false;true;true;
  true;false;true;false;false;false;true;false;true;true;true;false;true;false;false;false;
  true;true;false;false;true;true;false;true;true;false;false;true;true;false;false;true;
  true;false;true;false;false;true;true;false;true;false;true;true;true;true;false;true;
  false;true;true;true;false;false;true;false;true;false;true;true;false;false;true;true;
  false;true;true;false;true;false;true;false;true;false;true;false;true;true;true;false;
  false;true;true;false;false;false;true;false;true;false;true;true;true;true;true;false;
  false;true;true;false;false;true;false;true;true;true;true;true;false;false;true;false;
  true;false;true;false;true;false;true;false;true;true;false;false;false;true;false;true;
  true;false;false;false;true;false;true;false;true;true;true;true;false;true;false;true;
  true;true;false;true;true;false;false;false;true;true;false;false;false;true;false;true;
  false;true;false;true;true;true;false;true;false;true;false;true;false;true;true;false;
  false;false;true;false;true;false;true;false;true;false;true;true;true;true;true;false;
  false;true;false;true;false;true;false;true;true;false;false;false;true;true;false;false;
  true;true;false;true;true;true;false;true;false;true;false;true;true;true;false;true;
  false;true;false;true;false;true;true;true;false;true;false;true;true;false;false;true;
  true;false;false;true;false;true;false;true;false;true;true;false;false;true;true;false;
  true;true;false;false;false;true;false;true;false;true;true;true;true;false;true;false;
  true;false;true;true;true;false;true;true;false;false;false;true;false;true;false;true;
  true;true;true;true;false;false;true;true;false;false;true;true;false;false;true;false;
  true;true;true;false;true;false;true;true;false;false;true;true;false;true;true;false;
  true;false;true;false;true;false;true;false;true;true;false;false;true;true;true;true;
  true;true;false;false;true;false;true;false;true;true;true;false;true;true;false;false;
  true;true;false;false;true;true;false;false;false;true;false;true;false;true;true;true;
  false;true;false;true;true;false;false;true;true;false;true;true;false;true;true;false;
  false;true;false;true;true;true;false;true;false;true;false;true;true;true;false;true;
  false;true;false;true;true;true;true;true;false;false;true;true;true;false;true;true;
  true;true;false;true;true;false;false;true;false;true;false;true;false;true;true;true;
  false;true;false;true;true;true;true;false;true;true;true;false;true;true;true;false;
  true;true;true;false;true;false;true;true;false;false;false;true;false;true;true;true;
  false;true;false;true;false;true;false;true;true;false;false;false;true;false;true;true;
  true;false;true;false;true;true;true;false;false;true;true;true;false;true;false;true;
  true;false;false;true;true;false;true;true;false;true;true;false;false;false;true;false;
  true;true;true;false;true;false;true;false;true;true;true;true;true;false;false;true;
  false;true;false;true;true;false;false;false;true;true;true;false;true;true;true;true;
  true;false;true;true;true;false;false;true;true;true;true;true;false;false;true;false;
  true;false;true;true;true;true;false;true;true;true;false;true;false;true;false;true;
  true;true;false;true;false;true;false;true;true;true;false;true;true;false;false;true;
  true;false;false;true;false;true;true;true;true;false;true;false;true;true;true;true;
  true;false;false;true;true;false;false;true;false;true;true;true;true;false;true;true;
  false;false;false;true;true;false].
Definition prefix4096 : Side := [
  false;true;false;true;false;true;true;true;false;true;false;true;false;true;true;true;
  false;true;false;false;true;true;false;true;true;false;true;true;false;false;true;false;
  true;false;true;false;true;true;true;false;false;true;false;true;false;true;true;true;
  false;true;true;false;false;false;true;false;true;true;true;true;true;false;true;true;
  false;false;true;false;true;false;true;true;false;false;false;true;true;true;false;true;
  true;true;false;true;false;true;true;true;false;true;false;false;false;true;false;true;
  true;false;false;false;true;true;false;false;false;true;false;true;false;true;false;true;
  true;true;false;true;false;true;true;true;true;false;true;false;true;true;true;true;
  true;false;false;true;false;true;true;true;false;true;true;false;false;false;true;false;
  true;false;true;false;true;true;true;true;true;false;false;true;false;false;true;true;
  true;false;true;true;true;true;true;false;false;true;true;false;false;false;true;false;
  true;true;true;false;false;true;true;true;false;true;false;true;true;true;true;true;
  false;false;true;true;false;false;true;true;false;true;true;false;true;true;true;true;
  false;false;true;false;true;true;true;true;true;false;false;true;false;true;true;true;
  true;true;false;true;true;false;true;true;true;true;true;false;true;false;true;true;
  false;false;false;true;true;false;false;true;true;false;false;true;true;false;false;false;
  true;false;true;true;true;false;false;true;false;true;true;true;false;true;true;true;
  false;true;true;true;true;true;false;false;true;true;false;false;false;true;false;true;
  false;true;false;true;true;true;true;true;false;true;false;false;true;true;true;true;
  false;false;true;false;true;true;true;true;false;true;true;true;false;true;false;true;
  true;true;true;false;true;false;true;true;false;false;true;true;false;false;true;false;
  true;false;true;true;true;true;true;false;false;true;true;false;false;true;true;false;
  true;true;false;true;true;true;false;true;true;false;false;true;true;false;true;true;
  false;true;true;false;false;true;false;true;true;true;true;true;false;false;true;true;
  false;false;true;true;false;true;true;false;false;true;false;true;true;false;false;false;
  true;false;true;false;true;true;true;false;true;false;true;false;true;false;true;true;
  true;false;false;true;true;true;false;true;false;true;false;true;false;true;false;true;
  false;true;false;true;false;true;true;true;false;false;true;false;true;true;true;false;
  true;true;true;false;true;true;false;false;false;true;true;false;false;false;true;false;
  true;false;true;true;true;true;false;true;true;true;true;false;true;false;true;false;
  true;false;true;true;false;false;false;true;true;false;false;false;true;true;false;false;
  false;true;false;true;false;true;true;true;false;false;true;false;true;true;false;false;
  false;true;true;false;false;true;true;false;false;true;false;true;false;true;true;true;
  true;false;true;true;true;true;true;false;false;true;true;false;false;false;true;false;
  true;true;true;false;true;false;true;false;true;true;false;false;false;true;false;true;
  true;true;true;false;true;true;false;false;true;true;false;false;true;false;true;false;
  true;false;true;true;true;false;true;false;true;false;true;true;true;false;false;true;
  true;false;false;false;true;false;true;false;true;true;true;true;true;false;false;false;
  true;true;false;false;false;true;false;true;true;true;false;true;false;true;false;true;
  true;true;false;true;false;true;true;true;true;true;true;false;true;false;true;false;
  true;true;true;false;true;false].
Definition loop4096 : Side := [
  false;true;false;true;true;true;false;true;false;true;false;true;false;true;false;true;
  true;true;true;true;false;false;true;true;false;false;true;true;false;true;true;true;
  false;true;false;true;true;true;true;false;true;false;true;false;true;true;true;true;
  false;true;false;true;true;false;false;false;true;true;false;false;true;true;false;false;
  true;false;true;true;false;false;false;true;false;true;true;false;false;true;true;false;
  true;true;false;false;true;false;true;false;true;true;true;false;true;false;true;false;
  true;true;true;false;true;false;true;false;true;true;true;false;true;false;true;false;
  true;true;false;false;false;true;true;true;false;false;true;false;true;false;true;true;
  true;false;true;false;true;true;true;false;true;false;true;false;true;true;true;false;
  true;false;true;true;true;true;true;false;false;true;true;false;false;true;false;true;
  true;false;false;true;true;false;true;true;false;false;true;false;true;true;true;true;
  true;false;false;false;true;false;true;false;true;true;true;true;true;false;false;true;
  true;false;true;true;false;true;true;false;false;true;true;false;false;false;true;false;
  true;true;true;true;true;false;true;true;false;false;true;false;true;true;true;true;
  true;false;true;true;false;true;true;true;true;false;true;false;true;true;true;false;
  true;false;true;false;true;false;true;true;false;false;false;true;true;false;false;false;
  true;false;true;false;true;false;true;true;true;false;true;true;false;false;false;true;
  true;false;false;true;true;false;false;true;false;true;true;false;false;false;true;true;
  false;false;true;true;false;true;true;false;true;false;false;true;true;true;false;true;
  true;false;false;false;true;false;true;true;false;false;true;true;false;false;true;false;
  true;false;true;false;true;false;true;false;true;false;true;false;true;false;true;false;
  true;false;true;true;true;false;true;false;true;true;true;true;true;false;false;true;
  false;true;true;false;false;true;true;false;false;true;false;true;false;true;true;true;
  false;true;false;true;true;true;false;true;false;true;true;true;false;true;false;true;
  false;true;true;true;true;false;true;true;true;false;true;false;false;true;true;false;
  false;true;false;true;false;true;true;true;false;true;false;true;false;true;true;false;
  false;false;true;true;true;false;false;true;false;true;false;true;true;true;false;true;
  false;true;true;false;false;false;true;false;true;true;false;false;false;true;true;false;
  false;false;true;false;true;false;true;true;true;true;false;true;false;true;false;true;
  true;true;false;true;false;true;true;true;false;true;false;true;false;true;false;true;
  true;true;false;false;true;false;true;false;true;false;true;true;true;true;true;false;
  false;false;true;false;true;false;true;true;true;true;false;true;false;true;true;false;
  false;false;true;true;false;false;true;true;false;true;true;false;false;true;false;true;
  false;true;false;true;false;true;true;true;false;false;true;false;true;false;true;true;
  false;false;true;true;false;false;true;false;true;true;true;true;false;true;false;true;
  true;true;true;true;false;false;true;true;false;true;false;true;true;false;false;false;
  true;false;true;true;true;false;true;true;true;false;true;true;true;false;true;true;
  false;false;false;true;false;true;false;true;false;true;true;true;false;true;true;false;
  false;false;true;false;true;true;true;true;false;true;true;true;false;true;true;true;
  true;true;true;false;true;false;true;true;false;false;true;false;false;true;true;false;
  true;false;true;false;true;false].

Theorem candidate_criterion :
 reaches_edge edge646 = true -> closes_edge edge646 = true -> ~ halts tm299.
Proof. exact (replay_sound edge646). Qed.
Print Assumptions candidate_criterion.
Theorem edge_length : length edge646 = 646.
Proof. reflexivity. Qed.

(* Short comparisons only. Neither one evaluates the full premise. *)
Theorem loop_sample :
 matches299 loop4096 (block299 (Some (start (F edge646 [])))) = true.
Proof. Time vm_compute. reflexivity. Time Qed.
Print Assumptions loop_sample.
Theorem prefix_sample :
 matches299 prefix4096 (block299 (Some (start initial299))) = true.
Proof. Time vm_compute. reflexivity. Time Qed.
Print Assumptions prefix_sample.
