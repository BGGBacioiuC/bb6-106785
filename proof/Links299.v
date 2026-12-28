(* Check the last few trips without assuming either checkpoint is reachable. *)
From Coq Require Import Bool Arith List NArith.
Require Import Code Stream299 Reach299 Frames299 Cut299 Trip299 Witness299 Candidate299.
Import ListNotations StreamFrame.
Open Scope list_scope.

Definition gate597 : Side := [
  false;true;false;true;true;true;false;false;true;true;true;false;true;true;false;false;
  false;true;false;true;true;true;false;false;true;true;true;false;false;true;false;true;
  false;true;true;true;false;true;false;true;true;true;true;false;true;false;true;true;
  true;false;true;true;false;false;true;true;false;false;true;false;true;true;true;false;
  true;false;true;false;true;true;false;false;false;true;false;true;true;true;false;true;
  false;true;false;true;false;true;true;false;false;false;true;true;false;false;true;true;
  false;true;true;false;true;true;false;false;true;true;false;false;true;false;true;true;
  true;true;false;true;true;true;true;true;true;true;true;false;false;true;false;true;
  true;true;true;true;false;false;true;false;true;true;false;false;true;true;false;false;
  true;false;true;true;false;false;true;true;false;false;true;false;true;true;false;false;
  true;true;false;true;true;false;false;true;false;true;true;false;false;false;true;false;
  true;true;true;true;false;true;false;true;true;true;false;true;true;false;false;true;
  false;true;true;true;true;true;false;false;true;false;true;true;false;false;true;true;
  false;true;true;true;true;false;true;false;true;false;true;true;false;false;true;true;
  false;false;true;false;true;false;true;true;true;true;false;true;false;true;false;true;
  true;true;false;true;false;true;true;true;false;true;false;true;false;true;true;true;
  false;true;true;false;false;false;true;false;true;true;true;false;true;false;false;false;
  true;false;true;true;false;false;true;true;false;false;true;false;true;true;false;false;
  false;true;false;true;false;true;false;true;false;true;false;true;true;false;false;false;
  true;false;true;true;true;true;false;true;false;true;true;true;true;true;false;true;
  true;false;true;true;true;false;true;false;true;true;true;false;true;false;true;false;
  true;true;true;false;true;false;true;false;true;true;true;true;true;false;true;true;
  false;false;true;false;true;true;false;false;false;true;true;false;false;false;true;false;
  true;true;true;false;true;false;true;true;true;false;true;false;true;false;true;true;
  false;false;false;true;false;true;true;true;false;true;false;true;true;true;true;true;
  false;true;true;false;true;true;false;true;true;true;true;true;false;true;true;true;
  false;true;false;true;false;true;true;true;true;false;true;true;true;false;true;false;
  false;false;true;true;false;false;true;true;false;false;true;false;true;true;true;true;
  false;true;false;true;false;true;true;true;false;false;true;true;false;false;false;true;
  false;true;false;true;true;false;false;false;true;false;true;false;true;true;false;false;
  true;false;false;false;true;false;true;true;true;false;true;false;true;true;true;false;
  true;false;true;false;true;true;true;true;false;true;true;true;false;true;false;true;
  true;false;false;false;true;false;true;true;true;true;true;false;false;true;true;false;
  false;true;true;false;false;true;false;true;true;true;true;false;true;true;true;false;
  false;true;false;true;false;true;false;true;true;true;false;false;true;true;true;false;
  true;true;false;false;false;true;false;true;true;true;true;true;false;true;true;false;
  false;true;false;true;false;true;false;true;false;true;false;true;true;true;true;false;
  true;true;true;false;false].
(* A connection holds for every possible hidden continuation. This permits
   different chunks to be computed independently and composed later. *)
Definition connects299 (a b:Frame) :=
  forall c, covers a c -> exists d, reach tm299 c d /\ covers b d.

Lemma compose299 a b c :
  connects299 a b -> connects299 b c -> connects299 a c.
Proof.
  intros P Q x H.
  destruct (P x H) as (y&A&B). destruct (Q y B) as (z&C&D).
  exists z. split; [exact (Crossing.combine _ _ _ A C)|exact D].
Qed.

Definition segment299 (a:Frame) (bits:Side) n m :=
  matches299 bits (repeat299 n m (Some (start a))).

Lemma segment_sound299 a bits n m :
  segment299 a bits n m = true -> connects299 a (F bits []).
Proof.
  unfold segment299, matches299.
  destruct (repeat299 n m (Some (start a))) as [g|] eqn:E; [|discriminate].
  intros A c H.
  destruct (repeat_ok n m _ _ c E H) as (d&R&C).
  exists d. split; [exact R|exact (cover_start bits (data g) _ A C)].
Qed.

Definition gate299 := F gate597 [].
Definition edge299 := F edge646 [].

Lemma close_strict299 a bits n m :
  segment299 a bits n (N.succ m) = true ->
  forall c, covers a c ->
  exists d, progress tm299 c d /\ covers (F bits []) d.
Proof.
  unfold segment299, matches299.
  destruct (repeat299 n (N.succ m) (Some (start a))) as [g|] eqn:E; [|discriminate].
  intros A c H.
  destruct (strict_repeat n m _ _ c E H) as (d&R&C).
  exists d. split; [exact R|exact (cover_start bits (data g) _ A C)].
Qed.

(* This positive link is checked in full from the specified 597 cells.
   No reachability hypothesis or earlier computation enters its proof. *)
Lemma tail_check299 : segment299 gate299 edge646 0%N (N.succ 3196%N) = true.
Proof. Time vm_compute. reflexivity. Time Qed.

Theorem tail_progress299 c :
  covers gate299 c ->
  exists d, progress tm299 c d /\ covers edge299 d.
Proof.
  exact (close_strict299 gate299 edge646 0%N 3196%N tail_check299 c).
Qed.

(* Either outstanding connection can be supplied as a chain of smaller
   ones. Only the checked tail must guarantee strictly positive progress. *)
Theorem links_criterion299 :
  connects299 initial299 gate299 ->
  connects299 edge299 gate299 -> ~ halts tm299.
Proof.
  intros P Q.
  destruct initial_ok as (c&A&B).
  destruct (P c B) as (d&C&D).
  apply (@infinite tm299 (covers gate299) d).
  - exact (Crossing.combine _ _ _ A C).
  - exact D.
  - intros e H.
    destruct (tail_progress299 e H) as (f&T&F).
    destruct (Q f F) as (g&U&G).
    exists g. split; [exact (join T U)|exact G].
Qed.

(* One way to finish the two connections. These tests are open. *)
Theorem split_criterion299 :
  segment299 initial299 gate597 262143%N 899%N = true ->
  segment299 edge299 gate597 148209%N 0%N = true -> ~ halts tm299.
Proof.
  intros A B. apply links_criterion299.
  - exact (segment_sound299 initial299 gate597 262143%N 899%N A).
  - exact (segment_sound299 edge299 gate597 148209%N 0%N B).
Qed.
Print Assumptions tail_progress299.
Print Assumptions compose299.
Print Assumptions segment_sound299.
Print Assumptions links_criterion299.
Print Assumptions split_criterion299.
