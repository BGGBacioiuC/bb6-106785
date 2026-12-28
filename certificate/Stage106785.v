(* Optional application to the 449-entry list at BusyCoq commit 88c1f48.
   This does not rebuild the enumeration or assume that the other roots
   have been decided. The machine theorem is independent of this file. *)
From Coq Require Import List String Bool.
From BusyCoq Require Import Individual62 S2Core BB6Increment BB6Holdouts
  BB6Stream Statement106785.
Local Close Scope sym_scope.
Local Open Scope string_scope.

Module Stage106785.
Definition code := Statement106785.code.
Definition need s := Known (TM_from_str s).
Definition keep s := negb (String.eqb s code).
Definition remaining := filter keep final_holdouts.

Example size_before : List.length final_holdouts = 449.
Proof. vm_compute. reflexivity. Qed.
Example position : List.nth 287 final_holdouts "" = code.
Proof. vm_compute. reflexivity. Qed.
Example size_after : List.length remaining = 448.
Proof. vm_compute. reflexivity. Qed.
Example increment_untouched :
  filter keep stage3_increment = stage3_increment.
Proof. vm_compute. reflexivity. Qed.

(* Covers all completions of the undefined F0 transition. *)
Theorem solved : need code.
Proof. exact (S2Core.forever M106785.nonhalt). Qed.

Theorem restore xs : Forall need (filter keep xs) -> Forall need xs.
Proof.
  rewrite !Forall_forall. intros H s Hin.
  destruct (String.eqb_spec s code) as [->|N]; [exact solved|].
  apply H. rewrite filter_In. split; [exact Hin|].
  unfold keep. apply String.eqb_neq in N. now rewrite N.
Qed.
Lemma reduce_list xs : Correct xs -> Correct (filter keep xs).
Proof. intros given rest. exact (given (restore xs rest)). Qed.
Theorem reduce : FinalCorrect -> Correct remaining.
Proof. exact (reduce_list final_holdouts). Qed.
Theorem apply_stage2 :
  (IncrementDecided -> FinalCorrect) -> IncrementDecided -> Correct remaining.
Proof. intros orig inc. exact (reduce (orig inc)). Qed.
Check position.
Check size_before.
Check size_after.
Check increment_untouched.
Check solved.
Check apply_stage2.
Print Assumptions solved.
Print Assumptions apply_stage2.
End Stage106785.
