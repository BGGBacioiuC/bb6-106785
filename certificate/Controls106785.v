(* Quick behavioral tests. The non-halting theorem does not import these. *)
From BusyCoq Require Import Individual62 BB6StreamEngine.
From Coq Require Import List.
Import ListNotations Stream106785.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Module Controls106785.
Example correct : section 2 721 initial w01 = true.
Proof. vm_check_eq. Qed.
Example one_early : section 2 720 initial w01 = false.
Proof. vm_check_eq. Qed.
Example one_late : section 2 722 initial w01 = false.
Proof. vm_check_eq. Qed.
Example wrong_edge : section 2 721 initial w03 = false.
Proof. vm_check_eq. Qed.
Example no_left : section 2 721 [] w01 = false.
Proof. vm_check_eq. Qed.

(* Start with no visible right cells and remove five 12-bit blocks
   from the far end of w03. The same 65,536-trip test then fails. *)
Definition enough w :=
  match replay table 15 4095 w (Tail G) with At _ _ => true | Failed => false end.
Example full_288 : enough w03 = true.
Proof. vm_check_eq. Qed.
Example short_228 : enough (firstn 19 w03) = false.
Proof. vm_check_eq. Qed.
End Controls106785.
