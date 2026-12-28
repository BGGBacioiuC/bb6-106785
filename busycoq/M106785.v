(* The exact BusyCoq goal and the two open computational checks. *)
From Coq Require Import Strings.String Lia.
Require Import Stream299 Witness299 Candidate299 BusyBridge.
Local Close Scope sym_scope.
Local Open Scope nat_scope.

Module M106785.
Definition tm := Individual62.TM_from_str
  "1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC"%string.

Theorem table_agreement : compatible6 tm299 tm.
Proof.
 intros [|[|[|[|[|[|n]]]]]] b H; try lia;
      destruct b; vm_compute; intuition lia.
Qed.

Theorem nonhalt_if :
 reaches_edge edge646 = true -> closes_edge edge646 = true ->
 ~ BI.halts tm BI.c0.
Proof.
 intros A B. exact (transport6 tm299 tm table_agreement (candidate_criterion A B)).
Qed.
Theorem subtree_if :
 reaches_edge edge646 = true -> closes_edge edge646 = true ->
 BE.subtree_known tm.
Proof. intros A B. exact (cover6 _ (nonhalt_if A B)). Qed.
End M106785.
Print M106785.tm.
Check M106785.nonhalt_if.
Check M106785.subtree_if.
Print Assumptions M106785.table_agreement.
Print Assumptions M106785.nonhalt_if.
Print Assumptions M106785.subtree_if.
