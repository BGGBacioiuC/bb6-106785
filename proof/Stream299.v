(* BB(6) #299, machine 106785. One excursion over any word of the
   indicated alphabet. This file proves a rule, not non-halting.
   Built with the BB Return Decider's crossing-history checker.
   Related work: Busy Beaver Explorer, machine 106785, and BusyCoq PR 168. *)
From Coq Require Import Strings.String List Bool Arith Lia.
Require Import Code.
Import ListNotations.
Open Scope list_scope.
Definition tm299 : Table := parse "1RB1LD_1RC0RC_1LD0RE_0LB0LA_0RF1LA_---1RC"%string.
Inductive Piece := Z | U | V.
Definition history (a:Piece) : @History nat :=
 match a with Z => [(2,3)] | U => [(5,0);(1,0);(4,3)] | V => [(2,3);(4,0);(1,1);(2,3)] end.
Definition word (a:Piece) : list bool :=
 match a with Z => [true;false;true;true;true;false] | U => [true;false;true;true;false] | V => [true;false;true;true;true] end.
Definition pad2 (a:Piece) : list bool :=
 match a with V => [true;true] | _ => [true;false] end.
Definition adjust (a:Piece) := match a with Z => 0 | U => 8 | V => 5 end.
Definition cost (a:Piece) := match a with U => 36 | _ => 38 end.
Definition inner (a:Piece) := match a with
 | Z => [true;false;true;true] | _ => [true;false;true] end.
Lemma split_piece a : word a = inner a ++ pad2 a.
Proof. now destruct a. Qed.

Fixpoint strip (h d:@History nat) (xs ys:list bool)
   (cuts : list (@History nat)) (n:nat) : bool :=
 match xs,ys,cuts with
 | [],[],[] => hist_eq h d && Nat.eqb n 0
 | x::xs,y::ys,j::js =>
   let k := List.length h + List.length j in
   check_cell tm299 h x y j k && Nat.leb k n && strip j d xs ys js (n-k)
 | _,_,_ => false end.

Lemma strip_ok h d xs ys cuts n :
 strip h d xs ys cuts n = true ->
 forall t u m, Batch tm299 d t u m ->
  Batch tm299 h (xs++t) (ys++u) (n+m).
Proof.
 revert h ys cuts n. induction xs as [|x xs IH]; intros h [|y ys] [|j js] n;
   cbn [strip]; try discriminate.
 - rewrite andb_true_iff,Nat.eqb_eq. intros [H ->] t u m B.
   now rewrite (hist_eq_sound _ _ H).
 - rewrite !andb_true_iff,Nat.leb_le. intros [[H L] S] t u m B.
   specialize (IH _ _ _ _ S _ _ _ B).
   pose proof (link (check_cell_sound _ _ _ _ _ _ H) IH) as P.
   replace (List.length h + List.length j + (n-(List.length h + List.length j)+m))
     with (n+m) in P by lia. exact P.
Qed.

Definition witness (a b:Piece) : list (@History nat) := match a,b with
 | Z,Z => [[(4,0);(1,0)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(2,3)]]
 | Z,U => [[(4,0);(1,0)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,3);(2,1);(2,3)];[(5,0);(1,0);(4,3)]]
 | Z,V => [[(4,0);(1,0)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)]]
 | U,Z => [[(2,3);(2,3);(5,0);(1,0)];[(4,0);(1,0);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(2,3)]]
 | U,U => [[(2,3);(2,3);(5,0);(1,0)];[(4,0);(1,0);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,3);(2,1);(2,3)];[(5,0);(1,0);(4,3)]]
 | U,V => [[(2,3);(2,3);(5,0);(1,0)];[(4,0);(1,0);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)]]
 | V,Z => [[(4,0);(1,0);(2,3)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(2,3)]]
 | V,U => [[(4,0);(1,0);(2,3)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,3);(2,1);(2,3)];[(5,0);(1,0);(4,3)]]
 | V,V => [[(4,0);(1,0);(2,3)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)]]
 end.

Lemma local_rule a b :
 strip (history a) (history b) (word b) (pad2 a ++ inner b)
       (witness a b) (cost b + adjust a - adjust b) = true.
Proof. destruct a,b; vm_compute; reflexivity. Qed.

Definition ending : list bool := [true;false;true;true;true;true;false;true;true;true;false;true;false;true;true;true;false;true;false;true;true;true;true;false;true;true;false;true;false;true;true;false;true;false;true;true;true;true;false;true;true;true;true;false;true;true;false;true;false;true;true;true;false;true;false;true;true;true;true;false;true;true;true;true;false;true;true;false;true;false;true;true;true;true;false;true;true;true;true;false;true;true;true;true;false;true;true;true;false;true;false;true;true;true;false;true;false;true;true;true;true;false;true;true;true;false;true;false;true;true;false;true;false;true;true;true;true;false;true;true;true;false;true;false;true;true;true;true;false;true;true;true;false;true;false;true;true;true;false;true;false;true;true;true;true;false;true;true;true;false;true;false;true;true;true;false;true;false;true;true;true].
Definition last_word : list bool := ending ++ repeat false 0.
Lemma initial_rule :
 strip (history Z) [] (last_word ++ [false;false]) (pad2 Z ++ last_word)
   [[(4,0);(1,0)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(4,0);(1,0);(2,3)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(2,3)];[(4,0);(1,0)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(2,3)];[(4,0);(1,0)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(4,0);(1,0);(2,3)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,3);(2,1);(2,3)];[(5,0);(1,0);(4,3)];[(2,3);(2,3);(5,0);(1,0)];[(4,0);(1,0);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,3);(2,1);(2,3)];[(5,0);(1,0);(4,3)];[(2,3);(2,3);(5,0);(1,0)];[(4,0);(1,0);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(4,0);(1,0);(2,3)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(4,0);(1,0);(2,3)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,3);(2,1);(2,3)];[(5,0);(1,0);(4,3)];[(2,3);(2,3);(5,0);(1,0)];[(4,0);(1,0);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(2,3)];[(4,0);(1,0)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(4,0);(1,0);(2,3)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(4,0);(1,0);(2,3)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,3);(2,1);(2,3)];[(5,0);(1,0);(4,3)];[(2,3);(2,3);(5,0);(1,0)];[(4,0);(1,0);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(4,0);(1,0);(2,3)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(4,0);(1,0);(2,3)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(4,0);(1,0);(2,3)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(2,3)];[(4,0);(1,0)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(2,3)];[(4,0);(1,0)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(4,0);(1,0);(2,3)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(2,3)];[(4,0);(1,0)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,3);(2,1);(2,3)];[(5,0);(1,0);(4,3)];[(2,3);(2,3);(5,0);(1,0)];[(4,0);(1,0);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(4,0);(1,0);(2,3)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(2,3)];[(4,0);(1,0)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(4,0);(1,0);(2,3)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(2,3)];[(4,0);(1,0)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(2,3)];[(4,0);(1,0)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(4,0);(1,0);(2,3)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(2,3)];[(4,0);(1,0)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(2,3)];[(4,0);(1,0)];[(5,1);(2,3);(2,3)];[(2,1);(2,3);(4,0);(1,0)];[(4,0);(1,1);(2,3);(2,1);(2,3)];[(2,3);(4,0);(1,1);(2,3)];[(2,3)];[]] 1131 = true.
Proof. vm_compute. reflexivity. Qed.

Fixpoint encode (ws:list Piece) : list bool :=
 match ws with [] => [] | w::ws => word w ++ encode ws end.
Fixpoint total (ws:list Piece) : nat :=
 match ws with [] => 0 | w::ws => cost w + total ws end.
Fixpoint ends (a:Piece) (ws:list Piece) : Piece :=
 match ws with [] => a | w::ws => ends w ws end.

Lemma suffix_rule ws a :
 ends a ws = Z ->
 Batch tm299 (history a) (encode ws ++ last_word ++ [false;false])
        (pad2 a ++ encode ws ++ last_word) (total ws + adjust a + 1131).
Proof.
 revert a. induction ws as [|w ws IH]; intros a E.
 - cbn [ends] in E. subst a. pose proof (strip_ok _ _ _ _ _ _ initial_rule [] [] 0 (no_calls tm299 [])) as B.
   rewrite !app_nil_r in B. exact B.
 - cbn [ends] in E. specialize (IH w E).
   pose proof (strip_ok _ _ _ _ _ _ (local_rule a w) _ _ _ IH) as B.
   cbn [total encode]. rewrite <- !app_assoc in B |- *.
   rewrite (split_piece w) at 2. rewrite <- !app_assoc.
   replace (cost w + adjust a - adjust w + (total ws + adjust w + 1131))
       with (cost w + total ws + adjust a + 1131) in B.
   + exact B.
   + destruct a,w; cbn [cost adjust]; lia.
Qed.

Theorem shifted_round ws :
 ends Z ws = Z ->
 Walk tm299 [] 2 (encode ws ++ last_word ++ [false;false])
   3 ([true;false] ++ encode ws ++ last_word) (total ws + 1131).
Proof.
 intro H. pose proof (suffix_rule ws Z H) as B.
 cbn [history pad2 adjust] in B. rewrite Nat.add_0_r in B.
 inversion B as [| ? ? ? us a ? ? x D E]; subst.
 inversion E; subst. rewrite Nat.add_0_r. now apply call_walk.
Qed.
Print Assumptions shifted_round.
