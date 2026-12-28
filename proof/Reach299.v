(* A blank-tape bridge for the exact compressed stream used by the search.
   This checks how a visit is executed and where the first compressed
   visit begins. It makes no claim that the trajectory has to recur. *)
From Coq Require Import Strings.String List Bool Arith NArith Lia.
Require Import Code Stream299.
Import ListNotations.
Open Scope list_scope.

Definition stream (ws:list Piece) := putall (encode ws ++ last_word) [].
Theorem visit299 (l:Side) ws :
 ends Z ws = Z ->
 run tm299 (total ws + 1131) (atR 2 l (stream ws)) =
 Some (atL 3 l (putall [true;false] (stream ws))).
Proof.
 intro H. pose proof (shifted_round ws H) as W.
 pose proof (enterR (split_walk W) l []) as R.
 rewrite !put_app in R. cbn [putall fold_right put] in R.
 unfold stream. rewrite !put_app. exact R.
Qed.

(* Table lookup specialized for evaluation. *)
Definition tab : Table := fun q b =>
 match q with
 | 0 => if b then Some (3,true,L) else Some (1,true,R)
 | 1 => Some (2,negb b,R)
 | 2 => if b then Some (4,false,R) else Some (3,true,L)
 | 3 => if b then Some (0,false,L) else Some (1,false,L)
 | 4 => if b then Some (0,true,L) else Some (5,false,R)
 | 5 => if b then Some (2,true,R) else None
 | _ => None end.

Lemma past_string (s:string) n :
 String.length s <= n -> String.get n s = None.
Proof.
 revert n. induction s as [|c s ih]; intros [|n] H; cbn in *;
 try reflexivity; try lia. apply ih. lia.
Qed.

Lemma tab_ok q b : tab q b = tm299 q b.
Proof.
 destruct q as [|[|[|[|[|[|q]]]]]]; try (destruct b; reflexivity).
 unfold tm299,parse. rewrite past_string; [reflexivity|].
 change (41 <= 7*S(S(S(S(S(S q))))) + (if b then 3 else 0)). lia.
Qed.
Lemma table_run n c : run tab n c = run tm299 n c.
Proof.
 induction n in c |- *;[reflexivity|].
 cbn [run]. unfold move. rewrite tab_ok. destruct (tm299 _ _) as [[[u v] []]|]; auto.
Qed.

Definition pack (s:option Config) :=
 match s with Some c => run tab 1000 c | None => None end.
Definition at_chunk (k:N) := N.iter k pack (run tab 816 blank).
Lemma chunk_ok k :
 at_chunk k = run tab (816 + N.to_nat k * 1000) blank.
Proof.
 induction k using N.peano_ind;[reflexivity|].
 unfold at_chunk in *. rewrite N.iter_succ, IHk, N2Nat.inj_succ.
 rewrite Nat.mul_succ_l, Nat.add_assoc, (run_add tab (816 + N.to_nat k * 1000) 1000 blank). reflexivity.
Qed.

Definition reached (c:option Config) : bool :=
 match c with
 | Some s => Nat.eqb (control s) 2 && bits_eq (rhs s) (stream [])
 | _ => false end.
Lemma reached_ok c :
 reached c = true -> exists l, c = Some (atR 2 l (stream [])).
Proof.
 destruct c as [[q l r]|];cbn [reached control rhs];try discriminate.
 rewrite andb_true_iff,Nat.eqb_eq. intros [-> R]. rewrite (bits_eq_sound _ _ R).
 now exists l.
Qed.
Lemma boot_check : reached (at_chunk 10006%N) = true.
Proof. vm_compute. reflexivity. Time Qed.

Theorem boot299 :
 exists l, run tm299 (816 + N.to_nat 10006%N * 1000) blank =
           Some (atR 2 l (stream [])).
Proof.
 apply reached_ok. rewrite <- table_run, <- chunk_ok. exact boot_check.
Qed.
Theorem first_visit299 :
 exists l, reach tm299 blank (atR 2 l (stream [])) /\
           progress tm299 (atR 2 l (stream []))
             (atL 3 l (putall [true;false] (stream []))).
Proof.
 destruct boot299 as [l H]. exists l. split.
 - eexists; exact H.
 - exists 1130. exact (visit299 l [] eq_refl).
Qed.
Print Assumptions visit299.
Print Assumptions boot299.
Print Assumptions first_visit299.
