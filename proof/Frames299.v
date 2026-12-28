(* The exact stream machine. The two hidden continuations are always arbitrary.
   No hash, machine integer operation, or native evaluator occurs in this proof. *)
From Coq Require Import Bool Arith Lia List NArith FunInd Wf_nat.
Require Import Code Stream299 Reach299.
Import ListNotations.
Open Scope list_scope.

Module StreamFrame.
Definition digit (x:bool) := if x then V else U.
Definition group (d:Side) := map digit d ++ [Z].
Definition Cache := list Side.
Fixpoint pieces (w:Cache) :=
 match w with [] => [] | d::w => group d ++ pieces w end.
Definition cells (d:Side) := encode (group d).
Lemma encode_app u v : encode (u++v) = encode u ++ encode v.
Proof. induction u;cbn;[reflexivity|]. now rewrite IHu,app_assoc. Qed.
Lemma ends_app a u v : ends a (u++v)=ends (ends a u) v.
Proof. induction u in a|-*; cbn;auto. Qed.
Lemma pieces_app u v : pieces (u++v) = pieces u ++ pieces v.
Proof. induction u;cbn;[reflexivity|]. now rewrite IHu,app_assoc. Qed.
Lemma good w : ends Z (pieces w) = Z.
Proof.
 induction w as [|d w IH]; [reflexivity|].
 cbn [pieces]. unfold group. rewrite !ends_app. exact IH.
Qed.
Definition far (w:Cache) := stream (pieces w).
Lemma far_cons d w : far (d::w)=putall (cells d) (far w).
Proof. unfold far,cells,stream. cbn [pieces]. rewrite encode_app,<- app_assoc,put_app. reflexivity. Qed.
Definition orient d := match d with L=>atL | R=>atR end.
Definition shown d q (l r:Side) (w:Cache) (a:Side) (b:Cache) :=
 orient d q (putall l a) (putall r (far (w++b))).
Record Frame := F { west:Side; east:Cache }.
Definition covers f c := exists a b, c = shown R 2 (west f) [] (east f) a b.
Definition weaken f := F (firstn (Nat.pow 2 13) (west f)) (firstn 256 (east f)).
Lemma weaker f c : covers f c -> covers (weaken f) c.
Proof.
 intros (a&b&->). exists (putall (skipn (Nat.pow 2 13) (west f)) a), (skipn 256 (east f)++b).
 unfold shown. cbn [weaken west east]. now rewrite <- put_app,app_assoc,!firstn_skipn.
Qed.
Definition enters (bits:Side) f := bits_eq (firstn (length bits) (west f)) bits.
Lemma cover_start bits f c : enters bits f=true -> covers f c -> covers (F bits []) c.
Proof.
 intros B (a&b&->). exists (putall (skipn (length bits) (west f)) a),(east f++b).
 unfold shown. cbn [west east app]. unfold enters in B. apply bits_eq_sound in B.
 rewrite <- put_app. rewrite <- B at 1. rewrite firstn_skipn. reflexivity.
Qed.

(* Fold groups from the far end of an explicit interval. A group is
   zero or more 1011x words followed by 101110. *)
Fixpoint gather (xs:Side) (w:Cache) : Side * Cache :=
 match xs with
 | false::true::true::true::false::true::t => gather t ([]::w)
 | a::true::true::false::true::t =>
   match w with [] => (xs,w) | d::s => gather t ((a::d)::s) end
 | _ => (xs,w)
 end.
Functional Scheme gather_ind := Induction for gather Sort Prop.
Lemma gather_ok xs w ys v :
 gather xs w = (ys,v) ->
 forall b, putall (rev xs) (far (w++b)) = putall (rev ys) (far (v++b)).
Proof.
 functional induction (gather xs w);intros E b;try (inversion E;reflexivity).
 all: rewrite <- (IHp E b);cbn [app]; rewrite !far_cons.
 all: cbn [rev]; rewrite <- !app_assoc; rewrite !put_app;reflexivity.
Qed.
End StreamFrame.
