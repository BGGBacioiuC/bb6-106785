(* One round from the C boundary, including the trip back into the irregular region. *)
From Coq Require Import Bool Arith List NArith Lia.
Require Import Code Stream299 Reach299 Frames299 Cut299.
Import ListNotations StreamFrame Crossing.
Open Scope list_scope.

Definition limit := Nat.pow 2 22.
Definition Free (f:Frame) a b := shown R 2 (west f) [] (east f) a b.
Fixpoint unpack299 fuel clock q l (w:Cache) : option (Frame * nat) :=
 match fuel with O=>None | S f =>
  if Nat.eqb q 2 then Some (F l w,clock)
  else match w with
  | [] => None
  | d::ds =>
    match cross limit clock R q l (cells d) with
    | Some (Out R p y clock1) => unpack299 f clock1 p y ds
    | _ => None end end end.
Lemma unpack_ok fuel q l w g a b clock last :
 unpack299 fuel clock q l w = Some (g,last) ->
 reach tm299 (shown R q l [] w a b) (Free g a b).
Proof.
 induction fuel as [|f IH] in clock,q,l,w|-*;[discriminate|].
 cbn [unpack299]. destruct (Nat.eqb q 2) eqn:Q.
 - intro H. inversion H;subst. apply Nat.eqb_eq in Q;subst. now exists 0.
 - destruct w as [|d ds];[discriminate|].
   destruct (cross limit clock R q l (cells d)) as [[[] p y clock1]|] eqn:C;try discriminate.
   intro E. unfold shown at 1. cbn [app]. rewrite far_cons.
   eapply combine; [exact (cross_ok _ _ _ _ _ _ _ _ _ _ a (far (ds++b)) C)|].
   exact (IH _ _ _ _ E).
Qed.
Definition finish299 clock q l r w :=
 match cross limit clock L q l r with
 | Some (Out R p y clock1) => unpack299 (Nat.pow 2 13) clock1 p y w
 | _ => None end.
Lemma finish_ok q l r w g a b clock last :
 finish299 clock q l r w = Some (g,last) ->
 reach tm299 (shown L q l r w a b) (Free g a b).
Proof.
 unfold finish299. destruct (cross limit clock L q l r) as [[[] p y clock1]|] eqn:C;try discriminate.
 intro E. eapply combine; [exact (cross_ok _ _ _ _ _ _ _ _ _ _ a (far (w++b)) C)|].
 exact (unpack_ok _ _ _ _ _ a b _ _ E).
Qed.
Definition fold299 (r:Side) w :=
 let '(t,z):=gather (rev r) w in (rev t,z).
Lemma fold_ok r w r' w' b :
 fold299 r w = (r',w') ->
 putall r (far (w++b))=putall r' (far (w'++b)).
Proof.
 unfold fold299. destruct (gather (rev r) w) as [t z] eqn:A.
 intro E;inversion E;subst. pose proof (gather_ok _ _ _ _ A b) as B.
 now rewrite rev_involutive in B.
Qed.
Fixpoint descend fuel clock gap n q l r w : option (Frame * nat) :=
 match fuel with O=>None | S f =>
 match cross limit clock L q (firstn n l) r with
 | None => None
 | Some (Out R p y clock1) => unpack299 (Nat.pow 2 13) clock1 p (y++skipn n l) w
 | Some (Out L p y clock1) =>
   let '(t,z):=fold299 y w in
   if Nat.ltb (length t) 6 then descend f clock1 gap gap p (skipn n l) t z
   else finish299 clock1 p (skipn n l) t z
 end end.
Lemma descend_ok fuel gap n q l r w g a b clock last :
 descend fuel clock gap n q l r w = Some (g,last) ->
 reach tm299 (shown L q l r w a b) (Free g a b).
Proof.
 induction fuel as [|f IH] in clock,n,q,l,r,w|-*;[discriminate|].
 cbn [descend]. destruct (cross limit clock L q (firstn n l) r) as [[d p y clock1]|] eqn:C;try discriminate.
 pose proof (cross_ok _ _ _ _ _ _ _ _ _ _ (putall (skipn n l) a) (far (w++b)) C) as X.
 rewrite <- put_app,firstn_skipn in X.
 destruct d.
 - destruct (fold299 y w) as [t z] eqn:P.
   cbn [final] in X. rewrite (fold_ok _ _ _ _ b P) in X.
   destruct (length t <? 6) eqn:A; intro E; eapply combine;[exact X| |exact X|].
   + exact (IH _ _ _ _ _ _ E).
   + exact (finish_ok _ _ _ _ _ a b _ _ E).
 - cbn [final] in X. rewrite <- put_app in X.
   intro E. eapply combine; [exact X|exact (unpack_ok _ _ _ _ _ a b _ _ E)].
Qed.
Definition next299 gap f :=
 descend (Nat.pow 2 13) (2000*10+1) gap (gap-2) 3 (west f) [true;false] (east f).
Lemma next_ok gap f g a b last :
 next299 gap f = Some (g,last) ->
 progress tm299 (Free f a b) (Free g a b).
Proof.
 intro H. eapply join; [|exact (descend_ok _ _ _ _ _ _ _ _ a b _ _ H)].
 pose proof (visit299 (putall (west f) a) _ (good (east f++b))) as V.
 replace (total (pieces (east f++b))+1131) with (S (total (pieces (east f++b))+1130)) in V by lia.
 eexists; exact V.
Qed.
Print Assumptions next_ok.
