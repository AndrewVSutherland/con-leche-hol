Theory CL3_Verify_Cached_OpsC_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Verify_Cached_Erase_1
  CL3_Verify_Cached_Erase_2 CL3_Verify_Cached_Erase_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.instEquivBEqProd  Verify_Cached_OpsC.lean:41 *)
(* Encoding: Std's BEq-class hypotheses on a hash-key type have no HOL counterpart (hash containers are finite
   maps); the instance is stated for an arbitrary boolean relation eqb standing for the BEq of beta.
   BEq (Expr x beta) is fun a b => a.1 == b.1 && a.2 == b.2, with == on Expr being =. *)
Theorem CL_Expr_instEquivBEqProd:
  !(eqb:'b -> 'b -> bool).
    (!(a:'b). eqb a a) /\ (!(a:'b) (b:'b). eqb a b ==> eqb b a) /\
    (!(a:'b) (b:'b) (c:'b). eqb a b /\ eqb b c ==> eqb a c) ==>
    (!(a:CL_Expr # 'b). FST a = FST a /\ eqb (SND a) (SND a)) /\
    (!(a:CL_Expr # 'b) (b:CL_Expr # 'b).
       (FST a = FST b /\ eqb (SND a) (SND b)) ==> (FST b = FST a /\ eqb (SND b) (SND a))) /\
    (!(a:CL_Expr # 'b) (b:CL_Expr # 'b) (c:CL_Expr # 'b).
       (FST a = FST b /\ eqb (SND a) (SND b)) /\ (FST b = FST c /\ eqb (SND b) (SND c)) ==>
       (FST a = FST c /\ eqb (SND a) (SND c)))
Proof
  metis_tac []
QED

(* Lean: ConLeche.Expr.instLawfulHashableProd  Verify_Cached_OpsC.lean:55 *)
(* Encoding: eqb / hashb stand for the BEq and Hashable instances of beta;
   hash (a, b) = mixHash (hash a) (hash b) (Lean core's Hashable (a x b)). *)
Theorem CL_Expr_instLawfulHashableProd:
  !(eqb:'b -> 'b -> bool) (hashb:'b -> word64).
    (!(a:'b) (b:'b). eqb a b ==> hashb a = hashb b) ==>
    (!(a:CL_Expr # 'b) (b:CL_Expr # 'b).
       (FST a = FST b /\ eqb (SND a) (SND b)) ==>
       CL_mixHash (CL_Expr_hash (FST a)) (hashb (SND a)) = CL_mixHash (CL_Expr_hash (FST b)) (hashb (SND b)))
Proof
  metis_tac []
QED
