Theory CL3_Verify_Cached_SimC_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_StateC CLT3_Kernel_Core CLT3_Kernel_Env
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Kernel_Level_1
  CL3_Kernel_TypeChecker_1 CL3_Verify_Cached_SimC_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: Hashable (a x b) of Lean core, hash (a, b) = mixHash (hash a) (hash b); ha / hb stand for the Hashable instances *)
Definition CL_Cached_hashProd_def:
  CL_Cached_hashProd (ha:'a -> word64) (hb:'b -> word64) (p:'a # 'b) : word64 =
    CL_mixHash (ha (FST p)) (hb (SND p))
End

(* Lean: ConLeche.Cached.prod_hash  Verify_Cached_SimC.lean:60 *)
(* Encoding: ha / hb stand for the Hashable instances of alpha, beta. *)
Theorem CL_Cached_prod_hash:
  !(ha:'a -> word64) (hb:'b -> word64) (a:'a) (b:'b).
    CL_Cached_hashProd ha hb (a, b) = CL_mixHash (ha a) (hb b)
Proof
  simp [CL_Cached_hashProd_def]
QED

(* Lean: ConLeche.Cached.instEquivBEqProd_conLeche  Verify_Cached_SimC.lean:63 *)
(* Encoding: as CL_Expr_instEquivBEqProd: eqa / eqb stand for the BEq instances of alpha, beta;
   BEq (alpha x beta) is fun p q => p.1 == q.1 && p.2 == q.2. *)
Theorem CL_Cached_instEquivBEqProd_conLeche:
  !(eqa:'a -> 'a -> bool) (eqb:'b -> 'b -> bool).
    ((!(a:'a). eqa a a) /\ (!(a:'a) (b:'a). eqa a b ==> eqa b a) /\
     (!(a:'a) (b:'a) (c:'a). eqa a b /\ eqa b c ==> eqa a c)) ==>
    ((!(a:'b). eqb a a) /\ (!(a:'b) (b:'b). eqb a b ==> eqb b a) /\
     (!(a:'b) (b:'b) (c:'b). eqb a b /\ eqb b c ==> eqb a c)) ==>
    (!(p:'a # 'b). eqa (FST p) (FST p) /\ eqb (SND p) (SND p)) /\
    (!(p:'a # 'b) (q:'a # 'b).
       (eqa (FST p) (FST q) /\ eqb (SND p) (SND q)) ==> (eqa (FST q) (FST p) /\ eqb (SND q) (SND p))) /\
    (!(p:'a # 'b) (q:'a # 'b) (t:'a # 'b).
       (eqa (FST p) (FST q) /\ eqb (SND p) (SND q)) /\ (eqa (FST q) (FST t) /\ eqb (SND q) (SND t)) ==>
       (eqa (FST p) (FST t) /\ eqb (SND p) (SND t)))
Proof
  metis_tac []
QED

(* Lean: ConLeche.Cached.instLawfulHashableProd_conLeche  Verify_Cached_SimC.lean:86 *)
(* Encoding: eqa / eqb / ha / hb stand for the BEq and Hashable instances of alpha, beta. *)
Theorem CL_Cached_instLawfulHashableProd_conLeche:
  !(eqa:'a -> 'a -> bool) (ha:'a -> word64) (eqb:'b -> 'b -> bool) (hb:'b -> word64).
    (!(x:'a) (y:'a). eqa x y ==> ha x = ha y) ==>
    (!(x:'b) (y:'b). eqb x y ==> hb x = hb y) ==>
    (!(p:'a # 'b) (q:'a # 'b).
       (eqa (FST p) (FST q) /\ eqb (SND p) (SND q)) ==>
       CL_Cached_hashProd ha hb p = CL_Cached_hashProd ha hb q)
Proof
  simp [CL_Cached_hashProd_def] >> metis_tac []
QED
