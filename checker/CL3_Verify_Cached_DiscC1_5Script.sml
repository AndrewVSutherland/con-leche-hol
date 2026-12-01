Theory CL3_Verify_Cached_DiscC1_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Kernel_ExprOps_1 CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Env CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Verify_Cached_DiscC1_1 CL3_Verify_Cached_DiscC1_2 CL3_Verify_Cached_DiscC1_3
  CL3_Verify_Cached_DiscC1_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.iotaCertsFull_instList_cons  Verify_Cached_DiscC1.lean:245 *)
Theorem CL_Cached_iotaCertsFull_instList_cons_CheckM:
  !(r:CL_CoreFns_CheckM) (env:CL_Env) (d:num) (ty:CL_Expr) (acc:CL_Expr list) (a:CL_Expr) (rest:CL_Expr list).
    CL_iotaCertsFull_CheckM r env d (CL_Expr_instantiateList ty acc 0) (a :: rest) =
      (case (ty, acc) of
         (CL_Expr_forallE dom body, (acc1:CL_Expr list)) =>
             CL_Except_bind (r.infer d a) (\(ta:CL_Expr).
             CL_Except_bind (r.defeq d ta (CL_Expr_instantiateList dom acc1 0)) (\(c:bool).
             if c then
               CL_iotaCertsFull_CheckM r env d (CL_Expr_instantiateList body (a :: acc1) 0) rest
             else
               CL_Except_ok F))
       | (CL_Expr_bvar _, []) => CL_Except_ok F
       | (CL_Expr_bvar k, (head:CL_Expr) :: (tail:CL_Expr list)) =>
             CL_iotaCertsFull_CheckM r env d (CL_Expr_instantiateList (CL_Expr_bvar k) (head :: tail) 0)
               (a :: rest)
       | (_, _) => CL_Except_ok F)
Proof
  rpt gen_tac >> Cases_on ‘ty’ >> Cases_on ‘acc’ >>
  simp (CL_Expr_instantiateList_nil :: CL_iotaCertsFull_CheckM_def ::
        CL_Expr_instantiateList_cons ::
        List.tl (CONJUNCTS CL_Expr_instantiateList_def))
QED
