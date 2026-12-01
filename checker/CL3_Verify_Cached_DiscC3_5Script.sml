Theory CL3_Verify_Cached_DiscC3_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Verify_Inductives_NestedRead CLT_Kernel_ExprOps CLT_Kernel_CoreDefs
  CL_Verify_EnvWF_1 CLT_Verify_EnvWF CLT_Kernel_Level CL3_Verify_Cached_DiscC3_1 CL3_Verify_Cached_DiscC3_2
  CL3_Verify_Cached_DiscC3_3 CL3_Verify_Cached_DiscC3_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.EnvWF.indTy_closed  Verify_Cached_DiscC3.lean:634 *)
Theorem CL_Cached_EnvWF_indTy_closed:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(TT:CL_Name) (cvT:CL_ConstantVal) (caps:CL_IndCaps).
       CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT caps) ==> ~CL_Expr_hasFvar cvT.type)
Proof
  rw [CL_EnvWF_def] >> drule CL_Env_findQ_mem >> strip_tac >>
  `CL_ConstWF env (CL_ConstantInfo_indInfo cvT caps)` by metis_tac [] >>
  fs [CL_ConstWF_def, CL_ConstantInfo_toConstantVal_def]
QED
