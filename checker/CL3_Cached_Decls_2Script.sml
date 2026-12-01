Theory CL3_Cached_Decls_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_Decls CLT3_Cached_Justify CLT3_Cached_StateC
  CLT3_Kernel_Env CLT3_Kernel_FEnv CLT3_Kernel_NatOpPinSet CLT_Kernel_Env CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Error CL3_Cached_Decls_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.DeclsRun.of_foldlM  Cached_Decls.lean:130 *)
Theorem CL_Cached_DeclsRun_of_foldlM:
  !(mode:CL_CheckMode) (pins:CL_NatOpPinSet list) (maxNatSize:num) (J:CL_Cached_Solution option) (ds:CL_Declaration list) (p:num # CL_FEnv) (p':num # CL_FEnv).
    CL_List_foldlM_exc (CL_Cached_declStep mode pins maxNatSize J) p ds = CL_Except_ok p' ==>
    CL_Cached_DeclsRun mode pins maxNatSize J ds p p'
Proof
  ntac 4 gen_tac >> Induct_on ‘ds’
  >- simp [CL_List_foldlM_exc_def, CL_Cached_DeclsRun_nil]
  >> simp [CL_List_foldlM_exc_def, CL_Except_bind_ok]
  >> metis_tac [CL_Cached_DeclsRun_cons]
QED
