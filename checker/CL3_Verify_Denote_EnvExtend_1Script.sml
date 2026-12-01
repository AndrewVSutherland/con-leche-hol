Theory CL3_Verify_Denote_EnvExtend_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Term_Syntax CLT_Verify_Denote CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CL_Verify_EnvWF_1 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.DenotePEnvExtend  Verify_Denote_EnvExtend.lean:25 *)
Definition CL_Verify_DenotePEnvExtend_def:
  (CL_Verify_DenotePEnvExtend : CL_Env -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> bool)
    (env0:CL_Env)
    (env:CL_Env)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num) <=>
    !(d:num) (e:CL_Expr).
      CL_Verify_ConstsBound env0 e ==>
      CL_Verify_denote acval env0 phi d e = CL_Verify_denote acval env phi d e
End

(* Lean: ConLeche.Verify.findProj?_mono_of_tables  Verify_Denote_EnvExtend.lean:34 *)
Theorem CL_Verify_findProjQ_mono_of_tables:
  !(env0:CL_Env) (env:CL_Env).
    CL_Verify_FindPreserved env0 env ==>
    env.tables = env0.tables ==>
    (!(sn:CL_Name) (i:num) (entry:CL_ProjEntry).
       CL_Env_findProjQ env0 sn i = SOME entry ==> CL_Env_findProjQ env sn i = SOME entry)
Proof
  rw [CL_Verify_FindPreserved_def] >>
  Cases_on `CL_Env_findQ env0 sn` >>
  fs [CL_Env_findProjQ_def, CL_Env_findTableQ_def] >>
  `CL_Env_findQ env sn = SOME x` by metis_tac [] >>
  simp []
QED
