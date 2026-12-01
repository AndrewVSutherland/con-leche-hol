Theory CL3_Verify_EnvExt_Reads_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_PropRead CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Kernel_PropRead CLT_Verify_EnvPreds CLT_Verify_EnvWF CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3Triple CLT_Kernel_PropWhen CL3_Kernel_CoreDefs_1 CL3_Verify_EnvExt_Reads_1
  CL3_Verify_EnvExt_Reads_2 CL3_Verify_EnvExt_Reads_3 CL3_Verify_EnvExt_Reads_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.typeSortPW_ext  Verify_EnvExt_Reads.lean:561 *)
Theorem CL_Verify_typeSortPW_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(TT:CL_Expr).
       CL_Verify_Res env1 TT ==> CL_typeSortPW (CL_Env_findQ env2) TT = CL_typeSortPW (CL_Env_findQ env1) TT)
Proof
  rw [CL_typeSortPW_def] >> irule CL_Verify_typeSortPWGo_ext >> simp []
QED
(* Lean: ConLeche.Verify.headProofPW_ext  Verify_EnvExt_Reads.lean:565 *)
Theorem CL_Verify_headProofPW_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(h:CL_Expr).
       CL_Verify_Res env1 h ==>
       CL_headProofPW (CL_Env_findQ env2) (CL_Env_findTableQ env2) h =
         CL_headProofPW (CL_Env_findQ env1) (CL_Env_findTableQ env1) h)
Proof
  rpt gen_tac >>
  disch_then (fn ext => assume_tac ext >>
                         assume_tac (MATCH_MP CL_Verify_typeSortPW_ext ext)) >>
  gen_tac >> Cases_on `h` >>
  simp [CL_headProofPW_def, CL_Verify_res_fvar, CL_Verify_res_const,
        CL_Verify_res_proj] >>
  rpt strip_tac
  >- (rename1 `CL_Env_findQ env2 c` >>
      `CL_Env_findQ env2 c = CL_Env_findQ env1 c` by
        metis_tac [CL_Verify_EnvExt_find_of_isSome] >>
      asm_rewrite_tac [] >>
      Cases_on `CL_Env_findQ env1 c` >> simp [] >>
      rename1 `(CL_ConstantInfo_toConstantVal ci).type` >>
      `CL_Verify_Res env1 (CL_ConstantInfo_toConstantVal ci).type` by
        metis_tac [CL_Verify_StoredFacts_type, CL_Verify_EnvExt_def] >>
      simp [])
  >- (rename1 `CL_Env_findTableQ env2 s` >>
      `CL_Env_findTableQ env2 s = CL_Env_findTableQ env1 s` by
        metis_tac [CL_Verify_EnvExt_def] >>
      asm_rewrite_tac [] >>
      Cases_on `CL_Env_findTableQ env1 s` >> simp [] >>
      rename1 `(CL_ProjTable_entry tbl i).body` >>
      IF_CASES_TAC >> simp [] >>
      `CL_Env_findProjQ env1 s i = SOME (CL_ProjTable_entry tbl i)` by
        simp [CL_Env_findProjQ_def] >>
      `CL_Verify_Res env1 (CL_ProjTable_entry tbl i).body` by
        metis_tac [CL_Verify_EnvExt_def, CL_Verify_StoredFacts_entryBody] >>
      simp [])
QED
(* Lean: ConLeche.Verify.proofPW_ext  Verify_EnvExt_Reads.lean:599 *)
Theorem CL_Verify_proofPW_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(a:CL_Expr).
       CL_Verify_Res env1 a ==>
       CL_proofPW (CL_Env_findQ env2) (CL_Env_findTableQ env2) a =
         CL_proofPW (CL_Env_findQ env1) (CL_Env_findTableQ env1) a)
Proof
  rpt gen_tac >>
  disch_then (assume_tac o MATCH_MP CL_Verify_headProofPW_ext) >>
  Induct >> rw [CL_proofPW_def, CL_Verify_res_lam, CL_Verify_res_let, CL_Verify_res_app] >> simp []
QED
(* Lean: ConLeche.Verify.notProofFast_ext  Verify_EnvExt_Reads.lean:615 *)
Theorem CL_Verify_notProofFast_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(a:CL_Expr).
       CL_Verify_Res env1 a ==>
       (CL_notProofFast (CL_Env_findQ env2) (CL_Env_findTableQ env2) a <=>
          CL_notProofFast (CL_Env_findQ env1) (CL_Env_findTableQ env1) a))
Proof
  rpt gen_tac >>
  disch_then (assume_tac o MATCH_MP CL_Verify_proofPW_ext) >>
  rw [CL_notProofFast_def] >> simp []
QED
(* Lean: ConLeche.Verify.isProofFast_ext  Verify_EnvExt_Reads.lean:620 *)
Theorem CL_Verify_isProofFast_ext:
  !(env1:CL_Env) (env2:CL_Env).
    CL_Verify_EnvExt env1 env2 ==>
    (!(a:CL_Expr).
       CL_Verify_Res env1 a ==>
       (CL_isProofFast (CL_Env_findQ env2) (CL_Env_findTableQ env2) a <=>
          CL_isProofFast (CL_Env_findQ env1) (CL_Env_findTableQ env1) a))
Proof
  rpt gen_tac >>
  disch_then (assume_tac o MATCH_MP CL_Verify_proofPW_ext) >>
  rw [CL_isProofFast_def] >> simp []
QED
