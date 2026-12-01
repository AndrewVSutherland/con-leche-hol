Theory CL3_Model_Inductives_TargetNodeCover_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CheckerBase CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote_Lemmas
  CLT_Verify_Shift CLT3_Kernel_Env CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Inductives_BlockShape
  CLT_Model_Env_EnvModel CLT_SetTheory_Core CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Denote_Inst_1 CL_Verify_Shift_1 CLT_Verify_Denote CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Verify_Inductives_NestNfScope_1 CL3_Verify_Inductives_NestNfScope_2
  CL3_Verify_Inductives_NestNfScope_3 CL3_Verify_Inductives_NestNfScope_4 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Verify_Inductives_PosNodes_1
  CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_BlockInstall_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_ContSem_1 CL3_Model_Inductives_ContSem_2
  CL3_Model_Inductives_ContSem_3 CL3_Model_Inductives_ContSem_4 CL3_Model_Inductives_ContSem_5
  CL3_Model_Inductives_DeclBlock_1 CL3_Model_Inductives_DeclBlock_2 CL3_Model_Inductives_DeclBlock_3
  CL3_Model_Inductives_DeclBlock_4 CL3_Model_Inductives_DeclBlock_5 CL3_Model_Inductives_TargetNodeList_1
  CL3_Model_Inductives_TargetNodeList_2 CL3_Model_Inductives_TargetNodeList_3
  CL3_Model_Inductives_TargetNodeList_4 CL3_Model_Inductives_TargetNodeList_5
  CL3_Model_Inductives_TargetNodeList_6 CL3_Model_Inductives_TargetNodeList_8
  CL3_Model_Inductives_TargetNodeList_9 CL3_Model_Inductives_TargetNodeTie_1
  CL3_Model_Inductives_TargetNodeTie_2 CL3_Model_Inductives_TargetNodeCover_1
  CL3_Model_Inductives_TargetNodeCover_2 CL3_Model_Inductives_TargetNodeCover_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem target_cover_scB_mono[local]:
  !d d' e. d <= d' ==> CL_ScB d e ==> CL_ScB d' e
Proof
  simp [CL_ScB_def] >> metis_tac [CL_Expr_WScoped_mono]
QED

(* Lean: ConLeche.Model.progScB_append  Model_Inductives_TargetNodeCover.lean:175 *)
Theorem CL_Model_progScB_append:
  !(ctx:CL_NestCtx) (A:CL_NestHole list).
    CL_ProgScB ctx A ==>
    (!(G:CL_NestHole list).
       (!(h:CL_NestHole).
          MEM h G ==> (!(x:CL_Expr). MEM x h.key.ds ==> CL_ScB (CL_NestCtx_hiAt ctx (LENGTH A)) x)) ==>
       CL_ProgScB ctx (G ++ A))
Proof
  rpt gen_tac >> disch_tac >> Induct_on `G` >>
  simp [CL_ProgScB_def] >> rpt strip_tac
  >- (irule target_cover_scB_mono >> qexists_tac `CL_NestCtx_hiAt ctx (LENGTH A)` >>
      conj_tac
      >- (simp [CL_NestCtx_hiAt_def] >> numLib.ARITH_TAC)
      >> metis_tac [])
  >> metis_tac []
QED

(* Lean: ConLeche.Model.denoteSpine_lower  Model_Inductives_TargetNodeCover.lean:186 *)
Theorem CL_Model_denoteSpine_lower:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num).
    (!(n:CL_Name) (psi:CL_Name -> num) (k:num). CL_Term_Term_liftN 1 (acval n psi) k = acval n psi) ==>
    (!(D:num) (p:num) (ass:CL_Expr list) (vs:CL_Term_Term list).
       CL_Verify_DenoteSpine acval env phi D ass vs ==>
       (!(x:CL_Expr). MEM x ass ==> CL_Expr_WScoped p x) ==>
       p <= D ==>
       (?(ws:CL_Term_Term list). CL_Verify_DenoteSpine acval env phi p ass ws))
Proof
  rpt gen_tac >> disch_tac >> qx_genl_tac [`D`, `p`] >>
  Induct_on `ass`
  >- (rpt strip_tac >> qexists_tac `[]` >> simp [CL_Verify_DenoteSpine_nil])
  >> rpt gen_tac >> simp [Once CL_Verify_DenoteSpine_cases] >>
  rpt strip_tac >> rename1 `CL_Verify_denote acval env phi D a = SOME v` >>
  `?ws. CL_Verify_DenoteSpine acval env phi p ass ws` by metis_tac [] >>
  `CL_Verify_denote acval env phi D a =
     OPTION_MAP (\x. CL_Term_Term_liftN (D - p) x 0)
       (CL_Verify_denote acval env phi p a)` by (irule CL_Verify_denote_lift >> simp []) >>
  Cases_on `CL_Verify_denote acval env phi p a` >> gvs [] >>
  rename1 `CL_Verify_denote acval env phi p a = SOME w` >>
  qexists_tac `w :: ws` >> irule CL_Verify_DenoteSpine_cons >> simp []
QED
