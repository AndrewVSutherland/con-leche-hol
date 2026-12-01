Theory CL3_Model_Reading_Levels_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Level
  CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_CoreDefs CLT_Kernel_Basis_Names
  CL_Verify_Level_2 CL_Model_Reading_Levels_1 CL_Model_Reading_Levels_2 CLT_Kernel_ExprOps CLT_Verify_Level
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem reading_levels_instantiate1_params:
  !e ps v k.
    CL_Expr_allLevelParamsDefined ps v /\ CL_Expr_allLevelParamsDefined ps e ==>
    CL_Expr_allLevelParamsDefined ps (CL_Expr_instantiate1 e v k)
Proof
  Induct >> simp [CL_Expr_instantiate1_def, CL_Expr_allLevelParamsDefined_def] >>
  rpt strip_tac >> rpt (IF_CASES_TAC >> simp [CL_Expr_allLevelParamsDefined_def]) >>
  metis_tac []
QED

(* Lean: ConLeche.Model.denote_params_ext  Model_Reading_Levels.lean:238 *)
Theorem CL_Model_denote_params_ext:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(ps:CL_Name list) (phi1:CL_Name -> num) (phi2:CL_Name -> num).
          (!(p:CL_Name). MEM p ps ==> phi1 p = phi2 p) ==>
          (!(d:num) (e:CL_Expr).
             CL_Expr_allLevelParamsDefined ps e ==>
             CL_Verify_denote m env phi1 d e = CL_Verify_denote m env phi2 d e)))
Proof
  rpt gen_tac >> strip_tac >>
  qsuff_tac `!m env phi1 d e. CL_Model_EnvModel L env m ==>
    !ps phi2. (!p. MEM p ps ==> phi1 p = phi2 p) ==>
    CL_Expr_allLevelParamsDefined ps e ==>
    CL_Verify_denote m env phi1 d e = CL_Verify_denote m env phi2 d e`
  >- metis_tac [] >>
  ho_match_mp_tac CL_Verify_denote_ind >> rpt conj_tac >> rpt strip_tac >>
  fs [CL_Expr_allLevelParamsDefined_def] >>
  ONCE_REWRITE_TAC [CL_Verify_denote_def] >> simp []
  >~ [`CL_Level_eval _ _`] >-
    (qspecl_then [`ps`, `u`] mp_tac CL_Level_eval_ext >> simp [])
  >~ [`CL_Env_findQ env n`] >-
    (Cases_on `CL_Env_findQ env n` >> simp [] >> IF_CASES_TAC >> simp [] >>
     `!p. MEM p (CL_ConstantInfo_toConstantVal x).levelParams ==>
          CL_Level_substFn phi1 (CL_ConstantInfo_toConstantVal x).levelParams us p =
          CL_Level_substFn phi2 (CL_ConstantInfo_toConstantVal x).levelParams us p` by
       (qspecl_then [`phi1`, `phi2`, `ps`] mp_tac CL_Level_substFn_ext >>
        simp [] >> disch_then (qspecl_then [`(CL_ConstantInfo_toConstantVal x).levelParams`, `us`] mp_tac) >>
        fs [EVERY_MEM]) >>
     metis_tac [level_acval_congr])
  >~ [`CL_Verify_natLitT _ _ _`] >-
    (IF_CASES_TAC >> simp [] >>
     qspecl_then [`L`, `env`, `m`] mp_tac CL_Model_acval_natPair >> simp [] >>
     disch_then (qspecl_then [`CL_Level_substFn phi1 [] []`,
                             `CL_Level_substFn phi2 [] []`] strip_assume_tac) >> simp [])
  >~ [`CL_Verify_charListT _ _ _ _ _ _`] >-
    (IF_CASES_TAC >> simp [] >>
     qspecl_then [`L`, `env`, `m`] mp_tac level_acval_str >> simp [] >>
     disch_then (qspecl_then [`phi1`, `phi2`] strip_assume_tac) >> simp [])
  >> TRY
       (qmatch_goalsub_rename_tac `CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0` >>
        `CL_Expr_allLevelParamsDefined ps (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)` by
          (irule reading_levels_instantiate1_params >> simp [CL_Expr_allLevelParamsDefined_def]))
  >> BasicProvers.EVERY_CASE_TAC >> gvs [] >>
  rpt (qpat_x_assum `!ps phi. (!p. MEM p ps ==> _) ==> _`
         (mp_tac o Q.SPECL [`ps`, `phi2`]) >> simp [] >> strip_tac >> gvs [])
QED
