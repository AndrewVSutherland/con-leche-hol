Theory CL3_Model_Reading_LpDefF_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Env_EnvModel CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote
  CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple CLT_Kernel_CoreDefs CLT_Kernel_Basis_Names
  CL_Verify_Level_2 CL_Model_Reading_Levels_1 CLT_Verify_Level CL3_Model_Reading_LpDefF_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.denote_params_extF  Model_Reading_LpDefF.lean:103 *)
Theorem CL_Model_denote_params_extF:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(ps:CL_Name list) (phi1:CL_Name -> num) (phi2:CL_Name -> num).
          (!(p:CL_Name). MEM p ps ==> phi1 p = phi2 p) ==>
          (!(d:num) (e:CL_Expr).
             CL_Model_lpDefF ps e ==> CL_Verify_denote m env phi1 d e = CL_Verify_denote m env phi2 d e)))
Proof
  gen_tac >> strip_tac >>
  sg `!m env phi1 d e. CL_Model_EnvModel L env m ==>
        !ps phi2. (!p. MEM p ps ==> phi1 p = phi2 p) ==>
        CL_Model_lpDefF ps e ==>
        CL_Verify_denote m env phi1 d e = CL_Verify_denote m env phi2 d e`
  >- (
    ho_match_mp_tac CL_Verify_denote_ind >> rpt conj_tac >> rpt strip_tac >>
    fs [CL_Model_lpDefF_def, CL_Verify_denote_def]
    >~ [`CL_Level_eval _ _`] >- metis_tac [CL_Level_eval_ext]
    >~ [`CL_Env_findQ _ _`] >-
      (Cases_on `CL_Env_findQ env n` >> simp [] >> IF_CASES_TAC >> simp [] >>
       qpat_x_assum `CL_Model_EnvModel L env m` (fn h =>
         assume_tac h >> match_mp_tac
           (PART_MATCH (hd o strip_conj o fst o dest_imp)
             (Q.INST [`ci` |-> `x`] CL_Model_Reading_Levels_2Theory.level_acval_congr) (concl h))) >>
       fs [EVERY_MEM] >>
       qspecl_then [`phi1`, `phi2`, `ps`] mp_tac CL_Level_substFn_ext >>
       simp [] >>
       disch_then (qspecl_then
         [`((CL_ConstantInfo_toConstantVal x):CL_ConstantVal).levelParams`, `us`] mp_tac) >>
       simp [])
    >~ [`CL_Verify_natLitT _ _ _`] >-
      (IF_CASES_TAC >> simp [] >>
       drule_all CL_Model_acval_natPair >>
       disch_then (qspecl_then [`CL_Level_substFn phi1 [] []`,
           `CL_Level_substFn phi2 [] []`] strip_assume_tac) >> simp [])
    >~ [`CL_Verify_charListT _ _ _ _ _ _`] >-
      (IF_CASES_TAC >> simp [] >>
       drule_all CL_Model_Reading_Levels_2Theory.level_acval_str >>
       disch_then (qspecl_then [`phi1`, `phi2`] strip_assume_tac) >> simp [])
    >> `!b ty d. CL_Model_lpDefF ps b ==>
          CL_Model_lpDefF ps (CL_Expr_instantiate1 b (CL_Expr_fvar d ty) 0)` by
      (rpt gen_tac >> strip_tac >> irule CL_Model_lpDefF_instantiate1 >>
       simp [CL_Model_lpDefF_def]) >>
    (let val specialize =
       rpt (qpat_x_assum `!ps phi2. _` (qspecl_then [`ps`, `phi2`] assume_tac)) >> fs []
     in
       specialize >>
       Cases_on `CL_Verify_denote m env phi2 d e` >> fs [] >> specialize >>
       Cases_on `CL_Verify_denote m env phi2 d e'` >> fs [] >> specialize
     end)) >>
  rpt strip_tac >>
  qpat_x_assum `!m env phi1 d e. _`
    (qspecl_then [`m`, `env`, `phi1`, `d`, `e`] mp_tac) >> simp [] >>
  disch_then (qspecl_then [`ps`, `phi2`] mp_tac) >> simp []
QED
