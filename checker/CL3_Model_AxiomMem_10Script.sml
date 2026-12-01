Theory CL3_Model_AxiomMem_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Denote_1 CLT_Kernel_Env CLT_SetModel_Value CLT_Term_Syntax CLT3_Kernel_StdAxioms CL_SetModel_Ops_3
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_Kernel_ExprOps CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Univ_1 CLT_SetModel_Ops CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_SetTheory_Derive_Choice CLT_Kernel_Basis_Builder CLT_Kernel_Level CLT_Term_Const CLT_Prelude CL_Kernel_Expr_2 CLT_Verify_EnvPreds CLT_Verify_Denote
  CL3_Kernel_StdAxioms_1 CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4
  CL3_Verify_StdAxiomPin_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4
  CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9
  CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_SetTheory_Derive_Choice_1 CL3_Model_AxiomMem_1
  CL3_Model_AxiomMem_2 CL3_Model_AxiomMem_3 CL3_Model_AxiomMem_4 CL3_Model_AxiomMem_5 CL3_Model_AxiomMem_6
  CL3_Model_AxiomMem_7 CL3_Model_AxiomMem_8 CL3_Model_AxiomMem_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.choice_mem  Model_AxiomMem.lean:596 *)
Theorem CL_Model_choice_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(cv:CL_ConstantVal).
          CL_stdAxiomOk env cv ==>
          cv.name = CL_choiceName ==>
          (!(psi:CL_Name -> num) (ta:CL_Term_Term).
             CL_Verify_denote (FST mp) env psi 0 cv.type = SOME ta ==>
             (!(rho:num -> 'V).
                L.Mem (CL_Semantics_interp L rho (CL_Term_Term_const CL_Term_BConst_choice [psi CL_uN]))
                  (CL_Semantics_interp L rho ta)))))
Proof
  rpt strip_tac >>
  `(?cvN capsN. CL_Env_findQ env CL_nonemptyName = SOME (CL_ConstantInfo_indInfo cvN capsN) /\
       cvN.levelParams = (CL_ConstantInfo_toConstantVal CL_nonemptyA).levelParams /\
       cvN.type = (CL_ConstantInfo_toConstantVal CL_nonemptyA).type) /\
   (?cvNi Ti. CL_Env_findQ env CL_nonemptyIntroName = SOME (CL_ConstantInfo_ctorInfo cvNi 1 1 Ti) /\
       cvNi.levelParams = (CL_ConstantInfo_toConstantVal CL_nonemptyIntroA).levelParams /\
       cvNi.type = (CL_ConstantInfo_toConstantVal CL_nonemptyIntroA).type) /\
   (?cvNr mI rP isK rulesN. CL_Env_findQ env CL_nonemptyRecName = SOME (CL_ConstantInfo_recInfo cvNr mI rP isK rulesN) /\
       cvNr.levelParams = (CL_ConstantInfo_toConstantVal CL_nonemptyRecA).levelParams /\
       cvNr.type = (CL_ConstantInfo_toConstantVal CL_nonemptyRecA).type) /\
   CL_ConstantVal_matchesPin cv CL_choiceA`
    by metis_tac [CL_Verify_nonempty_shapes] >>
  `cv.type = CL_choiceA.type` by fs [CL_ConstantVal_matchesPin_def] >>
  `cv.type = CL_Expr_forallE (CL_Expr_sort (CL_Level_param CL_uN))
    (CL_Expr_forallE (CL_Expr_app (CL_Expr_const CL_nonemptyName [CL_Level_param CL_uN])
      (CL_Expr_bvar 0)) (CL_Expr_bvar 1))` by metis_tac [CL_Model_choice_shapeS] >>
  `(CL_ConstantInfo_toConstantVal (CL_ConstantInfo_indInfo cvN capsN)).levelParams = [CL_uN]`
    by simp [CL_ConstantInfo_toConstantVal_def, CL_nonemptyA_def,
      CL_BasisDSL_uN_def, CL_BasisDSL_bn_def, CL_uN_def] >>
  `!d. CL_Verify_denote (FST mp) env psi d (CL_Expr_const CL_nonemptyName [CL_Level_param CL_uN]) =
       SOME (FST mp CL_nonemptyName psi)` by metis_tac [CL_Model_denote_selfParam_constS] >>
  qpat_x_assum `CL_Verify_denote _ _ _ 0 cv.type = SOME ta` mp_tac >>
  asm_simp_tac (srw_ss()) [CL_Verify_denote_forallE, CL_Verify_denote_sort, CL_Verify_denote_app,
    CL_Verify_denote_fvar, CL_Expr_instantiate1_def, CL_Level_eval_def] >>
  disch_then (SUBST_ALL_TAC o GSYM) >>
  `!A. CL_Semantics_interp L (CL_Semantics_cons A rho) (FST mp CL_nonemptyName psi) =
       CL_Semantics_interp L rho (FST mp CL_nonemptyName psi)` by metis_tac [CL_Model_acval_interp_closed] >>
  `!A. L.Mem A (CL_SetTheory_univ L (psi CL_uN)) ==>
    CL_SetModel_dnegSpace L A = CL_SetTheory_app L (CL_Semantics_interp L rho (FST mp CL_nonemptyName psi)) A`
    by metis_tac [CL_Model_dneg_eq_nonempty] >>
  asm_simp_tac (srw_ss()) [CL_Semantics_interp_def, CL_Semantics_cons_def, CL_SetModel_bval_def,
    CL_Term_lv_def, CL_List_getD_def, oEL_def, CL_Option_getD_def, CL_SetModel_choiceV_def] >>
  REWRITE_TAC [GSYM (EVAL “SUC 0”), CL_Semantics_cons_def] >>
  irule CL_SetModel_lamV_mem >> asm_simp_tac (srw_ss()) [CL_SetModel_IsTy_piV] >>
  rpt strip_tac >>
  qpat_x_assum `!A. L.Mem A _ ==> CL_SetModel_dnegSpace L A = _`
    (fn th => drule_then (fn eq => rewrite_tac [GSYM eq]) th) >>
  irule CL_SetModel_lamV_mem >>
  metis_tac [CL_SetTheory_IsTy_of_mem_univ, CL_SetModel_exists_mem_of_dneg, CL_SetTheory_schoice_mem]
QED
