Theory CL3_Model_NatSem_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CL_Semantics_Interp_1 CL_Verify_Denote_1 CLT_Kernel_Env CLT_Kernel_Basis_Names
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_Model_Env_Laws
  CLT_SetTheory_Derive_Graphs CL_Verify_EnvGuards_1 CLT3_Kernel_CoreDefs CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CL_Kernel_Expr_2 CL_Kernel_Name_1 CLT_Verify_Denote CL3_Verify_EnvGuards_1
  CL3_Model_Env_Laws_1 CL3_Kernel_CoreDefs_1 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3
  CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8
  CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_Model_NatSem_1 CL3_Model_NatSem_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());


Theorem natPred_cons_one[local]:
  !x r. CL_Semantics_cons x r 1 = r 0
Proof
  rpt gen_tac >> ONCE_REWRITE_TAC [ONE] >> simp [CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Model.natOpV_pred  Model_NatSem.lean:273 *)
Theorem CL_Model_natOpV_pred:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Model_NatOps L env m phi ==>
       CL_Model_NatHeads L env m phi ==>
       (!(ci:CL_ConstantInfo).
          CL_Env_findQ env CL_natPredName = SOME ci ==>
          (!(rho:num -> 'V) (a:num).
             CL_SetTheory_app L (CL_Semantics_interp L rho (m CL_natPredName phi))
               (CL_Semantics_interp L rho (CL_Model_natLit L env m phi a)) =
               CL_Semantics_interp L rho (CL_Model_natLit L env m phi (a - 1)))))
Proof
  rpt strip_tac
  >> `MEM CL_natPredName CL_natOpNames` by simp [CL_natOpNames_def]
  >> `CL_natOpGuard env CL_natPredName /\
      EVERY (CL_natOpPinnedOk env) (CL_natOpDeps CL_natPredName)` by
       (qpat_x_assum `CL_Model_NatOps L env m phi` mp_tac
        >> rw [CL_Model_NatOps_def]
        >> first_x_assum (qspec_then `CL_natPredName` mp_tac)
        >> asm_rewrite_tac []
        >> disch_then (qspec_then `ci` mp_tac)
        >> simp [])
  >> `CL_natLitSupported env` by metis_tac [CL_natOpGuard_inv]
  >> `?cip. CL_Env_findQ env CL_natPredName = SOME cip /\
            (CL_ConstantInfo_toConstantVal cip).levelParams = []` by
       (drule CL_natOpDepsOk_inv
        >> disch_then (qspec_then `CL_natPredName` mp_tac)
        >> simp [CL_natOpDeps_def])
  >> `cip = ci` by metis_tac [optionTheory.SOME_11]
  >> qpat_x_assum `cip = ci` SUBST_ALL_TAC
  >> drule CL_natLitSupported_inv
  >> strip_tac
  >> `!d. CL_Verify_denote m env phi d (CL_Expr_const CL_natPredName []) =
           SOME (m CL_natPredName phi)` by
       (gen_tac >> irule CL_Model_denote_levelless_const >> metis_tac [])
  >> `!d. CL_Verify_denote m env phi d (CL_Expr_const CL_natZeroName []) =
           SOME (m CL_natZeroName phi)` by
       (gen_tac >> irule CL_Model_denote_levelless_const
        >> simp [CL_ConstantInfo_toConstantVal_def] >> metis_tac [])
  >> `!d. CL_Verify_denote m env phi d (CL_Expr_const CL_natSuccName []) =
           SOME (m CL_natSuccName phi)` by
       (gen_tac >> irule CL_Model_denote_levelless_const
        >> simp [CL_ConstantInfo_toConstantVal_def] >> metis_tac [])
  >> `!n. L.Mem (CL_Semantics_interp L rho (CL_Model_natLit L env m phi n))
                 (CL_Semantics_interp L rho (m CL_natName phi))` by
       (gen_tac >> irule CL_Model_natLit_mem >> asm_rewrite_tac [])
  >> `L.Mem (CL_Semantics_interp L rho (m CL_natZeroName phi))
             (CL_Semantics_interp L rho (m CL_natName phi))` by
       (qpat_x_assum `!n. L.Mem _ _` (qspec_then `0` mp_tac)
        >> simp [CL_Model_natLit_def, CL_Verify_natLitT_def])
  >> `!n x y. CL_Semantics_interp L (CL_Semantics_cons y (CL_Semantics_cons x rho)) (m n phi) =
              CL_Semantics_interp L rho (m n phi)` by
       (rpt gen_tac >> irule CL_Model_acval_interp_closed >> metis_tac [])
  >> drule_then (qspecl_then [`env`, `phi`, `m`] mp_tac) CL_Model_natEq_value
  >> asm_rewrite_tac []
  >> disch_then (qspec_then `CL_natPredName` mp_tac)
  >> asm_rewrite_tac []
  >> disch_then (qspec_then `ci` mp_tac)
  >> asm_rewrite_tac []
  >> disch_then assume_tac
  >> Cases_on `a`
  >| [pop_assum (qspecl_then
        [`(CL_Expr_app (CL_Expr_const CL_natPredName [])
             (CL_Expr_const CL_natZeroName []), CL_Expr_const CL_natZeroName [])`,
         `CL_Term_Term_app (m CL_natPredName phi) (m CL_natZeroName phi)`,
         `m CL_natZeroName phi`, `rho`,
         `CL_Semantics_interp L rho (m CL_natZeroName phi)`,
         `CL_Semantics_interp L rho (m CL_natZeroName phi)`] mp_tac)
      >> asm_simp_tac (srw_ss ())
           [CL_natOpEquations_def, LET_THM, CL_Verify_denote_app, CL_Semantics_interp_def,
            CL_Model_natLit_def, CL_Verify_natLitT_def],
      pop_assum (qspecl_then
       [`(CL_Expr_app (CL_Expr_const CL_natPredName [])
            (CL_Expr_app (CL_Expr_const CL_natSuccName [])
               (CL_Expr_fvar 0 (CL_Expr_const CL_natName []))),
           CL_Expr_fvar 0 (CL_Expr_const CL_natName []))`,
        `CL_Term_Term_app (m CL_natPredName phi)
           (CL_Term_Term_app (m CL_natSuccName phi) (CL_Term_Term_bvar 1))`,
        `CL_Term_Term_bvar 1`, `rho`,
        `CL_Semantics_interp L rho (CL_Model_natLit L env m phi n)`,
        `CL_Semantics_interp L rho (m CL_natZeroName phi)`] mp_tac)
  >> `CL_Model_natLit L env m phi (SUC n) =
      CL_Term_Term_app (m CL_natSuccName phi) (CL_Model_natLit L env m phi n)` by
       (simp [ADD1] >> irule CL_Model_natLit_succ >> asm_rewrite_tac [])
  >> asm_simp_tac (srw_ss ())
       [CL_natOpEquations_def, LET_THM, CL_Verify_denote_app, CL_Verify_denote_fvar,
        CL_Semantics_interp_def, CL_Semantics_cons_def, natPred_cons_one]]
QED
