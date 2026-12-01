Theory CL3_Model_AxiomReduce_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_StdAxioms CLT3_Kernel_TrustAxioms
  CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_CoreDefs
  CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote
  CLT_Verify_EnvWF CLT_Verify_Denote_Pinned CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Verify_Denote_1
  CL_Verify_EnvWF_1 CLT_SetTheory_Derive_Pt CLT_Kernel_ExprOps CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Graphs CL_Semantics_Interp_1 CLT_Semantics_WellDenoted CLT_Kernel_Level CLT_SetModel_Ops
  CL_Kernel_Name_1 CLT_Verify_Level CL3_Kernel_TrustAxioms_1 CL3_Model_Cover_1 CL3_Model_Cover_2
  CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Harvest_1 CL3_Model_Harvest_2
  CL3_Model_Harvest_3 CL3_Model_Harvest_4 CL3_Model_Harvest_5 CL3_Model_Harvest_6 CL3_Model_Harvest_7
  CL3_Model_Harvest_8 CL3_Model_Harvest_9 CL3_Semantics_DeclRun_1 CL3_Verify_Denote_Pinned_1
  CL3_Verify_OfReducePin_1 CL3_Model_AxiomMem_1 CL3_Model_AxiomMem_2 CL3_Model_AxiomMem_3 CL3_Model_AxiomMem_4
  CL3_Model_AxiomMem_5 CL3_Model_AxiomMem_6 CL3_Model_AxiomMem_7 CL3_Model_AxiomMem_8 CL3_Model_AxiomMem_9
  CL3_Model_AxiomMem_10 CL3_Model_Env_Laws_1 CL3_SetTheory_Derive_Pt_1 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2
  CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7
  CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_Model_AxiomReduce_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* The three product spaces have truth-valued fibres. At the innermost
   binder the input and output truth values coincide. *)
Theorem ofReduce_products[local]:
  !L A DD BB.
    CL_SetTheory L /\
    (!x y. L.Mem x A /\ L.Mem y A ==>
       DD x y = CL_SetTheory_eqv L x y /\ BB x y = DD x y) ==>
    L.Mem (CL_SetTheory_pt L)
      (CL_SetModel_piV L A (\x. CL_SetModel_piV L A
        (\y. CL_SetModel_piV L (BB x y) (\h. DD x y))))
Proof
  rpt gen_tac >> strip_tac >>
  ‘!x y. L.Mem x A /\ L.Mem y A ==>
         L.Mem (DD x y) (CL_SetTheory_univZero L)’ by
    metis_tac [CL_SetTheory_eqv_mem_univZero] >>
  irule CL_Model_pt_mem_piV_of >> simp [] >> rpt gen_tac >> disch_tac >> conj_tac
  >- (irule CL_Model_piV_mem_univZero_of >> simp [] >> rpt strip_tac >>
      irule CL_Model_piV_mem_univZero_of >> simp [] >> rpt strip_tac >>
      metis_tac []) >>
  irule CL_Model_pt_mem_piV_of >> simp [] >> rpt gen_tac >> disch_tac >> conj_tac
  >- (irule CL_Model_piV_mem_univZero_of >> simp [] >> rpt strip_tac >>
      metis_tac []) >>
  irule CL_Model_pt_mem_piV_of >> simp [] >> rpt strip_tac >>
  metis_tac [CL_SetTheory_eq_of_mem_eqv, CL_SetTheory_pt_mem_eqv_self]
QED

(* Lean: ConLeche.Model.ofReduce_mem  Model_AxiomReduce.lean:96 *)
Theorem CL_Model_ofReduce_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(cv:CL_ConstantVal).
          CL_ofReduceAxOk env cv ==>
          cv.name = CL_ofReduceNatName \/ cv.name = CL_ofReduceBoolName ==>
          (!(psi:CL_Name -> num) (ta:CL_Term_Term).
             CL_Verify_denote (FST mp) env psi 0 cv.type = SOME ta ==>
             (!(rho:num -> 'V).
                L.Mem (CL_Semantics_interp L rho CL_Term_Term_prf) (CL_Semantics_interp L rho ta)))))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> strip_tac >>
  gen_tac >> disch_tac >> disch_tac >> rpt gen_tac >> disch_tac >> gen_tac >>
  drule CL_Model_ofReduce_gatesS >> strip_tac >>
  drule CL_Verify_reduceElem_sort >> strip_tac >>
  rename1 ‘CL_ConstantVal_matchesPin cvR _’ >>
  rename1 ‘CL_Env_findQ env (CL_reduceElemName _) = SOME ci’ >>
  ‘!c. (CL_reduceOpCvA c).levelParams = []’ by
    (gen_tac >> simp [CL_reduceOpCvA_def] >> IF_CASES_TAC >>
     simp [CL_reduceNatCvA_def, CL_reduceBoolCvA_def, CL_reduceOpRaw_def]) >>
  ‘(cvR:CL_ConstantVal).levelParams = []’ by
    (drule CL_Verify_matchesPin_invT >> simp []) >>
  ‘MEM (CL_ofReduceOp cv.name) CL_reduceOpNames’ by
    (simp [CL_ofReduceOp_def] >> IF_CASES_TAC >> simp [CL_reduceOpNames_def]) >>
  ‘CL_Verify_EqStored env’ by
    metis_tac [CL_Model_EnvModel_def, CL_Verify_BasisPinnedTT_eqStored] >>
  qabbrev_tac ‘m = FST mp’ >>
  qabbrev_tac ‘oc = CL_ofReduceOp cv.name’ >>
  qabbrev_tac ‘ec = CL_reduceElemName oc’ >>
  qabbrev_tac ‘ep = CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_succ CL_Level_zero]’ >>
  ‘ep (CL_Verify_eqLp env) = 1’ by
    simp [Abbr ‘ep’, CL_Level_substFn_def, CL_Level_eval_def] >>
  ‘!d. CL_Verify_denote m env psi d (CL_Expr_const ec []) = SOME (m ec psi)’ by
    metis_tac [CL_Model_denote_levelless_const] >>
  ‘!d. CL_Verify_denote m env psi d (CL_Expr_const oc []) = SOME (m oc psi)’ by
    metis_tac [CL_Model_denote_levelless_const, CL_ConstantInfo_toConstantVal_def] >>
  ‘!d. CL_Verify_denote m env psi d (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero]) =
       SOME (m CL_eqName ep)’ by
    simp [Abbr ‘ep’, CL_Verify_denote_eqConst] >>
  ‘cv.type =
      CL_Expr_forallE (CL_Expr_const ec [])
        (CL_Expr_forallE (CL_Expr_const ec [])
           (CL_Expr_forallE
              (CL_Expr_app
                 (CL_Expr_app
                    (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero])
                       (CL_Expr_const ec []))
                    (CL_Expr_app (CL_Expr_const oc []) (CL_Expr_bvar 1)))
                 (CL_Expr_bvar 0))
              (CL_Expr_app
                 (CL_Expr_app
                    (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero])
                       (CL_Expr_const ec []))
                    (CL_Expr_bvar 2))
                 (CL_Expr_bvar 1))))’ by
    (unabbrev_all_tac >> metis_tac [CL_Model_ofReduce_shapeS]) >>
  ‘CL_ConstantInfo_name ci = ec /\ MEM ci env.consts’ by
    metis_tac [CL_Env_findQ_name, CL_Env_findQ_mem] >>
  ‘CL_Verify_denote m env psi 0 (CL_ConstantInfo_toConstantVal ci).type =
     SOME (CL_Term_Term_sort 1)’ by
    simp [CL_Verify_denote_sort, CL_Level_eval_def] >>
  qabbrev_tac ‘AA = CL_Semantics_interp L rho (m ec psi)’ >>
  qabbrev_tac ‘OO = CL_Semantics_interp L rho (m oc psi)’ >>
  qabbrev_tac ‘QQ = CL_Semantics_interp L rho (m CL_eqName ep)’ >>
  ‘L.Mem AA (CL_SetTheory_univ L 1)’ by
    (simp [Abbr ‘AA’] >>
     ‘!c. MEM c env.consts ==>
          !p t. CL_Verify_denote m env p 0 (CL_ConstantInfo_toConstantVal c).type = SOME t ==>
          !r. L.Mem (CL_Semantics_interp L r (m (CL_ConstantInfo_name c) p))
                    (CL_Semantics_interp L r t)’ by
       fs [CL_Model_EnvModelM_def] >>
     qpat_x_assum ‘!c. MEM c env.consts ==> _’ (qspec_then ‘ci’ mp_tac) >>
     impl_tac >- (first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [‘psi’, ‘CL_Term_Term_sort 1’] mp_tac) >>
     simp [CL_Semantics_interp_def, CL_Verify_denote_sort, CL_Level_eval_def]) >>
  ‘!r. CL_Semantics_interp L r (m ec psi) = AA’ by
    (simp [Abbr ‘AA’] >> metis_tac [CL_Model_acval_interp_closed]) >>
  ‘!r. CL_Semantics_interp L r (m oc psi) = OO’ by
    (simp [Abbr ‘OO’] >> metis_tac [CL_Model_acval_interp_closed]) >>
  ‘!r. CL_Semantics_interp L r (m CL_eqName ep) = QQ’ by
    (simp [Abbr ‘QQ’] >> metis_tac [CL_Model_acval_interp_closed]) >>
  ‘!x. L.Mem x AA ==> CL_SetTheory_app L OO x = x’ by
    (simp [Abbr ‘AA’, Abbr ‘OO’] >>
     ‘CL_Model_ReduceOps L env m’ by fs [CL_Model_EnvModelM_def] >>
     fs [CL_Model_ReduceOps_def, Abbr ‘ec’] >>
     metis_tac []) >>
  ‘!x y. L.Mem x AA /\ L.Mem y AA ==>
     CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L QQ AA) x) y =
     CL_SetTheory_eqv L x y’ by
    (‘CL_Model_EqLaw L env m’ by fs [CL_Model_EnvModelM_def] >>
     drule_all CL_Model_EqLaw_at >>
     disch_then (qspec_then ‘ep’ (mp_tac o CONJUNCT1)) >>
     disch_then (qspecl_then [‘rho’, ‘AA’] mp_tac) >> simp []) >>
  qpat_x_assum ‘cv.type = CL_Expr_forallE _ _’ (fn sh =>
    qpat_x_assum ‘CL_Verify_denote _ _ _ 0 cv.type = SOME ta’
      (mp_tac o REWRITE_RULE [sh])) >>
  simp [CL_Verify_denote_forallE, CL_Verify_denote_app, CL_Verify_denote_fvar,
        CL_Expr_instantiate1_def, CL_Semantics_interp_def, CL_Semantics_cons_def, GSYM ADD1] >>
  disch_then (SUBST1_TAC o SYM) >>
  simp [CL_Semantics_interp_def, CL_Semantics_cons_def, GSYM ADD1] >>
  REWRITE_TAC [TWO, ONE, CL_Semantics_cons_def] >>
  match_mp_tac (BETA_RULE (Q.SPECL [‘L’, ‘AA’,
    ‘\x y. CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L QQ AA) x) y’,
    ‘\x y. CL_SetTheory_app L
        (CL_SetTheory_app L (CL_SetTheory_app L QQ AA) (CL_SetTheory_app L OO x)) y’]
    ofReduce_products)) >>
  simp [] >> rpt strip_tac >> simp []
QED
