Theory CL3_Model_AxiomMem_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Denote_1 CLT_Kernel_Env CLT3_Kernel_StdAxioms CLT_Term_Syntax CLT_SetTheory_Derive_Pt
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_Kernel_ExprOps CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Graphs CLT_Semantics_WellDenoted CLT_Kernel_Level CLT_SetTheory_Core CLT_SetModel_Ops
  CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CL_Kernel_Expr_2 CLT_Verify_Level CLT_Verify_Denote
  CL_SetTheory_Derive_Univ_1 CL3_Verify_Denote_Pinned_1 CL3_Kernel_StdAxioms_1 CL3_Model_Env_Laws_1
  CL3_SetTheory_Derive_Pt_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4
  CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9
  CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_Verify_StdAxiomPin_1 CL3_Model_AxiomMem_1 CL3_Model_AxiomMem_2
  CL3_Model_AxiomMem_3 CLT_SetModel_Value
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.propext_mem  Model_AxiomMem.lean:261 *)
Theorem CL_Model_propext_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(cv:CL_ConstantVal).
          CL_stdAxiomOk env cv ==>
          cv.name = CL_propextName ==>
          (!(psi:CL_Name -> num) (ta:CL_Term_Term).
             CL_Verify_denote (FST mp) env psi 0 cv.type = SOME ta ==>
             (!(rho:num -> 'V).
                L.Mem (CL_Semantics_interp L rho (CL_Term_Term_const CL_Term_BConst_propext []))
                  (CL_Semantics_interp L rho ta)))))
Proof
  (* Recover the pinned syntax and compute its denotation. *)
  rpt strip_tac >>
  drule_all CL_Verify_iff_shapes >> strip_tac >>
  ‘cv.type = CL_propextA.type’ by fs [CL_ConstantVal_matchesPin_def] >>
  drule CL_Model_propext_shapeS >> disch_tac >>
  ‘CL_Verify_BasisPinnedTT env (FST mp)’ by fs [CL_Model_EnvModel_def] >>
  ‘CL_Verify_EqStored env’ by metis_tac [CL_Verify_BasisPinnedTT_eqStored] >>
  ‘!d. CL_Verify_denote (FST mp) env psi d (CL_Expr_const CL_iffName []) =
       SOME (FST mp CL_iffName psi)’ by
    (gen_tac >> irule CL_Model_denote_levelless_const >>
     qexists_tac ‘CL_ConstantInfo_indInfo cvI caps’ >>
     simp [CL_ConstantInfo_toConstantVal_def]) >>
  qpat_x_assum ‘CL_Verify_denote _ _ _ _ cv.type = SOME ta’ mp_tac >>
  qpat_x_assum ‘cv.type = CL_Expr_forallE _ _’ (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  simp [CL_Verify_denote_forallE, CL_Verify_denote_sort, CL_Verify_denote_app,
        CL_Verify_denote_fvar, CL_Expr_instantiate1_def, CL_Level_eval_def,
        CL_Verify_denote_eqConst] >>
  disch_then (SUBST1_TAC o SYM) >>
  (* The equality leaf is Eq at universe level one. *)
  qabbrev_tac ‘eqPsi = CL_Level_substFn psi [CL_Verify_eqLp env] [CL_Level_succ CL_Level_zero]’ >>
  ‘CL_Model_EqLaw L env (FST mp)’ by fs [CL_Model_EnvModelM_def] >>
  ‘!rho' A B. L.Mem A (CL_SetTheory_univ L 0) /\
             L.Mem B (CL_SetTheory_univ L 0) ==>
       CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L
         (CL_Semantics_interp L rho' (FST mp CL_eqName eqPsi)) (CL_SetTheory_univ L 0)) A) B =
         CL_SetTheory_eqv L A B’ by
    (rpt strip_tac >>
     mp_tac (Q.SPECL [‘env’,‘FST (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)’] (MATCH_MP CL_Model_EqLaw_at (ASSUME “CL_SetTheory (L:'V CL_SetTheory_ops)”))) >>
     ntac 3 (impl_tac >- simp []) >>
     disch_then (qspec_then ‘eqPsi’ (mp_tac o CONJUNCT1)) >>
     disch_then (qspecl_then [‘rho'’,‘CL_SetTheory_univ L 0’,‘A’,‘B’] mp_tac) >>
     qpat_x_assum ‘CL_SetTheory L’
       (mp_tac o MATCH_MP (Q.INST [‘n’ |-> ‘0’] CL_SetTheory_univ_mem_univ)) >>
     simp [Abbr ‘eqPsi’, CL_Level_substFn_def, CL_Level_eval_def]) >>
  ‘!rho' w. CL_Semantics_interp L (CL_Semantics_cons w rho') (FST mp CL_iffName psi) =
             CL_Semantics_interp L rho' (FST mp CL_iffName psi)’ by
    (rpt gen_tac >> irule CL_Model_acval_interp_closed >> metis_tac []) >>
  ‘!rho' A B w. L.Mem A (CL_SetTheory_univ L 0) /\
                 L.Mem B (CL_SetTheory_univ L 0) /\
                 L.Mem w (CL_SetTheory_app L (CL_SetTheory_app L
                    (CL_Semantics_interp L rho' (FST mp CL_iffName psi)) A) B) ==> A = B’ by
    (rpt strip_tac >>
     mp_tac (Q.SPECL [‘env’,‘mp’] (MATCH_MP CL_Model_iff_forces_eq (ASSUME “CL_SetTheory (L:'V CL_SetTheory_ops)”))) >>
     impl_tac >- simp [] >>
     disch_then (qspecl_then [‘cvI’,‘caps’,‘cvIi’,‘cvIr’,‘TT’,‘mI’,‘rP’,‘isK’,‘rules’] mp_tac) >>
     simp [] >> disch_then (qspecl_then [‘psi’,‘rho'’,‘A’,‘B’,‘w’] mp_tac) >> simp []) >>
  (* All three products are over truth values; inhabited Iff forces equality. *)
  simp [CL_Semantics_interp_def, CL_SetModel_bval_def] >>
  PURE_REWRITE_TAC [TWO, ONE, CL_Semantics_cons_def] >> simp [] >>
  irule CL_Model_pt_mem_piV_of >> simp [] >> rpt strip_tac >>
  TRY (irule CL_Model_piV_mem_univZero_of >> simp [] >> rpt strip_tac) >>
  TRY (irule CL_Model_pt_mem_piV_of >> simp [] >> rpt strip_tac) >>
  TRY (irule CL_Model_piV_mem_univZero_of >> simp [] >> rpt strip_tac) >>
  TRY (irule CL_Model_pt_mem_piV_of >> simp [] >> rpt strip_tac) >>
  simp [CL_SetTheory_eqv_mem_univZero] >>
  ‘x = x'’ by metis_tac [] >> gvs [CL_SetTheory_pt_mem_eqv_self]
QED
