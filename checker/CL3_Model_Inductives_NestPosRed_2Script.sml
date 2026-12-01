Theory CL3_Model_Inductives_NestPosRed_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CL_Verify_Denote_1 CL_SetModel_Ops_2 CLT3_Kernel_Error CLT_Model_Rules_Inputs
  CLT_Term_Syntax CLT3_Kernel_Name CLT_Kernel_Expr CL_Verify_Abstract_1 CLT3_Kernel_Inductives_Positivity
  CL_Verify_Denote_Lemmas_1 CL_Verify_Leaves_1 CLT_Kernel_Name CLT_Semantics_Interp CLT_Kernel_ExprOps
  CLT3_Kernel_Env CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted
  CLT_Kernel_Basis_Names CLT_Model_Rules_Motive CL_Verify_Denote_ErasedEq_1 CLT_Semantics_Tower_TowerKit
  CLT_Kernel_Level CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT3_Kernel_ExprOps CL_Semantics_Frame_1 CL_Semantics_Interp_1 CLT3_Kernel_CheckerBase CLT_Verify_Shift CLT_Model_Currency
  CLT_Kernel_CoreDefs CL_Model_OpenedCtx_1 CLT_Verify_Denote CLT_SetTheory_Derive_TypeU CLT_Verify_InferLeaves
  CL3_Model_CtxOkP_1 CL3_Kernel_Inductives_Positivity_1 CL3_Semantics_Inductives_FieldsEqOn_1
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Model_Rules_Motive_1 CL3_Verify_Leaves_1 CL3_Model_Inductives_NestPosOut_1
  CL3_Model_Inductives_TypeStep_1 CL3_Kernel_CheckerBase_1 CL3_Model_Inductives_NestPosRed_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem npr_frame_open:
  CL_Model_Rules_Frame d (CL_Expr_forallE a b) ==>
  CL_Model_Rules_Frame d a /\
  CL_Model_Rules_Frame (d + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar d a) 0)
Proof
  simp [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def,
        CL_Expr_looseBVarsBounded_def, CL_Expr_LeavesBounded_def,
        CL_Expr_fvarLeaves_def, MEM_APPEND] >>
  metis_tac [CL_Semantics_frame_open2, CL_Expr_LeavesBounded_def]
QED

Theorem npr_frame_close:
  CL_Model_Rules_Frame d a /\ CL_Model_Rules_Frame (d + 1) nb ==>
  CL_Model_Rules_Frame d (CL_Expr_forallE a (CL_Expr_abstract1 nb d 0))
Proof
  simp [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def,
        CL_Expr_looseBVarsBounded_def, CL_Expr_LeavesBounded_def,
        CL_Expr_fvarLeaves_def, MEM_APPEND] >>
  strip_tac >> simp [] >> rpt conj_tac
  >- metis_tac [CL_WScoped_abstract1]
  >- (qspecl_then [‘d’,‘nb’,‘0’] mp_tac CL_looseBVarsBounded_abstract1 >> simp [])
  >- (rpt strip_tac >> metis_tac [CL_Expr_fvarLeaves_abstract1_lt])
QED

Theorem npr_leaves_close:
  CL_Expr_WScoped (d + 1) nb /\ CL_Model_Rules_LeavesSub nd a /\
  CL_Model_Rules_LeavesSub nb (CL_Expr_instantiate1 b (CL_Expr_fvar d a) 0) ==>
  CL_Model_Rules_LeavesSub (CL_Expr_forallE nd (CL_Expr_abstract1 nb d 0))
                          (CL_Expr_forallE a b)
Proof
  simp [CL_Model_Rules_LeavesSub_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >>
  strip_tac >> gen_tac >> strip_tac
  >- metis_tac [] >>
  drule_all CL_Expr_fvarLeaves_abstract1_lt >> strip_tac >>
  ‘MEM l (CL_Expr_fvarLeaves (CL_Expr_instantiate1 b (CL_Expr_fvar d a) 0))’ by metis_tac [] >>
  drule CL_Expr_fvarLeaves_instantiate1 >>
  simp [CL_Expr_fvarLeaves_def] >> rpt strip_tac >> gvs [] >> metis_tac []
QED

Theorem npr_denote_close:
  CL_Expr_looseBVarsBounded 0 nb /\
  CL_Verify_denote m env phi d nd = SOME nda /\
  CL_Verify_denote m env phi (d + 1) nb = SOME nba ==>
  CL_Verify_denote m env phi d (CL_Expr_forallE nd (CL_Expr_abstract1 nb d 0)) =
    SOME (CL_Term_Term_pi nda nba)
Proof
  strip_tac >>
  ‘CL_Expr_ErasedEq (CL_Expr_instantiate1 (CL_Expr_abstract1 nb d 0) (CL_Expr_fvar d nd) 0) nb’
    by metis_tac [CL_Model_erasedEq_abstract1_instantiate1] >>
  ‘CL_Verify_denote m env phi (d + 1)
    (CL_Expr_instantiate1 (CL_Expr_abstract1 nb d 0) (CL_Expr_fvar d nd) 0) = SOME nba’
    by metis_tac [CL_Verify_denote_erasedEq] >>
  fs [CL_Verify_denote_forallE]
QED

Theorem npr_graded_open:
  CL_SetTheory L /\ CL_Model_Rules_GradedTy L D (CL_Term_Term_pi A B) ==>
  CL_Model_Rules_GradedTy L D A /\ CL_Model_Rules_GradedTy L (A :: D) B
Proof
  simp [CL_Model_Rules_GradedTy_def, CL_Model_WellDenotedTy_def] >>
  metis_tac [CL_Semantics_WellDenoted_hoist_piTy', CL_Model_WellDenotedTy_def]
QED

Theorem npr_context_open:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  CL_Model_CtxOkP L env m phi d D (CL_Expr_forallE a b) /\
  CL_Verify_denote m env phi d a = SOME A /\ CL_Model_Rules_GradedTy L D A ==>
  CL_Model_CtxOkP L env m phi d D a /\
  CL_Model_CtxOkP L env m phi (d + 1) (A :: D) (CL_Expr_instantiate1 b (CL_Expr_fvar d a) 0)
Proof
  simp [CL_Model_Rules_GradedTy_def] >>
  metis_tac [CL_Model_CtxOkP_forallE_ty, CL_Model_CtxOkP_forallE_body, CL_Model_CtxOkP_openS]
QED

Theorem npr_graded_close:
  CL_SetTheory L /\ CL_Model_Rules_GradedTy L D A /\
  CL_Model_Rules_GradedTy L (A :: D) B ==>
  CL_Model_Rules_GradedTy L D (CL_Term_Term_pi A B)
Proof
  strip_tac >> irule CL_Model_gradedTy_pi_intro >>
  fs [CL_Model_Rules_Graded_def, CL_Model_Rules_GradedTy_def, CL_Model_WellDenotedTy_def] >>
  metis_tac []
QED

Theorem npr_graded_replace:
  CL_SetTheory L /\ CL_Model_Rules_GradedTy L D N /\
  CL_Model_Rules_GradedTy L (A :: D) M /\
  (!rho. CL_Semantics_Sat L D rho ==> CL_Semantics_interp L rho A = CL_Semantics_interp L rho N) ==>
  CL_Model_Rules_GradedTy L D (CL_Term_Term_pi N M)
Proof
  strip_tac >> irule npr_graded_close >> simp [] >>
  qspecl_then [‘L’] (fn th => qspecl_then [‘D’,‘A’,‘N’,‘M’] mp_tac (UNDISCH th))
    CL_Model_gradedTy_cons_congr >> simp []
QED

Theorem npr_interp_pi_congr:
  CL_SetTheory L /\ CL_Semantics_Sat L D rho /\
  (!r. CL_Semantics_Sat L (A :: D) r ==> CL_Semantics_interp L r B = CL_Semantics_interp L r M) ==>
  CL_Semantics_interp L rho (CL_Term_Term_pi A B) =
  CL_Semantics_interp L rho (CL_Term_Term_pi A M)
Proof
  strip_tac >> simp [CL_Semantics_interp_pi] >> irule CL_SetModel_piV_congr >>
  simp [] >> rpt strip_tac >> metis_tac [CL_Semantics_Sat_cons]
QED

(* Lean: ConLeche.Model.posD_red  Model_Inductives_NestPosRed.lean:202 *)
Theorem CL_Model_posD_red:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num).
          CL_Model_Rules_RulesInputs L env m phi ==>
          (!(ctx:CL_NestCtx) (FF:num) (J:CL_PosJ) (ts:CL_PosTree list).
             CL_PosD (CL_fueledOps CL_CheckMode_verified FF) env ctx J ts ==> CL_Model_RedJ L env m phi J)))
Proof
  let
    val intros = rpt (gen_tac ORELSE DISCH_THEN strip_assume_tac)
    fun use_prem th k = first_assum (fn a => k (MP th a))
    fun use_ih d D t k =
      qpat_x_assum ‘CL_Model_Rules_Frame ^d _ ==> _’
        (fn ih => use_prem ih (fn th =>
          use_prem (Q.SPECL [D,t] th) (fn h =>
            use_prem h (fn h' => use_prem h' k))))
    fun field_result v = CONJUNCTS_THEN2 assume_tac
      (CONJUNCTS_THEN2 assume_tac (qx_choose_then v strip_assume_tac))
    val invert_pi = drule CL_Verify_denote_forallE_inv >>
      disch_then (qx_choose_then ‘ta’ (qx_choose_then ‘ba’
        (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac SUBST_ALL_TAC))))
    fun open_pi d =
      ‘CL_Model_Rules_GradedTy L Deltaa ta /\ CL_Model_Rules_GradedTy L (ta :: Deltaa) ba’
        by (irule npr_graded_open >> simp []) >>
      ‘CL_Model_Rules_Frame ^d a /\ CL_Model_Rules_Frame (^d + 1)
          (CL_Expr_instantiate1 b (CL_Expr_fvar ^d a) 0)’
        by (irule npr_frame_open >> simp []) >>
      ‘CL_Model_CtxOkP L env m phi ^d Deltaa a /\
       CL_Model_CtxOkP L env m phi (^d + 1) (ta :: Deltaa)
          (CL_Expr_instantiate1 b (CL_Expr_fvar ^d a) 0)’
        by (irule npr_context_open >> simp [])
  in
    gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
    gen_tac >> gen_tac >>
    qspecl_then [‘CL_fueledOps CL_CheckMode_verified FF’, ‘env’, ‘ctx’,
                ‘\J ts. CL_Model_RedJ L env m phi J’]
      (match_mp_tac o BETA_RULE) CL_PosD_ind >>
    simp [CL_Model_RedJ_def] >> rpt conj_tac >> intros >>
    fs [CL_Model_RedJ_def] >>
    TRY (IF_CASES_TAC >> fs [] >| [ALL_TAC, simp [CL_Model_Rules_LeavesSub_def] >> metis_tac []]) >>
    TRY (qpat_x_assum ‘(CL_fueledOps CL_CheckMode_verified FF).whnf env _ _ = CL_Except_ok _’
           (fn th => if is_var (rand (rhs (concl th))) then
                       assume_tac th >> metis_tac [CL_Model_red_whnf]
                     else NO_TAC))
    >~ [‘CL_Expr_forallE a (CL_Expr_abstract1 nb dep 0)’] >-
      (‘CL_Model_Rules_Frame dep (CL_Expr_forallE a b) /\
        CL_Model_Rules_LeavesSub (CL_Expr_forallE a b) e /\
        ?wa. CL_Verify_denote m env phi dep (CL_Expr_forallE a b) = SOME wa /\
             CL_Model_Rules_GradedTy L Deltaa wa /\
             !rho. CL_Semantics_Sat L Deltaa rho ==>
                CL_Semantics_interp L rho ea = CL_Semantics_interp L rho wa’
         by metis_tac [CL_Model_red_whnf] >>
       invert_pi >>
       ‘CL_Model_CtxOkP L env m phi dep Deltaa (CL_Expr_forallE a b)’
         by metis_tac [CL_Model_CtxOkP_of_subset, CL_Model_Rules_LeavesSub_def] >>
       open_pi ``dep:num`` >> use_ih ``(dep:num) + 1`` ‘ta :: Deltaa’ ‘ba’ (field_result ‘nba’) >>
       ‘CL_Expr_WScoped (dep + 1) nb /\ CL_Expr_looseBVarsBounded 0 nb’
          by fs [CL_Model_Rules_Frame_def] >>
       ‘CL_Model_Rules_Frame dep (CL_Expr_forallE a (CL_Expr_abstract1 nb dep 0))’
          by (irule npr_frame_close >> simp []) >>
       ‘CL_Model_Rules_LeavesSub (CL_Expr_forallE a (CL_Expr_abstract1 nb dep 0)) (CL_Expr_forallE a b)’
          by (irule npr_leaves_close >> simp [CL_Model_Rules_LeavesSub_def]) >>
       simp [] >> conj_tac >- metis_tac [CL_Model_Rules_LeavesSub_def] >>
       qexists_tac ‘CL_Term_Term_pi ta nba’ >> rpt conj_tac
       >- (irule npr_denote_close >> simp [])
       >- (irule npr_graded_close >> simp [])
       >- metis_tac [npr_interp_pi_congr])
    >~ [‘CL_closeTelescope [] _ _’] >-
      (qexists_tac ‘ca’ >>
       simp [CL_closeTelescope_def, CL_Semantics_mkPisAV_def, CL_Semantics_FieldsEqOn_def,
             CL_Model_Rules_LeavesSub_def])
    >~ [‘CL_closeTelescope (nd :: nds) _ _’] >-
      (RULE_ASSUM_TAC (PURE_REWRITE_RULE [ADD_ASSOC]) >>
       invert_pi >>
       open_pi ``(base:num) + j`` >>
       use_ih ``(base:num) + j`` ‘Deltaa’ ‘ta’ (field_result ‘nda’) >>
       use_ih ``((base:num) + j) + 1`` ‘ta :: Deltaa’ ‘ba’
         (qx_choose_then ‘abD’ (qx_choose_then ‘abN’ (qx_choose_then ‘B’ strip_assume_tac))) >>
       gvs [] >>
       qexistsl_tac [‘ta :: abD’,‘nda :: abN’,‘B’] >>
       simp [CL_Semantics_mkPisAV_def, CL_closeTelescope_def, CL_Semantics_FieldsEqOn_def] >>
       RULE_ASSUM_TAC (PURE_REWRITE_RULE [ADD_ASSOC]) >> PURE_REWRITE_TAC [ADD_ASSOC] >>
       ‘CL_Expr_WScoped ((base + j) + 1) (CL_closeTelescope nds ((base + j) + 1) res) /\
        CL_Expr_looseBVarsBounded 0 (CL_closeTelescope nds ((base + j) + 1) res)’
         by fs [CL_Model_Rules_Frame_def] >>
       rpt conj_tac
       >- (irule npr_denote_close >> simp [])
       >- (qspecl_then [‘L’,‘Deltaa’,‘ta’,‘nda’,‘CL_Semantics_mkPisAV abN B’] mp_tac
              (Q.GENL [‘L’,‘D’,‘A’,‘N’,‘M’] npr_graded_replace) >> simp [])
       >- (irule npr_frame_close >> simp [])
       >- (irule npr_leaves_close >> simp []))
  end
QED
