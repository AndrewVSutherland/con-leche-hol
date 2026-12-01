Theory CL3_Model_Inductives_TargetCallCore_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair CLT_Prelude
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Shift_1 CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT_Term_Syntax CLT_Kernel_Expr
  CLT_SetTheory_Derive_Pt CL_Semantics_Kit_1 CLT_Verify_Denote_VClosed CLT_Kernel_Name CLT_Semantics_Interp
  CLT_Semantics_WellDenoted CLT_Kernel_ExprOps CLT_Semantics_Tower_TowerKit CLT_Kernel_Level CLT_Semantics_Sat
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT3_Kernel_Env CLT_Model_Currency CLT_Verify_Denote
  CLT_SetTheory_Derive_TypeU CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Model_Inductives_BlockRecTyShapeRun_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.memberHoles_formers  Model_Inductives_TargetCallCore.lean:60 *)
Theorem CL_Model_memberHoles_formers:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(d:'V CL_Model_BlockData) (pp:CL_BlockShape).
          CL_Model_BlockMembersRun L envC (FST mpC) d pp ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V) (hv:'V list).
             (!(t:num).
                t < LENGTH (CL_BlockShape_formers pp) ==>
                (?(TT:CL_Term_Term).
                   CL_Verify_denote (FST mpC) envC psi 0
                     (CL_List_getD (CL_BlockShape_formers pp) t CL_instInhabitedConstantVal).type =
                     SOME TT /\
                   L.Mem (CL_List_getD hv t (CL_SetTheory_pt L)) (CL_Semantics_interp L rho TT))) ==>
             (!(t':num).
                t' < LENGTH (MAP (\(cv:CL_ConstantVal). cv.type) (CL_BlockShape_formers pp)) ==>
                ~CL_Expr_hasFvar
                   (CL_List_getD (MAP (\(cv:CL_ConstantVal). cv.type) (CL_BlockShape_formers pp)) t'
                      CL_instInhabitedExpr) /\
                CL_Expr_looseBVarsBounded 0
                  (CL_List_getD (MAP (\(cv:CL_ConstantVal). cv.type) (CL_BlockShape_formers pp)) t'
                     CL_instInhabitedExpr) /\
                CL_Verify_ConstsBound envC
                  (CL_List_getD (MAP (\(cv:CL_ConstantVal). cv.type) (CL_BlockShape_formers pp)) t'
                     CL_instInhabitedExpr) /\
                (?(TT:CL_Term_Term).
                   CL_Verify_denote (FST mpC) envC psi 0
                     (CL_List_getD (MAP (\(cv:CL_ConstantVal). cv.type) (CL_BlockShape_formers pp)) t'
                        CL_instInhabitedExpr) =
                     SOME TT /\
                   (!(sigma:num -> 'V). CL_Model_WellDenotedTy L sigma TT) /\
                   (!(sigma:num -> 'V).
                      L.Mem (CL_List_getD hv t' (CL_SetTheory_pt L)) (CL_Semantics_interp L sigma TT)))))))
Proof
  PURE_REWRITE_TAC [LENGTH_MAP] >> rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  qabbrev_tac `cv = EL t' (CL_BlockShape_formers pp)` >>
  `oEL t' (CL_BlockShape_formers pp) = SOME cv` by simp [oEL_THM, Abbr `cv`] >>
  `CL_List_getD (MAP (\(c:CL_ConstantVal). c.type) (CL_BlockShape_formers pp)) t'
     CL_instInhabitedExpr = cv.type` by
     simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM, EL_MAP, Abbr `cv`] >>
  qpat_x_assum `CL_List_getD (MAP _ _) _ _ = _` (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_x_assum `CL_Model_BlockMembersRun _ _ _ _ _` (mp_tac o el 4 o CONJUNCTS o REWRITE_RULE [CL_Model_BlockMembersRun_def]) >>
  disch_then (qspecl_then [`t'`, `cv`] mp_tac) >> simp [] >> strip_tac >>
  `CL_Expr_constsResolve envC cv.type` by
    fs [CL_Model_FormerInEnv_def, CL_Model_FormerDeclared_def] >>
  qpat_x_assum `CL_Model_FormerData _ _ _ _ _ _ _` mp_tac >>
  PURE_REWRITE_TAC [CL_Model_FormerData_def] >> strip_tac >>
  qpat_x_assum `!t:num. _ ==> ?TT. _` (qspec_then `t'` mp_tac) >>
  simp [CL_List_getD_def, CL_Option_getD_def] >> strip_tac >>
  `CL_Term_Term_bvarsBelow 0
     (CL_Semantics_mkPisAV (d.ppsM t' psi) (CL_Term_Term_sort (CL_Level_eval psi d.resSort)))` by
    metis_tac [CL_Model_bvarsBelow_of_reading, CL_Expr_WScoped_of_not_hasFvar] >>
  simp [CL_Verify_constsBound_of_constsResolve] >>
  simp [CL_Model_WellDenotedTy_def, CL_Semantics_IsTy_mkPisAV_sort, CL_List_getD_def] >>
  metis_tac [CL_Semantics_interp_closed]
QED
