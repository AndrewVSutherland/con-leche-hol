Theory CL3_Model_Inductives_TargetCallPatch_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_Semantics_Interp CLT3_Kernel_Inductives_Positivity CLT_SetTheory_Derive_LfpTuple
  CLT_Semantics_Tower_TowerKit CLT3_Kernel_Inductives_BlockInstall CLT_Term_Subst CLT_Semantics_Sat
  CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT3_Kernel_Inductives_BlockShape
  CL3_Model_Inductives_BlockPosRun_1 CL3_Model_Inductives_BlockPosRun_2 CL3_Model_Inductives_BlockPosRun_3
  CL3_Model_Inductives_BlockPosRun_4 CL3_Model_Inductives_BlockPosRun_5 CL3_Model_Inductives_BlockPosRun_6
  CL3_Model_Inductives_BlockPosRun_7 CL3_Model_Inductives_FormerInEnv_1 CL3_Model_Inductives_FormerInEnv_2
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Inductives_BlockStageCtors_1
  CL3_Model_Inductives_BlockStageCtors_2 CL3_Model_Inductives_BlockStageCtors_3
  CL3_Model_Inductives_BlockStageCtors_4 CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2
  CL3_Model_Env_BlockLfpTup_1 CL3_Model_Env_BlockLfpTup_2 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_TargetNodeDynOf_1
  CL3_Model_Inductives_TargetNodeDynOf_2 CL3_Model_Inductives_TargetNodeDynOf_3
  CL3_Model_Inductives_TargetNodeDynOf_4 CL3_Model_Inductives_TargetNodeDynOf_5
  CL3_Model_Inductives_TargetNodeDynOf_6 CL3_Model_Inductives_TargetNodeDynOf_7
  CL3_Model_Inductives_TargetNodeDynOf_8 CL3_Model_Inductives_TargetNodeDynOf_9
  CL3_Model_Inductives_TargetNodeDynOf_10 CL3_Model_Inductives_TargetNodeDynOf_13
  CL3_Model_Inductives_BlockAbsRead_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.frame0_sat  Model_Inductives_TargetCallPatch.lean:45 *)
Theorem CL_Model_frame0_sat:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (envI:CL_Env) (envC:CL_Env) (mk:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envI (FST mk) /\ CL_Model_EnvModelM L envI (FST mk) (SND mk) ==>
       (!(mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
          (!(ctx:CL_NestCtx) (d:'V CL_Model_BlockData) (ns:CL_PosTree list).
             CL_Model_DynCtx L FF envI envC mk mpC ctx d ns ==>
             (!(psi:CL_Name -> num) (rhop:num -> 'V).
                CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rhop ==>
                (!(Y:num -> 'V).
                   CL_SetTheory_InTupleSpace L ((CL_Model_BlockData_toLfp d).w psi)
                     (CL_Model_BlockData_toLfp d).N
                     (CL_Model_LfpDatum_idx L (CL_Model_BlockData_toLfp d) psi rhop)
                     Y ==>
                   CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_holeCtx d psi))
                     (CL_Model_LfpDatum_frame L (CL_Model_BlockData_toLfp d) psi rhop Y))))))
Proof
  rpt strip_tac >>
  `MEM (CL_Model_BlockData_toLfp d) (SND mpC)` by
    (qpat_x_assum `CL_Model_DynCtx _ _ _ _ _ _ _ _ _` mp_tac >>
     simp [CL_Model_DynCtx_def]) >>
  `CL_Model_LfpClause L (FST mpC) (CL_Model_BlockData_toLfp d)` by
    (qspec_then `L` mp_tac CL_Model_EnvModelM_lfpClause_of_mem >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`envC`, `mpC`] mp_tac) >> simp []) >>
  `(CL_Model_BlockData_toLfp d).k <= (CL_Model_BlockData_toLfp d).N` by
    (qpat_x_assum `CL_Model_LfpClause _ _ _` mp_tac >> simp [CL_Model_LfpClause_def]) >>
  `CL_SetTheory_InTupleSpaceU L ((CL_Model_BlockData_toLfp d).w psi)
       (CL_Model_BlockData_toLfp d).N
       (CL_Model_LfpDatum_idx L (CL_Model_BlockData_toLfp d) psi rhop) Y` by
    (irule CL_SetTheory_InTupleSpace_toU >> simp []) >>
  `(CL_Model_BlockData_toLfp d).k = d.k` by simp [CL_Model_BlockData_toLfp_def] >>
  simp [CL_Model_BlockData_holeCtx_def, REVERSE_APPEND, CL_Model_LfpDatum_frame_def] >>
  irule CL_Model_sat_of_spineFit >> simp [] >>
  qspec_then `L` mp_tac CL_Model_spineFit_range_lift >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then
    [`\t. CL_Semantics_mkPisAV (DROP d.nP (d.ppsM t psi))
          (CL_Term_Term_sort (CL_Model_BlockData_w d psi))`,
     `CL_Model_LfpDatum_holeVal L (CL_Model_BlockData_toLfp d) psi rhop Y`,
     `rhop`, `d.k`] (match_mp_tac o BETA_RULE)) >>
  rpt strip_tac >>
  `L.Mem (CL_Model_LfpDatum_holeVal L (CL_Model_BlockData_toLfp d) psi rhop Y t)
    (CL_Semantics_interp L rhop
       (CL_Semantics_mkPisAV ((CL_Model_BlockData_toLfp d).ids t psi)
           (CL_Term_Term_sort ((CL_Model_BlockData_toLfp d).w psi))))` by
    (irule CL_Model_LfpDatum_holeVal_mem >> simp []) >>
  pop_assum mp_tac >>
  simp [CL_Model_BlockData_toLfp_def, CL_Model_BlockData_IdsM_def]
QED
