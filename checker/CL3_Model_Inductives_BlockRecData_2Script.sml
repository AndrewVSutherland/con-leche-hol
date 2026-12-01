Theory CL3_Model_Inductives_BlockRecData_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Shift_1 CLT_Term_Syntax CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs CLT_Kernel_Expr
  CLT_Kernel_Name CLT3_Kernel_Env CLT_Semantics_WellDenoted CLT_Kernel_ExprOps CLT_Semantics_Tower_TowerKit
  CLT_Verify_Denote_VClosed CLT_Kernel_Env CLT_SetTheory_Core CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel
  CLT_Kernel_Level CLT_Verify_Denote CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CL_Kernel_Name_1
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3
  CL3_Model_Inductives_BlockRecMem_4 CL3_Kernel_Inductives_BlockInstall_1 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockRecAssembly_1
  CL3_Model_Inductives_BlockRecAssembly_2 CL3_Model_Inductives_BlockRecAssembly_3
  CL3_Model_Inductives_BlockRecAssembly_4 CL3_Model_Inductives_BlockRecAssembly_5
  CL3_Model_Inductives_BlockRecAssembly_6 CL3_Semantics_Tower_BlockRecTower_1
  CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4
  CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6 CL3_Verify_Inductives_BlockRecRun_1
  CL3_Verify_Inductives_BlockRecRun_2 CL3_Model_Reading_Levels_1 CL3_Model_Inductives_BlockRecData_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.closed_blockRecTyAV  Model_Inductives_BlockRecData.lean:284 *)
Theorem CL_Model_closed_blockRecTyAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num).
          CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
          (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL i rs = SOME r ==>
             (!(psi:CL_Name -> num). CL_Term_Term_Closed (CL_Model_blockRecTyAV (FST mpC) envC rs psi i)))))
Proof
  rpt strip_tac >>
  `MEM r rs` by fs [oEL_EQ_EL, EL_MEM] >>
  qpat_assum `CL_RecStageG _ _ _ _ _` (mp_tac o MATCH_MP CL_recStage_facts) >>
  disch_then (qspec_then `r` mp_tac) >> impl_tac >- simp [] >>
  strip_tac >>
  qpat_assum `CL_SetTheory L` (mp_tac o MATCH_MP CL_Model_recStage_tyPis) >>
  disch_then (qspecl_then [`envC`, `mpC`] mp_tac) >> impl_tac >- simp [] >>
  disch_then (fn th => qpat_assum `CL_RecStageG _ _ _ _ _`
    (qspecl_then [`i`, `r`] mp_tac o MATCH_MP th)) >>
  impl_tac >- simp [] >>
  disch_then (qspec_then `psi` strip_assume_tac) >>
  simp [CL_Term_Term_Closed_def] >>
  qpat_assum `CL_SetTheory L` (mp_tac o MATCH_MP CL_Model_bvarsBelow_of_reading) >>
  disch_then (qspecl_then [`envC`, `psi`, `FST mpC`] mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`0`, `(FST r).type`] mp_tac) >>
  simp [CL_Expr_WScoped_of_not_hasFvar]
QED

(* Lean: ConLeche.Model.blockRecLeafAV_closed  Model_Inductives_BlockRecData.lean:305 *)
Theorem CL_Model_blockRecLeafAV_closed:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (s:(CL_Name -> num) -> num) (eqs:(CL_Name -> num) -> CL_Term_Term list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
       (!(psi:CL_Name -> num) (e:CL_Term_Term). MEM e (eqs psi) ==> CL_Term_Term_bvarsBelow (LENGTH rs) e) ==>
       (!(psi:CL_Name -> num) (i:num).
          CL_Term_Term_Closed (CL_Model_blockRecLeafAV (FST mpC) envC rs s eqs psi i)))
Proof
  rpt strip_tac >> simp [CL_Model_blockRecLeafAV_def] >>
  qspecl_then [`s psi`, `LENGTH rs`,
    `CL_Model_blockRecTyAV (FST mpC) envC rs psi`, `eqs psi`, `i`]
    mp_tac CL_Model_closed_blockRecAV >>
  impl_tac >-
   (rpt strip_tac >>
    rename1 `CL_Term_Term_Closed (CL_Model_blockRecTyAV _ _ _ _ j)` >>
    `oEL j rs = SOME (EL j rs)` by simp [oEL_THM] >>
    metis_tac [CL_Model_closed_blockRecTyAV]) >>
  metis_tac []
QED

(* Lean: ConLeche.Model.blockRecLeafAV_wd  Model_Inductives_BlockRecData.lean:315 *)
Theorem CL_Model_blockRecLeafAV_wd:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (s:(CL_Name -> num) -> num) (eqs:(CL_Name -> num) -> CL_Term_Term list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V).
          CL_Semantics_BlockRecPre L (s psi) (LENGTH rs) (CL_Model_blockRecTyAV (FST mpC) envC rs psi)
            (eqs psi)
            rho) ==>
       (!(psi:CL_Name -> num) (i:num).
          i < LENGTH rs ==>
          (!(rho:num -> 'V).
             CL_Semantics_WellDenoted L rho (CL_Model_blockRecLeafAV (FST mpC) envC rs s eqs psi i))))
Proof
  rpt strip_tac >> simp [CL_Model_blockRecLeafAV_def] >>
  qpat_assum `CL_SetTheory L` (mp_tac o MATCH_MP CL_Semantics_blockRecAV_facts) >>
  disch_then (qspecl_then [`s psi`, `LENGTH rs`,
    `CL_Model_blockRecTyAV (FST mpC) envC rs psi`, `eqs psi`, `rho`] mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qx_choose_then `a` (strip_assume_tac o CONJUNCT1)) >>
  qpat_assum `!c:num. c < LENGTH rs ==> _` (qspec_then `i` mp_tac) >> simp []
QED

Theorem blockrec_lps_at:
  CL_RecStageG CL_CheckMode_verified FF envC p rs /\ oEL i rs = SOME r ==>
  (FST r).levelParams = (if p.large then p.elim :: CL_BlockShape_lps p else CL_BlockShape_lps p)
Proof
  strip_tac >> drule_then strip_assume_tac CL_recStageG_recNames >>
  `i < LENGTH p.recs` by fs [oEL_EQ_EL] >>
  qpat_assum `!i:num. i < LENGTH p.recs ==> _` (drule_then strip_assume_tac) >>
  `MEM rc p.recs` by fs [oEL_EQ_EL, EL_MEM] >>
  fs [CL_RecPinsF_def, CL_blockRecLpsOk_def, EVERY_MEM, CL_ConstChecked_def] >>
  Cases_on `p.large` >> fs [] >> metis_tac []
QED

(* Lean: ConLeche.Model.recStage_lps  Model_Inductives_BlockRecData.lean:338 *)
Theorem CL_Model_recStage_lps:
  !(envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num).
    CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
    (!(i:num) (j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) (r':CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       oEL i rs = SOME r ==> oEL j rs = SOME r' ==> (FST r).levelParams = (FST r').levelParams)
Proof
  metis_tac [blockrec_lps_at]
QED

(* Lean: ConLeche.Model.blockRecTyAV_params_ext  Model_Inductives_BlockRecData.lean:366 *)
Theorem CL_Model_blockRecTyAV_params_ext:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num).
          CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
          (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL i rs = SOME r ==>
             (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
                (!(q:CL_Name). MEM q (FST r).levelParams ==> psi1 q = psi2 q) ==>
                (!(c':num).
                   c' < LENGTH rs ==>
                   CL_Model_blockRecTyAV (FST mpC) envC rs psi1 c' =
                     CL_Model_blockRecTyAV (FST mpC) envC rs psi2 c')))))
Proof
  rpt strip_tac >>
  `oEL c' rs = SOME (EL c' rs)` by simp [oEL_THM] >>
  `MEM (EL c' rs) rs` by simp [EL_MEM] >>
  `(FST (EL c' rs)).levelParams = (FST r).levelParams`
    by metis_tac [CL_Model_recStage_lps] >>
  qpat_assum `CL_RecStageG _ _ _ _ _` (mp_tac o MATCH_MP CL_recStage_facts) >>
  disch_then (qspec_then `EL c' rs` mp_tac) >> impl_tac >- simp [] >>
  strip_tac >>
  qpat_assum `CL_SetTheory L` (mp_tac o MATCH_MP CL_Model_recStage_tyPis) >>
  disch_then (qspecl_then [`envC`, `mpC`] mp_tac) >> impl_tac >- simp [] >>
  disch_then (fn th => qpat_assum `CL_RecStageG _ _ _ _ _`
    (qspecl_then [`c'`, `EL c' rs`] mp_tac o MATCH_MP th)) >>
  impl_tac >- simp [] >>
  disch_then (fn th =>
    STRIP_ASSUME_TAC (Q.SPEC `psi1` th) >> STRIP_ASSUME_TAC (Q.SPEC `psi2` th)) >>
  qpat_assum `CL_SetTheory L` (mp_tac o MATCH_MP CL_Model_denote_params_ext) >>
  disch_then (fn th => qpat_assum `CL_Model_EnvModel L envC (FST mpC)`
    (qspecl_then [`(FST (EL c' rs)).levelParams`, `psi1`, `psi2`] mp_tac o MATCH_MP th)) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`0`, `(FST (EL c' rs)).type`] mp_tac) >>
  simp []
QED

(* Lean: ConLeche.Model.blockRecLeafAV_par_run  Model_Inductives_BlockRecData.lean:388 *)
Theorem CL_Model_blockRecLeafAV_par_run:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (s:(CL_Name -> num) -> num) (eqs:(CL_Name -> num) -> CL_Term_Term list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
       (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL i rs = SOME r ==>
          (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
             (!(q:CL_Name). MEM q (FST r).levelParams ==> psi1 q = psi2 q) ==>
             s psi1 = s psi2 /\ eqs psi1 = eqs psi2)) ==>
       (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL i rs = SOME r ==>
          (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
             (!(q:CL_Name). MEM q (FST r).levelParams ==> psi1 q = psi2 q) ==>
             CL_Model_blockRecLeafAV (FST mpC) envC rs s eqs psi1 i =
               CL_Model_blockRecLeafAV (FST mpC) envC rs s eqs psi2 i)))
Proof
  rpt strip_tac >> simp [CL_Model_blockRecLeafAV_def] >>
  irule CL_Model_blockRecAV_congr >>
  rpt conj_tac >> rpt strip_tac >>
  metis_tac [CL_Model_blockRecTyAV_params_ext]
QED

(* Lean: ConLeche.Model.blockRecLeafOk_of  Model_Inductives_BlockRecData.lean:403 *)
Theorem CL_Model_blockRecLeafOk_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num) (s:(CL_Name -> num) -> num) (eqs:(CL_Name -> num) -> CL_Term_Term list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
       (!(psi:CL_Name -> num) (e:CL_Term_Term). MEM e (eqs psi) ==> CL_Term_Term_bvarsBelow (LENGTH rs) e) ==>
       (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL i rs = SOME r ==>
          (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
             (!(q:CL_Name). MEM q (FST r).levelParams ==> psi1 q = psi2 q) ==>
             s psi1 = s psi2 /\ eqs psi1 = eqs psi2)) ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V).
          CL_Semantics_BlockRecPre L (s psi) (LENGTH rs) (CL_Model_blockRecTyAV (FST mpC) envC rs psi)
            (eqs psi)
            rho) ==>
       CL_Model_BlockRecLeafOk L envC (FST mpC) rs s eqs)
Proof
  rpt strip_tac >> simp [CL_Model_BlockRecLeafOk_def] >>
  conj_tac >- metis_tac [CL_Model_blockRecLeafAV_closed] >>
  conj_tac >- metis_tac [CL_Model_blockRecLeafAV_par_run] >>
  metis_tac [CL_Model_blockRecLeafAV_wd]
QED
