Theory CL3_Model_Inductives_BlockDeclRun_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Prelude CLT_Term_Syntax
  CLT_Verify_Denote_VClosed CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_Env CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT3_Kernel_Inductives_BlockShape CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11 CL3_Model_Inductives_BlockRecPreRun_12
  CL3_Model_Inductives_BlockRecPreRun_13 CL3_Model_Inductives_BlockRecPreRun_14
  CL3_Model_Inductives_BlockRecPreRun_15 CL3_Model_Inductives_BlockRecPreRun_16
  CL3_Model_Inductives_BlockRecPreRun_17 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2
  CL3_Verify_Inductives_RecStage_3 CL3_Model_Inductives_BlockRuleParams_1
  CL3_Model_Inductives_BlockRuleParams_2 CL3_Model_Inductives_BlockDeclRun_1
  CL3_Model_Inductives_BlockDeclRun_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem blockRecNCt_row[local]:
  CL_RecStageG CL_CheckMode_verified FF envC pp rs ==>
  c < LENGTH rs ==> j < CL_Model_blockRecNCt rs c ==>
  ?r ctor rhs. oEL c rs = SOME r /\
               oEL j (SND (SND (SND r))) = SOME ctor /\
               oEL j (FST (SND r)) = SOME rhs
Proof
  strip_tac >> strip_tac >> strip_tac >>
  `oEL c rs = SOME (EL c rs)` by simp [oEL_THM] >>
  `LENGTH (FST (SND (EL c rs))) = LENGTH (SND (SND (SND (EL c rs))))` by
    metis_tac [CL_Model_recStage_rulesLen] >>
  `j < LENGTH (SND (SND (SND (EL c rs))))` by
    fs [CL_Model_blockRecNCt_def, CL_List_getD_def, CL_Option_getD_def] >>
  qexists_tac `EL c rs` >> simp [oEL_THM]
QED

(* Lean: ConLeche.Model.blockRecEqs_below_rows  Model_Inductives_BlockDeclRun.lean:148 *)
Theorem CL_Model_blockRecEqs_below_rows:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (pp:CL_BlockShape) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(FF:num) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list).
          CL_RecStageG CL_CheckMode_verified FF envC pp rs ==>
          (!(fdoms0:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (es0:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (ihs:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (mk0:(CL_Name -> num) -> num -> num -> CL_Term_Term) (Rb0:(CL_Name -> num) -> num -> num -> CL_Term_Term).
             (!(psi:CL_Name -> num) (c:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                oEL c rs = SOME r ==>
                (!(j:num) (ctor:CL_ConstantVal # num) (rhs:CL_Expr).
                   oEL j (SND (SND (SND r))) = SOME ctor ==>
                   oEL j (FST (SND r)) = SOME rhs ==>
                   CL_Semantics_DomsBelow (CL_BlockShape_rulePrefixAt pp c) (fdoms0 psi c j) /\
                   (!(e:CL_Term_Term).
                      MEM e (es0 psi c j) ==>
                      CL_Term_Term_bvarsBelow (CL_BlockShape_rulePrefixAt pp c + LENGTH (fdoms0 psi c j)) e) /\
                   CL_Term_Term_bvarsBelow (CL_BlockShape_rulePrefixAt pp c + LENGTH (fdoms0 psi c j))
                     (mk0 psi c j) /\
                   (!(v:CL_Term_Term).
                      MEM v (ihs psi c j) ==>
                      CL_Term_Term_bvarsBelow
                        (LENGTH rs + CL_BlockShape_rulePrefixAt pp c + LENGTH (fdoms0 psi c j))
                        v) /\
                   CL_Term_Term_bvarsBelow
                     (CL_BlockShape_rulePrefixAt pp c + LENGTH (fdoms0 psi c j) + LENGTH (ihs psi c j))
                     (Rb0 psi c j))) ==>
             (!(psi:CL_Name -> num) (e:CL_Term_Term).
                MEM e
                  (CL_Model_blockRecEqs (CL_Model_blockRecNCt rs) rs
                     (\(psi':CL_Name -> num). CL_Model_blockRulePdomsAV (FST mpC) envC pp rs psi')
                     fdoms0
                     es0
                     ihs
                     mk0
                     Rb0
                     psi) ==>
                CL_Term_Term_bvarsBelow (LENGTH rs) e))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `!c. c < LENGTH rs ==> CL_Semantics_DomsBelow 0
      (CL_Model_blockRulePdomsAV (FST mpC) envC pp rs psi c)` by
    (rpt strip_tac >> irule CL_Model_domsBelow_of_getD >> simp [] >>
     `oEL c rs = SOME (EL c rs)` by simp [oEL_THM] >>
     rpt strip_tac >>
     mp_tac (Q.SPECL [`envC`, `pp`, `rs`, `FF`, `mpC`]
               (UNDISCH (Q.SPEC `L` CL_Model_blockRulePdomsAV_bounded))) >>
     asm_simp_tac bool_ss [] >>
     disch_then (qspecl_then [`c`, `EL c rs`] mp_tac) >>
     asm_simp_tac bool_ss [] >> disch_then (qspecl_then [`psi`, `q`] mp_tac) >>
     asm_simp_tac bool_ss []) >>
  `!c j. c < LENGTH rs ==> j < CL_Model_blockRecNCt rs c ==>
    CL_Semantics_DomsBelow (LENGTH (CL_Model_blockRulePdomsAV (FST mpC) envC pp rs psi c)) (fdoms0 psi c j) /\
    (!x. MEM x (es0 psi c j) ==> CL_Term_Term_bvarsBelow
       (LENGTH (CL_Model_blockRulePdomsAV (FST mpC) envC pp rs psi c) + LENGTH (fdoms0 psi c j)) x) /\
    CL_Term_Term_bvarsBelow
       (LENGTH (CL_Model_blockRulePdomsAV (FST mpC) envC pp rs psi c) + LENGTH (fdoms0 psi c j)) (mk0 psi c j) /\
    (!x. MEM x (ihs psi c j) ==> CL_Term_Term_bvarsBelow
       (LENGTH rs + LENGTH (CL_Model_blockRulePdomsAV (FST mpC) envC pp rs psi c) + LENGTH (fdoms0 psi c j)) x) /\
    CL_Term_Term_bvarsBelow
       (LENGTH (CL_Model_blockRulePdomsAV (FST mpC) envC pp rs psi c) + LENGTH (fdoms0 psi c j) + LENGTH (ihs psi c j)) (Rb0 psi c j)` by
    (rpt (gen_tac ORELSE disch_tac) >>
     drule_all blockRecNCt_row >> strip_tac >>
     mp_tac (Q.SPECL [`envC`, `mpC`]
               (UNDISCH (Q.SPEC `L` CL_Model_blockRulePdomsAV_length))) >>
     asm_simp_tac bool_ss [] >>
     disch_then (qspecl_then [`pp`, `rs`, `FF`] mp_tac) >>
     asm_simp_tac bool_ss [] >>
     disch_then (qspecl_then [`c`, `r`] mp_tac) >>
     asm_simp_tac bool_ss [] >> disch_then (qspec_then `psi` SUBST1_TAC) >>
     qpat_x_assum `!psi c r. _` (qspecl_then [`psi`, `c`, `r`] mp_tac) >>
     asm_simp_tac bool_ss [] >>
     disch_then (qspecl_then [`j`, `ctor`, `rhs`] mp_tac) >>
     asm_simp_tac bool_ss []) >>
  qspecl_then [`LENGTH rs`, `CL_Model_blockRecNCt rs`,
               `CL_Model_blockRulePdomsAV (FST mpC) envC pp rs psi`,
               `fdoms0 psi`, `es0 psi`, `ihs psi`, `mk0 psi`, `Rb0 psi`] mp_tac
    CL_Model_bvarsBelow_blockIotaEqsAV >>
  fs [CL_Model_blockRecEqs_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.blockRecEqs_params_rows  Model_Inductives_BlockDeclRun.lean:203 *)
Theorem CL_Model_blockRecEqs_params_rows:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (pp:CL_BlockShape) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(FF:num) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list).
          CL_RecStageG CL_CheckMode_verified FF envC pp rs ==>
          (!(fdoms0:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (es0:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (ihs:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (mk0:(CL_Name -> num) -> num -> num -> CL_Term_Term) (Rb0:(CL_Name -> num) -> num -> num -> CL_Term_Term).
             (!(c:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                oEL c rs = SOME r ==>
                (!(j:num) (ctor:CL_ConstantVal # num) (rhs:CL_Expr).
                   oEL j (SND (SND (SND r))) = SOME ctor ==>
                   oEL j (FST (SND r)) = SOME rhs ==>
                   (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
                      (!(q:CL_Name). MEM q (FST r).levelParams ==> psi1 q = psi2 q) ==>
                      fdoms0 psi1 c j = fdoms0 psi2 c j /\
                      es0 psi1 c j = es0 psi2 c j /\
                      ihs psi1 c j = ihs psi2 c j /\
                      mk0 psi1 c j = mk0 psi2 c j /\
                      Rb0 psi1 c j = Rb0 psi2 c j))) ==>
             (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                oEL i rs = SOME r ==>
                (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
                   (!(q:CL_Name). MEM q (FST r).levelParams ==> psi1 q = psi2 q) ==>
                   CL_Model_blockRecEqs (CL_Model_blockRecNCt rs) rs
                     (\(psi':CL_Name -> num). CL_Model_blockRulePdomsAV (FST mpC) envC pp rs psi')
                     fdoms0
                     es0
                     ihs
                     mk0
                     Rb0
                     psi1 =
                     CL_Model_blockRecEqs (CL_Model_blockRecNCt rs) rs
                       (\(psi':CL_Name -> num). CL_Model_blockRulePdomsAV (FST mpC) envC pp rs psi')
                       fdoms0
                       es0
                       ihs
                       mk0
                       Rb0
                       psi2)))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  simp [CL_Model_blockRecEqs_def] >>
  qspecl_then [`LENGTH rs`, `CL_Model_blockRecNCt rs`,
               `CL_Model_blockRulePdomsAV (FST mpC) envC pp rs psi1`,
               `CL_Model_blockRulePdomsAV (FST mpC) envC pp rs psi2`,
               `fdoms0 psi1`, `fdoms0 psi2`, `es0 psi1`, `es0 psi2`,
               `ihs psi1`, `ihs psi2`, `mk0 psi1`, `mk0 psi2`, `Rb0 psi1`, `Rb0 psi2`]
    mp_tac CL_Model_blockIotaEqsAV_congr >>
  impl_tac
  >- (mp_tac (Q.SPECL [`envC`, `pp`, `rs`, `FF`, `mpC`]
               (UNDISCH (Q.SPEC `L` CL_Model_blockRulePdomsAV_params))) >>
      asm_simp_tac bool_ss [] >>
      disch_then (qspecl_then [`i`, `r`] mp_tac) >>
      asm_simp_tac bool_ss [] >>
      disch_then (qspecl_then [`psi1`, `psi2`] mp_tac) >>
      asm_simp_tac bool_ss []) >>
  impl_tac >| [ALL_TAC, simp []] >>
  rpt (gen_tac ORELSE disch_tac) >>
  drule_all blockRecNCt_row >>
  disch_then (qx_choose_then `r'` (qx_choose_then `ctor` (qx_choose_then `rhs` strip_assume_tac))) >>
  `(FST r').levelParams = (FST r).levelParams` by metis_tac [CL_Model_recStage_lps] >>
  qpat_x_assum `!c r. _` (qspecl_then [`c`, `r'`] mp_tac) >>
  asm_simp_tac bool_ss [] >>
  disch_then (qspecl_then [`j`, `ctor`, `rhs`] mp_tac) >>
  asm_simp_tac bool_ss [] >> disch_then (qspecl_then [`psi1`, `psi2`] mp_tac) >>
  asm_simp_tac bool_ss []
QED
