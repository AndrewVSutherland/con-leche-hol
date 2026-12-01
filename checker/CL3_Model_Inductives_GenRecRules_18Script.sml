Theory CL3_Model_Inductives_GenRecRules_18
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Env CLT_Term_Syntax
  CLT3_Kernel_Inductives_BlockShape CL_Semantics_Kit_1 CLT_Kernel_Expr CLT_Kernel_Name
  CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_RecCheck CLT_Semantics_Interp CLT3_Kernel_FEnv
  CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead CLT_Verify_Denote CLT_Verify_Denote_VClosed
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Level CL3_Verify_Inductives_GenRecRun_1
  CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4
  CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7
  CL3_Verify_Inductives_GenRecRun_8 CL3_Model_Inductives_GenRecAssembly_1 CL3_Model_Inductives_GenRecAssembly_2
  CL3_Model_Inductives_BlockRecAssembly_1 CL3_Model_Inductives_BlockRecAssembly_2
  CL3_Model_Inductives_BlockRecAssembly_3 CL3_Model_Inductives_BlockRecAssembly_4
  CL3_Model_Inductives_BlockRecAssembly_5 CL3_Model_Inductives_BlockRecAssembly_6
  CL3_Model_Inductives_BlockRecAssembly_7 CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Verify_Inductives_BlockWF_1
  CL3_Verify_Inductives_BlockWF_2 CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4
  CL3_Verify_Level_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Kernel_Inductives_GenRec_1 CL3_Model_Inductives_BlockStageRec_1
  CL3_Model_Inductives_BlockStageRec_2 CL3_Model_Inductives_BlockStageRec_3
  CL3_Model_Inductives_BlockStageRec_4 CL3_Model_Inductives_BlockStageRec_5
  CL3_Model_Inductives_BlockStageRec_6 CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecData_18 CL3_Kernel_CheckerBase_1 CL3_Model_Inductives_GenRecRules_1
  CL3_Model_Inductives_GenRecRules_2 CL3_Model_Inductives_GenRecRules_3 CL3_Model_Inductives_GenRecRules_4
  CL3_Model_Inductives_GenRecRules_5 CL3_Model_Inductives_GenRecRules_6 CL3_Model_Inductives_GenRecRules_7
  CL3_Model_Inductives_GenRecRules_8 CL3_Model_Inductives_GenRecRules_9 CL3_Model_Inductives_GenRecRules_10
  CL3_Model_Inductives_GenRecRules_11 CL3_Model_Inductives_GenRecRules_12 CL3_Model_Inductives_GenRecRules_13
  CL3_Model_Inductives_GenRecRules_14 CL3_Model_Inductives_GenRecRules_15 CL3_Model_Inductives_GenRecRules_16
  CL3_Model_Inductives_GenRecRules_17
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem callee_bareF_ok[local]:
  !xs p m fe. CL_FEnv_ok fe ==> CL_FEnv_ok (CL_consBlockRecsBareF p m xs fe)
Proof
  Induct >- simp [CL_consBlockRecsBareF_def] >>
  gen_tac >> Cases_on `h` >> simp [CL_consBlockRecsBareF_def, CL_FEnv_ok_push]
QED

Theorem callee_find_mem[local]:
  !xs q x. FIND q xs = SOME x ==> MEM x xs
Proof
  Induct >> simp [FIND_thm] >> rpt gen_tac >> IF_CASES_TAC >> simp [] >> metis_tac []
QED

Theorem callee_oEL_map[local]:
  oEL i (MAP f xs) = OPTION_MAP f (oEL i xs)
Proof
  simp [oEL_THM, EL_MAP] >> rw [] >> simp [EL_MAP]
QED

(* Lean: ConLeche.Model.genHcallee  Model_Inductives_GenRecRules.lean:1114 *)
Theorem CL_Model_genHcallee:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (fe1:CL_FEnv).
       CL_FEnv_ok fe1 ==>
       (!(env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
          (!(R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
             CL_GenRecRun CL_CheckMode_verified FF fe1 env1 (CL_mkFEnv envC) pp nb pos block out (FST R)
               (FST (SND R))
               (FST (SND (SND R)))
               (FST (SND (SND (SND R))))
               (FST (SND (SND (SND (SND R)))))
               (FST (SND (SND (SND (SND (SND R))))))
               (FST (SND (SND (SND (SND (SND (SND R)))))))
               (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
               (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
               (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
               (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
               (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
             CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
             ALL_DISTINCT
               (MAP
                  (\(x:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))). (FST x).name)
                  (CL_tgtRs out)) ==>
             (!(s:(CL_Name -> num) -> num) (eqs:(CL_Name -> num) -> CL_Term_Term list) (Rr:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                oEL j (CL_tgtRs out) = SOME r ==>
                (!(psi:CL_Name -> num) (q:num).
                   CL_Term_Term_Closed (CL_Model_blockRecLeafAV (FST mpC) envC (CL_tgtRs out) s eqs psi q)) ==>
                (!(psi:CL_Name -> num) (rho:num -> 'V) (a:num -> 'V).
                   (!(c':num).
                      c' < LENGTH (CL_tgtRs out) ==>
                      CL_Semantics_interp L rho
                        (CL_Model_blockRecLeafAV (FST mpC) envC (CL_tgtRs out) s eqs psi c') =
                        a c') ==>
                   (!(t:num) (rn:CL_Name).
                      CL_classRecOf (FST (SND R)).recCls
                        (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
                        t =
                        SOME rn ==>
                      CL_Model_genRecIdx (FST (SND R)) t < LENGTH (CL_tgtRs out) /\
                      (?(L0:CL_Term_Term).
                         CL_Verify_denote (CL_Model_blockRecAcv (FST mpC) envC (CL_tgtRs out) s eqs)
                           (CL_consBlockRecsR Rr pp 0 (CL_tgtRs out) envC)
                           psi
                           0
                           (CL_Expr_const rn (MAP CL_Level_param (FST r).levelParams)) =
                           SOME L0 /\
                         (!(rho':num -> 'V).
                            CL_Semantics_interp L rho' L0 = a (CL_Model_genRecIdx (FST (SND R)) t)))))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >> PairCases_on `R` >> gvs [] >>
  rename1 `CL_classRecOf rd.recCls cvs t = SOME rn` >>
  qpat_x_assum `CL_classRecOf _ _ _ = _` mp_tac >>
  ONCE_REWRITE_TAC [CL_classRecOf_def] >>
  Cases_on `FIND (\i. CL_List_getD rd.recCls i 0 = t) (COUNT_LIST (LENGTH cvs))` >>
  simp [OPTION_MAP_DEF] >> disch_tac >>
  rename1 `FIND _ _ = SOME k` >>
  `k < LENGTH cvs` by (drule callee_find_mem >> simp [MEM_COUNT_LIST]) >>
  qpat_x_assum `CL_GenRecRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_GenRecRun_def]) >>
  `CL_FEnv_ok (CL_mkFEnv envC)` by simp [CL_FEnv_ok_mkFEnv] >>
  rename1 `CL_classFeR pp ms cvs rd.recCls (CL_mkFEnv envC)` >>
  `CL_FEnv_ok (CL_classFeR pp ms cvs rd.recCls (CL_mkFEnv envC))`
    by simp [CL_classFeR_def, callee_bareF_ok] >>
  drule_all_then strip_assume_tac CL_classRecTysOk_run >>
  drule_all_then strip_assume_tac CL_classRecsRulesOk_run >>
  `LENGTH cvs <= LENGTH rd.recCls` by
    (CCONTR_TAC >> fs [NOT_LESS_EQUAL] >>
     `oEL (LENGTH rd.recCls) pp.recs = SOME (EL (LENGTH rd.recCls) pp.recs)`
       by simp [oEL_THM] >>
     qpat_x_assum `!i rc. oEL i pp.recs = _ ==> _` drule >> simp [oEL_THM]) >>
  `LENGTH (CL_tgtRs out) = LENGTH cvs` by simp [CL_tgtRs_def, MIN_EQ_LE] >>
  `CL_Model_genRecIdx rd t = k` by
    (simp [CL_Model_genRecIdx_def] >>
     drule_all_then assume_tac CL_Model_findQ_range_extend >> simp [CL_Option_getD_def]) >>
  conj_tac >- simp [] >>
  `k < LENGTH rd.recCls` by (fs [] >> decide_tac) >>
  `oEL k cvs = SOME (EL k cvs)` by simp [oEL_THM] >>
  `oEL k rd.recCls = SOME (EL k rd.recCls)` by simp [oEL_THM] >>
  qpat_x_assum `!i cvG c. _ ==> _ ==> _` (drule_then (drule_then strip_assume_tac)) >>
  qpat_x_assum `oEL k out = SOME _` (assume_tac o AP_TERM ``OPTION_MAP
    (\(x:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
      (FST x,SND (SND x),(FST (SND x)).nIdx,(FST (SND x)).ctors))``) >>
  pop_assum (assume_tac o SIMP_RULE (srw_ss()) [] o
    REWRITE_RULE [GSYM callee_oEL_map, GSYM CL_tgtRs_def, OPTION_MAP_DEF]) >>
  drule_then strip_assume_tac CL_recStage_cvFacts >>
  qpat_assum `oEL k (CL_tgtRs out) = SOME _` (fn hk =>
    qpat_assum `ALL_DISTINCT _` (fn hnd =>
      qpat_assum `!rr. MEM rr (CL_tgtRs out) ==> _` (fn hf =>
        let
          val find_at = Q.SPECL [`Rr`, `pp`, `0`, `CL_tgtRs out`, `envC`]
            CL_Model_findQ_consBlockRecsR_at
          val rk = rand (rhs (concl hk))
          val find_k = SPEC rk (Q.SPEC `k` (MP (MP find_at hnd) hf))
        in assume_tac (SIMP_RULE (srw_ss()) [] (MP find_k hk)) end))) >>
  qpat_assum `oEL k (CL_tgtRs out) = SOME _` (fn hk =>
    qpat_assum `oEL j (CL_tgtRs out) = SOME r` (fn hj =>
      drule_then (fn th => assume_tac (SIMP_RULE (srw_ss()) []
        (MATCH_MP th (CONJ hk hj)))) CL_Model_recStage_lps)) >>
  `!base leaf. CL_Model_blockRecAcvOf base
      (MAP (\x. (FST x).name) (CL_tgtRs out)) leaf (EL k cvs).name = (\p. leaf p k)` by
    (rpt gen_tac >> irule CL_Model_blockRecAcvOf_at >> simp [callee_oEL_map]) >>
  `CL_List_getD cvs k CL_instInhabitedConstantVal = EL k cvs`
    by simp [CL_List_getD_def, CL_Option_getD_def] >>
  qexists_tac `CL_Model_blockRecLeafAV (FST mpC) envC (CL_tgtRs out) s eqs psi k` >>
  conj_tac
  >- simp [Once CL_Verify_denote_def, CL_ConstantInfo_toConstantVal_def,
           CL_Level_substFn_param_self, CL_Model_blockRecAcv_def] >>
  gen_tac >> irule EQ_TRANS >>
  qexists_tac `CL_Semantics_interp L rho (CL_Model_blockRecLeafAV (FST mpC) envC (CL_tgtRs out) s eqs psi k)` >>
  conj_tac
  >- (irule CL_Semantics_interp_closed >> simp [GSYM CL_Term_Term_Closed_def]) >>
  simp []
QED
