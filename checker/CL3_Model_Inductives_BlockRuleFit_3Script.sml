Theory CL3_Model_Inductives_BlockRuleFit_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Name CLT_Semantics_Interp CLT_Model_Env_Laws CLT_Semantics_Tower_TowerKit
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote CL3_Verify_Denote_TeleOpen_1
  CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2 CL3_Model_Inductives_FixKit_3
  CL3_Model_Inductives_FixKit_4 CL3_Model_Inductives_FixKit_5 CL3_Model_Inductives_FixKit_6
  CL3_Model_Inductives_FixKit_7 CL3_Model_Inductives_FixKit_8 CL3_Model_Inductives_FixKit_9
  CL3_Model_Inductives_FixKit_10 CL3_Model_Inductives_FixKit_11 CL3_Model_Inductives_FixKit_12
  CL3_Model_Inductives_FixKit_13 CL3_Model_Inductives_FixKit_14 CL3_Model_Inductives_FixKit_15
  CL3_Model_Inductives_FixKit_16 CL3_Model_Inductives_FixKit_17 CL3_Model_Inductives_FixKit_18
  CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5 CL3_Kernel_Inductives_FieldTele_1
  CL3_Kernel_Inductives_FieldTele_2 CL3_Kernel_Inductives_FieldTele_3 CL3_Model_IndPointKit_1
  CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2 CL3_Model_Inductives_SumKit_1
  CL3_Model_Inductives_SumKit_2 CL3_Model_Inductives_SumKit_3 CL3_Model_Inductives_SumKit_4
  CL3_Model_Inductives_SumKit_5 CL3_Model_Inductives_SumKit_6 CL3_Model_Inductives_SumKit_7
  CL3_Model_Inductives_SumKit_8 CL3_Model_Inductives_SumKit_9 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_StructEntryKit_1 CL3_Model_Inductives_StructEntryKit_2
  CL3_Model_Inductives_StructEntryKit_3 CL3_Model_Inductives_StructEntryKit_4
  CL3_Model_Inductives_StructEntryKit_5 CL3_Model_Inductives_StructEntryKit_6
  CL3_Model_Inductives_StructEntryKit_7 CL3_Model_Inductives_StructEntryKit_8
  CL3_Model_Inductives_StructEntryKit_9 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_IndTele_1 CL3_Model_IndFrame_1
  CL3_Model_IndFrame_2 CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2
  CL3_Model_Inductives_BlockRuleFit_1 CL3_Model_Inductives_BlockRuleFit_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockRuleIdxPin_run  Model_Inductives_BlockRuleFit.lean:342 *)
Theorem CL_Model_blockRuleIdxPin_run:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(lps:CL_Name list) (d:'V CL_Model_BlockData) (mm:num) (j:num) (ctor:CL_ConstantVal # num).
          oEL j (d.ctorsM mm) = SOME ctor ==>
          CL_Model_BlockCtorFacts L envC (FST mpC) d lps mm j ctor ==>
          (!(psi:CL_Name -> num) (psij:CL_Name -> num).
             (!(q:CL_Name). MEM q (FST ctor).levelParams ==> psij q = psi q) ==>
             (!(rho:num -> 'V) (ys:CL_Term_Term list) (xs:CL_Term_Term list) (ctorTy:CL_Term_Term) (restC:CL_Term_Term) (mI:num) (rP:num).
                LENGTH ys = d.nP + SND ctor ==>
                LENGTH xs = mI ==>
                rP <= mI ==>
                LENGTH (d.esF mm j psi) = mI - rP ==>
                CL_Verify_denote (FST mpC) envC psij 0 (FST ctor).type = SOME ctorTy ==>
                CL_Model_TeleFitPA L rho ctorTy ys restC ==>
                CL_Model_IotaIndexPin L rho restC d.nP mI rP xs ==>
                MAP
                  (CL_Semantics_interp L
                     (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) (DROP d.nP ys))
                        (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) (TAKE d.nP ys)) rho)))
                  (CL_List_getD (CL_Model_BlockData_Ess d mm psi) j []) =
                  MAP (CL_Semantics_interp L rho) (DROP rP xs)))))
Proof
  rpt strip_tac
  >> `CL_List_getD (CL_Model_BlockData_Ess d mm psi) j [] = d.esF mm j psi` by
       (simp [CL_Model_BlockData_Ess_def, CL_Model_BlockData_cds_def]
        >> irule CL_Model_essOfR_fixCtorDataList_getD >> metis_tac [])
  >> `CL_Semantics_consList
        (MAP (CL_Semantics_interp L rho) (DROP d.nP ys))
        (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) (TAKE d.nP ys)) rho) =
      CL_Semantics_consList (MAP (CL_Semantics_interp L rho) ys) rho` by
       (ONCE_REWRITE_TAC [GSYM CL_Semantics_consList_append]
        >> ONCE_REWRITE_TAC [GSYM MAP_APPEND]
        >> REWRITE_TAC [TAKE_DROP])
  >> asm_rewrite_tac []
  >> qpat_x_assum `CL_Model_BlockCtorFacts _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE
          [CL_Model_BlockCtorFacts_def, CL_Model_BlockCtorDataI_def, CL_Model_CtorDataI_def])
  >> `d.esF mm j psij = d.esF mm j psi` by metis_tac []
  >> `LENGTH (d.esF mm j psij) = mI - rP` by
       (qpat_x_assum `d.esF mm j psij = d.esF mm j psi` (fn th => REWRITE_TAC [th])
        >> first_assum ACCEPT_TAC)
  >> qabbrev_tac `body = CL_Model_ctorBodyAVI L envC (FST mpC)
                          (CL_Model_BlockData_memberName d mm) d.nP (SND ctor) psij
                          (d.esF mm j psij)`
  >> `ctorTy = CL_Semantics_mkPisAV (d.dsF mm j psij) body` by
       (qunabbrev_tac `body` >> metis_tac [optionTheory.SOME_11])
  >> `CL_Model_PiTeleAV (d.nP + SND ctor) ctorTy
         (REVERSE (d.dsF mm j psij)) body` by
       (mp_tac (Q.SPECL [`(d:'V CL_Model_BlockData).dsF mm j psij`, `body`] CL_Model_piTeleAV_mkPisAV)
        >> qpat_x_assum `ctorTy = _` (fn th => REWRITE_TAC [th])
        >> qpat_x_assum `!v. LENGTH (d.dsF mm j v) = _`
             (qspec_then `psij` (fn th => REWRITE_TAC [th])))
  >> `restC = CL_Term_Term_instSeq ys (LENGTH ys - 1) body` by
       (qpat_x_assum `CL_SetTheory L` (mp_tac o MATCH_MP CL_Model_teleFitPA_rest_eq)
        >> disch_then (qspecl_then [`(d:'V CL_Model_BlockData).nP + SND ctor`, `ctorTy`,
                                    `REVERSE ((d:'V CL_Model_BlockData).dsF mm j psij)`, `body`] mp_tac)
        >> impl_tac >- first_assum ACCEPT_TAC
        >> disch_then (qspecl_then [`ys`, `rho`, `restC`] mp_tac)
        >> simp [])
  >> qpat_x_assum `CL_Model_IotaIndexPin _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_Model_IotaIndexPin_def])
  >> simp [LIST_EQ_REWRITE, LENGTH_DROP]
  >> rpt strip_tac
  >> `x < mI - rP /\ rP + x < LENGTH xs` by decide_tac
  >> `LENGTH cargsa = d.nP + (mI - rP)` by decide_tac
  >> qabbrev_tac `pars = CL_Model_paramBvars d.nP (SND ctor)`
  >> `LENGTH pars = d.nP` by simp [Abbr `pars`, CL_Model_paramBvars_def, LENGTH_COUNT_LIST]
  >> `CL_Term_Term_mkAppN Ha cargsa =
      CL_Term_Term_mkAppN
        (CL_Term_Term_instSeq ys (LENGTH ys - 1)
           (FST mpC (CL_Model_BlockData_memberName d mm) psij))
        (MAP (\t. CL_Term_Term_instSeq ys (LENGTH ys - 1) t) (pars ++ d.esF mm j psij))` by
       (qpat_x_assum `restC = CL_Term_Term_mkAppN Ha cargsa` (SUBST1_TAC o SYM)
        >> qpat_x_assum `restC = CL_Term_Term_instSeq _ _ _` SUBST1_TAC
        >> simp [Abbr `body`, CL_Model_ctorBodyAVI_def, CL_Model_instSeqAV_mkAppN, Abbr `pars`])
  >> `cargsa = MAP (\t. CL_Term_Term_instSeq ys (LENGTH ys - 1) t) (pars ++ d.esF mm j psij)` by
       (drule CL_Term_Term_mkAppN_inj >> simp [LENGTH_APPEND])
  >> `x < LENGTH (d.esF mm j psij) /\
      d.nP + x < LENGTH cargsa /\
      d.nP + x < LENGTH (pars ++ d.esF mm j psij)` by
       (simp [LENGTH_APPEND] >> decide_tac)
  >> `EL (d.nP + x) cargsa =
      CL_Term_Term_instSeq ys (LENGTH ys - 1) (EL x (d.esF mm j psij))` by
       (pop_assum strip_assume_tac
        >> PURE_ONCE_ASM_REWRITE_TAC [] >> simp [EL_MAP, EL_APPEND2])
  >> qpat_x_assum `!i. i < mI - rP ==> _` (qspec_then `x` mp_tac)
  >> qpat_x_assum `CL_SetTheory L`
       (qspecl_then [`ys`, `EL x ((d:'V CL_Model_BlockData).esF mm j psi)`, `rho`] mp_tac
        o MATCH_MP CL_Model_interp_instSeq)
  >> simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def, EL_MAP, EL_DROP,
           ADD_COMM, CL_Model_chain_def, CL_Model_consN_eq_consList]
QED
