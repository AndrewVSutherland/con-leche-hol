Theory CL3_Model_Inductives_BlockData_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CL_Model_OpenedCtx_1 CLT_Term_Syntax CLT_Kernel_CoreDefs CLT_Kernel_Expr
  CLT_Kernel_Name CLT3_Kernel_Inductives_StructParts CLT3_Kernel_Env CLT_Kernel_ExprOps CLT_SetTheory_Core
  CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel CLT_Kernel_Level CLT_Verify_Denote CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
  CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17
  CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Model_Inductives_SumKit_1
  CL3_Model_Inductives_SumKit_2 CL3_Model_Inductives_SumKit_3 CL3_Model_Inductives_SumKit_4
  CL3_Model_Inductives_SumKit_5 CL3_Model_Inductives_SumKit_6 CL3_Model_Inductives_SumKit_7
  CL3_Model_Inductives_SumKit_8 CL3_Model_Inductives_SumKit_9 CL3_Verify_Inductives_DirectInv_1
  CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Kernel_CheckerBase_1
  CL3_Kernel_Inductives_StructInstall_1 CL3_Model_Inductives_BlockData_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockCtorData_of  Model_Inductives_BlockData.lean:166 *)
Theorem CL_Model_blockCtorData_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(FF:num) (TT:CL_Name) (lps:CL_Name list) (nP:num) (nF:num) (nIdx:num) (resSort:CL_Level) (isProp:bool) (large:bool) (cvC:CL_ConstantVal) (cvS:CL_ConstantVal) (cvTa:CL_ConstantVal) (cvCa:CL_ConstantVal) (env1:CL_Env) (caps:CL_IndCaps) (sorts:CL_Level list).
          CL_SumCtorRun CL_CheckMode_verified FF env1 env TT lps nP nIdx resSort isProp large cvC nF cvTa
            cvCa
            sorts ==>
          CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvS caps) ==>
          cvS.levelParams = lps ==>
          (?(idxArgs:CL_Expr list) (ds:(CL_Name -> num) -> CL_Term_Term list) (Es:(CL_Name -> num) -> CL_Term_Term list) (srcs:num option list) (fvsP:CL_Expr list) (xFvs:CL_Expr list) (xrest:CL_Expr).
             CL_Model_BlockCtorDataI L env (FST mp) TT lps cvCa nP nF nIdx resSort isProp large idxArgs ds
               Es
               srcs
               fvsP
               xFvs
               xrest)))
Proof
  rpt strip_tac >>
  qpat_assum `CL_SetTheory L` (fn hL =>
    qpat_assum `CL_Model_EnvModel _ _ _` (fn hm =>
      qpat_assum `CL_Model_EnvModelM _ _ _ _` (fn hM =>
        qpat_assum `CL_SumCtorRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` (fn hc =>
          qpat_assum `CL_Env_findQ env TT = SOME _` (fn hf =>
            qpat_assum `cvS.levelParams = lps` (fn hp =>
              let
                val th = Q.SPECL [`env`, `mp`] (MATCH_MP CL_Model_sumCtorData_of hL)
                val th = Q.SPECL
                  [`FF`, `TT`, `lps`, `nP`, `nF`, `nIdx`, `resSort`, `isProp`, `large`,
                   `cvC`, `cvS`, `cvTa`, `cvCa`, `env1`, `caps`, `sorts`] (MP th (CONJ hm hM))
              in mp_tac (MP (MP (MP th hc) hf) hp) end)))))) >>
  disch_then (Q.X_CHOOSE_THEN `idxArgs` (Q.X_CHOOSE_THEN `ds`
    (Q.X_CHOOSE_THEN `Es` (Q.X_CHOOSE_THEN `srcs`
      (CONJUNCTS_THEN2 assume_tac
        (CONJUNCTS_THEN2 (Q.X_CHOOSE_THEN `fvsP` (Q.X_CHOOSE_THEN `crest`
          (Q.X_CHOOSE_THEN `xFvs` (Q.X_CHOOSE_THEN `xrest` strip_assume_tac))))
          assume_tac)))))) >>
  drule CL_direct_sum_ctor_typeWF >> strip_tac >>
  qpat_assum `CL_openPisAtFvars nP _ 0 = SOME (fvsP,crest)`
    (strip_assume_tac o REWRITE_RULE [ADD_CLAUSES] o MATCH_MP CL_Model_opening_vars_at) >>
  qpat_assum `CL_openPisAtFvars nF crest nP = SOME (xFvs,xrest)`
    (strip_assume_tac o MATCH_MP CL_Model_opening_vars_at) >>
  `CL_openPisAtFvars (nP + nF) cvCa.type 0 = SOME (fvsP ++ xFvs,xrest)` by
    (irule CL_Model_openPisAtFvars_add >> simp [] >> qexists_tac `crest` >> simp []) >>
  qexistsl_tac [`idxArgs`, `ds`, `Es`, `srcs`, `fvsP`, `xFvs`, `xrest`] >>
  pure_rewrite_tac [CL_Model_BlockCtorDataI_def] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (qexists_tac `crest` >> conj_tac >> first_assum ACCEPT_TAC)
  >- ((* Read the fields through the combined opening and reverse the domain index. *)
      rpt strip_tac >>
     qpat_assum `CL_Model_CtorDataI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (fn th =>
         let val parts = CONJUNCTS (REWRITE_RULE [CL_Model_CtorDataI_def] th)
         in MAP_EVERY assume_tac [List.nth (parts,1),List.nth (parts,2)] end) >>
     `!rho. CL_Semantics_WellDenoted L rho
       (CL_Semantics_mkPisAV (ds psi)
          (CL_Model_ctorBodyAVI L env (FST mp) TT nP nF psi (Es psi)))` by
       (gen_tac >> irule CL_Model_CtorDataI_okTyV >> simp [] >> metis_tac []) >>
     `CL_Model_Opened L env (FST mp) psi (nP+nF) cvCa.type (fvsP++xFvs) xrest
       (REVERSE (ds psi)) (CL_Model_ctorBodyAVI L env (FST mp) TT nP nF psi (Es psi))` by
       (irule CL_Model_opened_of_peel >> simp []) >>
     `i < nF` by fs [oEL_EQ_EL] >>
     `oEL (nP+i) (fvsP++xFvs) = SOME x` by
       (`~(nP+i < nP) /\ nP+i < nP+nF` by decide_tac >>
        fs [oEL_EQ_EL, EL_APPEND_EQN]) >>
     `nP+i < nP+nF` by decide_tac >>
     `oEL (nP+i) (ds psi) = SOME (CL_List_getD (ds psi) (nP+i) CL_Term_instInhabitedTerm)` by
       simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM] >>
     `CL_List_getD (REVERSE (ds psi)) (nP+nF-1-(nP+i)) CL_Term_instInhabitedTerm =
        CL_List_getD (ds psi) (nP+i) CL_Term_instInhabitedTerm` by
       (irule CL_Model_getD_reverse_of_peel >> simp []) >>
     qpat_x_assum `CL_Model_Opened _ _ _ _ _ _ _ _ _ _`
       (fn th => qspecl_then [`nP+i`, `x`] mp_tac
         (List.nth (CONJUNCTS (REWRITE_RULE [CL_Model_Opened_def] th),2))) >>
     simp []) >>
  (* The constructor run fixes the opened tail; dropping parameters fixes its indices. *)
  qpat_x_assum `CL_SumCtorRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_SumCtorRun_def]) >>
  qsuff_tac `?ys. xrest = CL_Expr_mkAppN (CL_Expr_const TT (MAP CL_Level_param lps)) (fvsP ++ ys)`
     >- (strip_tac >>
         `idxArgs = ys` by
           (qpat_x_assum `idxArgs = DROP _ _` mp_tac >>
            simp [CL_Expr_getAppArgs_mkAppN, CL_Expr_getAppArgs_def, DROP_APPEND2]) >>
         metis_tac []) >>
     metis_tac [optionTheory.SOME_11, pairTheory.PAIR_EQ]
QED
