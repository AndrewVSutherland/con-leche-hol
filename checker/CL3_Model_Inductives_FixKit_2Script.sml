Theory CL3_Model_Inductives_FixKit_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Term_Syntax CLT_Kernel_Level CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CL_Verify_Denote_IndFrame_1 CLT3_Kernel_Env
  CLT_Semantics_WellDenoted CLT_Kernel_ExprOps CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core
  CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel CL_SetTheory_Derive_Univ_1 CLT_Model_Currency CLT_Verify_Shift
  CLT_Verify_Denote CLT_Verify_InferLeaves CL3_Model_Inductives_StructRecKit_1
  CL3_Model_Inductives_StructRecKit_2 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2
  CL3_Verify_Inductives_DirectInv_3 CL3_Kernel_TypeChecker_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_FixKit_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.idxOk_of  Model_Inductives_FixKit.lean:79 *)
Theorem CL_Model_idxOk_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(FF:num) (nP:num) (nIdx:num) (resSort:CL_Level) (cvTa:CL_ConstantVal).
          ~CL_Expr_hasFvar cvTa.type ==>
          CL_Expr_looseBVarsBounded 0 cvTa.type ==>
          (!(tfvs:CL_Expr list) (trest:CL_Expr).
             CL_openPisAtFvars (nP + nIdx) cvTa.type 0 = SOME (tfvs, trest) ==>
             (!(isorts:CL_Level list).
                CL_FieldSorts CL_CheckMode_verified FF env T F resSort nP (DROP nP tfvs) [] nIdx isorts ==>
                (!(ppsAll:(CL_Name -> num) -> CL_Term_Term list).
                   CL_Model_FormerData L env (FST mp) cvTa (nP + nIdx) resSort ppsAll ==>
                   (!(psi:CL_Name -> num) (rhop:num -> 'V).
                      CL_Semantics_Sat L (REVERSE (TAKE nP (ppsAll psi))) rhop ==>
                      CL_Semantics_IdxOk L (CL_Model_idxUniv psi isorts) rhop (DROP nP (ppsAll psi))))))))
Proof
  rpt strip_tac >>
  qabbrev_tac `ds = ppsAll psi` >>
  qabbrev_tac `G = REVERSE ds` >>
  qabbrev_tac `w = CL_Model_idxUniv psi isorts` >>
  qpat_x_assum `CL_Model_FormerData _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_FormerData_def]) >>
  `LENGTH ds = nP + nIdx` by
    (simp [Abbr`ds`] >> first_assum (fn th => ACCEPT_TAC (Q.SPEC `psi` th))) >>
  `LENGTH G = nP + nIdx` by asm_simp_tac (srw_ss()) [Abbr`G`] >>
  `CL_Model_Opened L env (FST mp) psi (nP + nIdx) cvTa.type tfvs trest G
      (CL_Term_Term_sort (CL_Level_eval psi resSort))` by
    (qpat_x_assum `Abbrev (G = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     qpat_x_assum `Abbrev (ds = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     irule CL_Model_opened_of_peel >> rpt conj_tac >>
     TRY (first_assum ACCEPT_TAC) >> asm_simp_tac (srw_ss()) []) >>
  `CL_Model_ClaimsAt L env (FST mp) psi FF` by
    (drule_then (qspecl_then [`env`, `mp`, `psi`, `FF`] irule) CL_Model_claimsAt_of >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `CL_Model_Opened _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_Opened_def]) >>
  qpat_x_assum `CL_FieldSorts _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [CL_FieldSorts_def, oEL_DROP]) >>
  (* Read each index binder using its checked sort. *)
  sg `!j. j < nIdx ==> !rho. CL_Semantics_Sat L (DROP (nP + nIdx - (nP + j)) G) rho ==>
          L.Mem (CL_Semantics_interp L rho (CL_List_getD G (nP + nIdx - 1 - (nP + j)) CL_Term_instInhabitedTerm))
                (CL_SetTheory_univ L w)`
  >- (rpt strip_tac >>
     qpat_x_assum `!i. i < nIdx ==> ?fv ty u. _`
       (qspec_then `j` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     `nP + j <= nP + nIdx` by decide_tac >>
     qpat_x_assum `!i x. oEL i tfvs = SOME x ==> (?ty. _) /\ _`
       (qspecl_then [`nP + j`, `fv`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     `CL_Model_CtxOk L env (FST mp) psi (nP + j) (DROP (nP + nIdx - (nP + j)) G) (CL_Expr_fvarTypeD fv)` by
       (qpat_x_assum `!i. i <= nP + nIdx ==> !x. _`
          (qspec_then `nP + j` mp_tac) >>
        impl_tac >- first_assum ACCEPT_TAC >>
        disch_then (qspec_then `CL_Expr_fvarTypeD fv` irule) >>
        asm_simp_tac (srw_ss()) []) >>
     `CL_Verify_denote (FST mp) env psi (nP + j) (CL_Expr_fvarTypeD fv) =
        SOME (CL_List_getD G (nP + nIdx - 1 - (nP + j)) CL_Term_instInhabitedTerm)` by
       (first_assum irule >> first_assum ACCEPT_TAC) >>
     `CL_Semantics_WellDenoted L rho (CL_List_getD G (nP + nIdx - 1 - (nP + j)) CL_Term_instInhabitedTerm) /\
      L.Mem (CL_Semantics_interp L rho (CL_List_getD G (nP + nIdx - 1 - (nP + j)) CL_Term_instInhabitedTerm))
            (CL_SetTheory_univ L (CL_Level_eval psi u))` by
       (drule_then (qspecl_then [`env`, `psi`, `FST mp`, `FF`,
          `nP + j`, `CL_Expr_fvarTypeD fv`, `ty`, `u`,
          `DROP (nP + nIdx - (nP + j)) G`,
          `CL_List_getD G (nP + nIdx - 1 - (nP + j)) CL_Term_instInhabitedTerm`, `rho`] mp_tac)
          CL_Model_ClaimsAt_sortRow >>
        impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
        disch_then ACCEPT_TAC) >>
     `CL_Level_eval psi u <= w` by
       (simp [Abbr`w`] >> irule CL_Model_eval_le_idxUniv >>
        qexists_tac `j` >> first_assum ACCEPT_TAC) >>
     drule_then (qspecl_then [`w`, `CL_Level_eval psi u`] mp_tac) CL_SetTheory_univ_mono >>
     impl_tac >- first_assum ACCEPT_TAC >>
     PURE_REWRITE_TAC [CL_SetTheory_Subset_def] >>
     disch_then (qspec_then `CL_Semantics_interp L rho
       (CL_List_getD G (nP + nIdx - 1 - (nP + j)) CL_Term_instInhabitedTerm)` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> disch_then ACCEPT_TAC) >>
  (* Start the index telescope at the satisfied parameter frame. *)
  `CL_Semantics_Sat L (DROP (nP + nIdx - (nP + 0)) G) rhop` by
    (simp [Abbr`G`] >>
     qspecl_then [`ds`, `nP`, `nIdx`] mp_tac CL_Model_drop_fields_eq >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `nP` mp_tac) >>
     simp [] >> disch_then (fn th => simp [th, Abbr`ds`]) >> first_assum ACCEPT_TAC) >>
  `CL_Model_fieldsFrom G (nP + nIdx) nP nIdx 0 = DROP nP ds` by
    (qpat_x_assum `Abbrev (G = _)` (SUBST1_TAC o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     irule CL_Model_fieldsFrom_eq_drop >> first_assum ACCEPT_TAC) >>
  pop_assum (fn th => PURE_REWRITE_TAC [CL_Semantics_IdxOk_def, GSYM th]) >>
  conj_tac
  >- (drule_then (qspecl_then [`w`, `G`, `nP + nIdx`, `nP`, `nIdx`, `0`, `rhop`] irule)
        CL_Model_fieldsOkB_of_frame >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (simp [] >> NO_TAC) >>
      rpt strip_tac >> first_assum irule >> FIRST [first_assum ACCEPT_TAC, simp []])
  >- (drule_then (qspecl_then [`G`, `nP + nIdx`, `nP`, `nIdx`, `w`, `0`, `rhop`] irule)
        CL_Model_fieldsBound_of_frame >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp [])
QED

(* Lean: ConLeche.Model.CtorDatumR  Model_Inductives_FixKit.lean:132 *)
(* erased: type abbreviation: unfolded at each use *)
