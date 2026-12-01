Theory CL3_Model_Inductives_SumKit_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CL_Semantics_Tower_TowerKit_1 CL_Model_OpenedCtx_1 CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CL_Semantics_Sat_1
  CLT_Semantics_WellDenoted CLT_Semantics_Tower_TowerKit CLT_Kernel_Level CLT_Semantics_Sat CLT_Kernel_Env
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_SetModel_TupleTower CLT_Model_Currency
  CLT_SetTheory_Derive_TypeU CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_SetModel_TaggedSum_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_SetModel_TupleTower_1
  CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5
  CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9
  CL3_Model_IndTele_1 CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2
  CL3_Model_Inductives_SumKit_1 CL3_Model_Inductives_SumKit_2 CL3_Model_Inductives_SumKit_3
  CL3_Model_Inductives_SumKit_4 CL3_Model_Inductives_SumKit_5 CL3_Model_Inductives_SumKit_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.ctorWalksGen  Model_Inductives_SumKit.lean:915 *)
Theorem CL_Model_ctorWalksGen:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(TT:CL_Name) (lps:CL_Name list) (cvT:CL_ConstantVal) (cvC:CL_ConstantVal) (nP:num) (nF:num) (nIdx:num) (j:num) (resSort:CL_Level) (isProp:bool) (large:bool) (idxArgs:CL_Expr list) (ppsAll:(CL_Name -> num) -> CL_Term_Term list) (ds:(CL_Name -> num) -> CL_Term_Term list) (Es:(CL_Name -> num) -> CL_Term_Term list) (srcs:num option list) (Fss:(CL_Name -> num) -> CL_Term_Term list list) (Ess:(CL_Name -> num) -> CL_Term_Term list list).
          CL_Model_FormerData L env m cvT (nP + nIdx) resSort ppsAll ==>
          CL_Model_CtorDataI L env m TT lps cvC nP nF nIdx resSort isProp large idxArgs ds Es srcs ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             CL_Semantics_Sat L (REVERSE (TAKE nP (ppsAll psi))) rho ==>
             (!(bs:'V list).
                CL_Semantics_SpineFit L rho (DROP nP (ds psi)) bs ==>
                CL_Semantics_interp L (CL_Semantics_consList bs rho)
                  (CL_Model_ctorBodyAVI L env m TT nP nF psi (Es psi)) =
                  CL_SetTheory_Tower_sumSet L (CL_Level_eval psi resSort)
                    (CL_Semantics_sumFibre L (CL_Level_eval psi resSort)
                       (CL_Semantics_consList (CL_Semantics_idxValsAt L rho (Es psi) bs) rho)
                       (CL_Semantics_rChains nIdx nIdx (Fss psi) (Ess psi))))) ==>
          (!(psi:CL_Name -> num). oEL j (Fss psi) = SOME (DROP nP (ds psi))) ==>
          (!(psi:CL_Name -> num). oEL j (Ess psi) = SOME (Es psi)) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             CL_Semantics_Sat L (REVERSE (TAKE nP (ppsAll psi))) rho <=>
               CL_Semantics_Sat L (REVERSE (TAKE nP (ds psi))) rho) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             CL_Semantics_Sat L (REVERSE (TAKE nP (ds psi))) rho ==>
             CL_Semantics_SumFieldsOkB L (CL_Level_eval psi resSort) rho (Fss psi)) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             CL_Semantics_Sat L (REVERSE (TAKE nP (ds psi))) rho ==>
             (!(bs:'V list).
                CL_Semantics_SpineFit L rho (DROP nP (ds psi)) bs ==>
                CL_Semantics_SpineFit L rho (DROP nP (ppsAll psi))
                  (CL_Semantics_idxValsAt L rho (Es psi) bs))) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             CL_Semantics_MkPreS L (CL_Level_eval psi resSort) j rho (DROP nP (ds psi))
               (CL_Semantics_uChains (Fss psi))
               (CL_Model_ctorBodyAVI L env m TT nP nF psi (Es psi))
               (TAKE nP (ds psi)))))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Model_CtorDataI _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_CtorDataI_def]) >>
  `LENGTH (ds psi) = nP + nF` by simp [] >>
  `LENGTH (Es psi) = nIdx` by simp [] >>
  `nP <= LENGTH (ds psi)` by simp [] >>
  `LENGTH (TAKE nP (ds psi)) = nP` by simp [LENGTH_TAKE] >>
  `LENGTH (REVERSE (TAKE nP (ds psi))) = nP` by simp [] >>
  (* Grade the constructor telescope, then restrict the frame to parameters. *)
  `CL_Model_PiTeleAV (nP + nF)
     (CL_Semantics_mkPisAV (ds psi) (CL_Model_ctorBodyAVI L env m TT nP nF psi (Es psi)))
     (REVERSE (ds psi)) (CL_Model_ctorBodyAVI L env m TT nP nF psi (Es psi))` by (
    irule CL_Model_piTeleAV_of_stripPisAV >>
    qspecl_then [`ds psi`, `CL_Model_ctorBodyAVI L env m TT nP nF psi (Es psi)`]
      mp_tac CL_Model_stripPisAV_mkPisAV >> simp []) >>
  `!i r. i < nP + nF ==> CL_Semantics_Sat L (DROP (nP + nF - i) (REVERSE (ds psi))) r ==>
     CL_Model_WellDenotedTy L r (CL_List_getD (REVERSE (ds psi)) (nP + nF - 1 - i) CL_Term_instInhabitedTerm)` by (
    drule CL_Model_piTeleAV_graded >>
    disch_then (drule_then (qspec_then `[]` mp_tac)) >>
    impl_tac >- (qpat_x_assum `!p r. CL_Model_WellDenotedTy _ _ _`
      (qspec_then `psi` mp_tac) >> simp [CL_Model_WellDenotedTy_def]) >> simp []) >>
  `!i r. i < nP ==> CL_Semantics_Sat L (DROP (nP - i) (REVERSE (TAKE nP (ds psi)))) r ==>
     CL_Model_WellDenotedTy L r (CL_List_getD (REVERSE (TAKE nP (ds psi))) (nP - 1 - i) CL_Term_instInhabitedTerm)` by (
    rpt strip_tac >>
    `i <= nP /\ i < nP + nF` by decide_tac >>
    `CL_List_getD (REVERSE (ds psi)) (nP + nF - 1 - i) CL_Term_instInhabitedTerm =
     CL_List_getD (REVERSE (TAKE nP (ds psi))) (nP - 1 - i) CL_Term_instInhabitedTerm` by
       (irule CL_Model_getD_reverse_take >> simp []) >>
    `DROP (nP + nF - i) (REVERSE (ds psi)) = DROP (nP - i) (REVERSE (TAKE nP (ds psi)))` by
       (irule CL_Model_drop_fields_eq >> simp []) >>
    qpat_x_assum `!i r. i < nP + nF ==> _` (qspecl_then [`i`, `r`] mp_tac) >> simp []) >>
  `!i. i < nP ==> ?p. oEL i (TAKE nP (ds psi)) = SOME p /\
     p = CL_List_getD (REVERSE (TAKE nP (ds psi))) (nP - 1 - i) CL_Term_instInhabitedTerm` by (
    rpt strip_tac >>
    `oEL i (TAKE nP (ds psi)) = SOME (EL i (TAKE nP (ds psi)))` by simp [oEL_THM] >>
    `CL_List_getD (REVERSE (TAKE nP (ds psi))) (nP - 1 - i) CL_Term_instInhabitedTerm =
      EL i (TAKE nP (ds psi))` by (
      qspecl_then [`TAKE nP (ds psi)`, `nP`] mp_tac CL_Model_getD_reverse_of_peel >>
      impl_tac >- (first_assum ACCEPT_TAC) >>
      disch_then (qspec_then `i` mp_tac) >> impl_tac >- (first_assum ACCEPT_TAC) >>
      disch_then (qspec_then `EL i (TAKE nP (ds psi))` mp_tac) >> simp []) >>
    qexists_tac `EL i (TAKE nP (ds psi))` >> simp []) >>
  `oEL j (CL_Semantics_rChains nIdx nIdx (Fss psi) (Ess psi)) =
     SOME (CL_Semantics_rChain nIdx nIdx (DROP nP (ds psi)) (Es psi))` by simp [CL_Semantics_rChains_getElemQ] >>
  (* At the parameter frame, the field tuple belongs to the indexed fibre. *)
  `!r. CL_Semantics_Sat L (REVERSE (TAKE nP (ds psi))) r ==>
       CL_Semantics_MkPreS L (CL_Level_eval psi resSort) j r (DROP nP (ds psi))
         (CL_Semantics_uChains (Fss psi)) (CL_Model_ctorBodyAVI L env m TT nP nF psi (Es psi)) []` by (
    simp [CL_Semantics_MkPreS_def, CL_Semantics_uChains_getElemQ] >>
    rpt gen_tac >> strip_tac >> conj_tac >- (
      irule CL_Semantics_SumFieldsOkB_uChains >> simp []) >>
    rpt gen_tac >> strip_tac >>
    rename1 `CL_Semantics_SpineFit L r (DROP nP (ds psi)) bs` >>
    qexists_tac `CL_Semantics_sumFibre L (CL_Level_eval psi resSort)
      (CL_Semantics_consList (CL_Semantics_idxValsAt L r (Es psi) bs) r)
      (CL_Semantics_rChains nIdx nIdx (Fss psi) (Ess psi))` >>
    conj_tac >- (
      `CL_Semantics_Sat L (REVERSE (TAKE nP (ppsAll psi))) r` by fs [] >> simp []) >>
    `LENGTH (CL_Semantics_idxValsAt L r (Es psi) bs) = nIdx` by simp [CL_Semantics_idxValsAt_def] >>
    `CL_Semantics_shiftE nIdx 0 (CL_Semantics_consList (CL_Semantics_idxValsAt L r (Es psi) bs) r) = r` by
      (qspecl_then [`CL_Semantics_idxValsAt L r (Es psi) bs`,`r`] mp_tac
        CL_Semantics_shiftE_consList >> simp []) >>
    drule CL_Semantics_sumFibre_of_getElemQ >>
    disch_then drule >> disch_then (fn th => simp [th, CL_Semantics_rChain_def]) >>
    `LENGTH bs = nF` by (drule CL_Semantics_SpineFit_length_eq >> disch_then drule >> simp []) >>
    drule CL_Semantics_restricted_member_intro >>
    disch_then (qspecl_then [`CL_Level_eval psi resSort`,
      `CL_Semantics_liftFields nIdx 0 (DROP nP (ds psi))`,
      `CL_Semantics_idxEqsAt nIdx nIdx nF (Es psi)`,
      `CL_Semantics_consList (CL_Semantics_idxValsAt L r (Es psi) bs) r`,
      `bs`] mp_tac) >>
    simp [CL_Semantics_spineFit_liftFields, CL_Semantics_EqAll_idxEqsAt, CL_Model_frameIdx_consList]) >>
  drule CL_Model_hereditaryWalk >>
  disch_then (qspecl_then [
    `\r ps. CL_Semantics_MkPreS L (CL_Level_eval psi resSort) j r (DROP nP (ds psi))
       (CL_Semantics_uChains (Fss psi)) (CL_Model_ctorBodyAVI L env m TT nP nF psi (Es psi)) ps`,
    `nP`, `REVERSE (TAKE nP (ds psi))`, `TAKE nP (ds psi)`] mp_tac) >>
  simp [] >>
  `!r d ps. MEM d (TAKE nP (ds psi)) ==> CL_Model_WellDenotedTy L r d ==>
     (!a. L.Mem a (CL_Semantics_interp L r d) ==>
       CL_Semantics_MkPreS L (CL_Level_eval psi resSort) j (CL_Semantics_cons a r) (DROP nP (ds psi))
         (CL_Semantics_uChains (Fss psi)) (CL_Model_ctorBodyAVI L env m TT nP nF psi (Es psi)) ps) ==>
     CL_Semantics_MkPreS L (CL_Level_eval psi resSort) j r (DROP nP (ds psi))
       (CL_Semantics_uChains (Fss psi)) (CL_Model_ctorBodyAVI L env m TT nP nF psi (Es psi)) (d::ps)` by (
    PURE_REWRITE_TAC [CL_Semantics_MkPreS_def, CL_Model_WellDenotedTy_def] >>
    rpt gen_tac >> disch_tac >> strip_tac >> disch_tac >> rpt conj_tac >>
    first_assum ACCEPT_TAC) >>
  simp [] >>
  disch_then (qspecl_then [`0`, `rho`] mp_tac) >>
  simp [DROP_LENGTH_TOO_LONG, CL_Semantics_Sat_nil]
QED
