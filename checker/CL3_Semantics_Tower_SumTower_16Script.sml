Theory CL3_Semantics_Tower_SumTower_16
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Verify_Denote_VClosed CLT_Term_Subst CL_Semantics_Interp_1 CLT_Semantics_Interp CLT_SetTheory_Core
  CL_Semantics_Kit_1 CL_Semantics_WellDenoted_1 CLT_SetTheory_Derive_Univ CLT_Semantics_WellDenoted
  CLT_SetTheory_Derive_TypeU CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.eqChainAV_below  Semantics_Tower_SumTower.lean:1043 *)
Theorem CL_Semantics_eqChainAV_below:
  !(k:num) (eqs:(CL_Term_Term # CL_Term_Term) list).
    (!(e:CL_Term_Term # CL_Term_Term).
       MEM e eqs ==> CL_Term_Term_bvarsBelow k (FST e) /\ CL_Term_Term_bvarsBelow k (SND e)) ==>
    CL_Term_Term_bvarsBelow k (CL_Semantics_eqChainAV eqs)
Proof
  gen_tac >> Induct_on `eqs` >-
    simp [CL_Semantics_eqChainAV_def, CL_Term_Term_bvarsBelow_def] >>
  gen_tac >> PairCases_on `h` >>
  simp [CL_Semantics_eqChainAV_def, CL_Term_Term_bvarsBelow_def] >>
  strip_tac >> conj_tac >-
    (qpat_x_assum `!e. _ \/ _ ==> _` (qspec_then `(h0,h1)` mp_tac) >> simp []) >>
  irule CL_Semantics_VExprAux_bvarsBelow_liftN >>
  qpat_x_assum `_ ==> CL_Term_Term_bvarsBelow k (CL_Semantics_eqChainAV _)` irule >>
  metis_tac []
QED

(* Lean: ConLeche.Semantics.idxEqAV_below  Semantics_Tower_SumTower.lean:1053 *)
Theorem CL_Semantics_idxEqAV_below:
  !(k:num) (eqs:(CL_Term_Term # CL_Term_Term) list).
    (!(e:CL_Term_Term # CL_Term_Term).
       MEM e eqs ==> CL_Term_Term_bvarsBelow k (FST e) /\ CL_Term_Term_bvarsBelow k (SND e)) ==>
    CL_Term_Term_bvarsBelow k (CL_Semantics_idxEqAV eqs)
Proof
  simp [CL_Semantics_idxEqAV_def, CL_Semantics_negAV_def,
        CL_Term_Term_bvarsBelow_def, CL_Semantics_eqChainAV_below]
QED

(* Lean: ConLeche.Semantics.DomsBelow_append_idxEq  Semantics_Tower_SumTower.lean:1058 *)
Theorem CL_Semantics_DomsBelow_append_idxEq:
  !(eqs:(CL_Term_Term # CL_Term_Term) list) (Fs:CL_Term_Term list) (k:num).
    CL_Semantics_DomsBelow k Fs ==>
    (!(e:CL_Term_Term # CL_Term_Term).
       MEM e eqs ==>
       CL_Term_Term_bvarsBelow (k + LENGTH Fs) (FST e) /\ CL_Term_Term_bvarsBelow (k + LENGTH Fs) (SND e)) ==>
    CL_Semantics_DomsBelow k (Fs ++ [CL_Semantics_idxEqAV eqs])
Proof
  rpt strip_tac >> irule CL_Semantics_domsBelow_append >>
  simp [CL_Semantics_DomsBelow_def] >> metis_tac [CL_Semantics_idxEqAV_below]
QED

(* Lean: ConLeche.Semantics.liftFields  Semantics_Tower_SumTower.lean:1074 *)
Definition CL_Semantics_liftFields_def:
  (CL_Semantics_liftFields : num -> num -> CL_Term_Term list -> CL_Term_Term list) (n:num) _ [] = [] /\
  (CL_Semantics_liftFields : num -> num -> CL_Term_Term list -> CL_Term_Term list) (n:num) (k:num)
    ((FF:CL_Term_Term) :: (Fs:CL_Term_Term list)) =
    CL_Term_Term_liftN n FF k :: CL_Semantics_liftFields n (k + 1) Fs
End

(* Lean: ConLeche.Semantics.liftFields_cons  Semantics_Tower_SumTower.lean:1080 *)
Theorem CL_Semantics_liftFields_cons:
  !(n:num) (k:num) (FF:CL_Term_Term) (Fs:CL_Term_Term list).
    CL_Semantics_liftFields n k (FF :: Fs) =
      CL_Term_Term_liftN n FF k :: CL_Semantics_liftFields n (k + 1) Fs
Proof
  simp [CL_Semantics_liftFields_def]
QED

(* Lean: ConLeche.Semantics.liftFields_length  Semantics_Tower_SumTower.lean:1083 *)
Theorem CL_Semantics_liftFields_length:
  !(n:num) (Fs:CL_Term_Term list) (k:num). LENGTH (CL_Semantics_liftFields n k Fs) = LENGTH Fs
Proof
  gen_tac >> Induct_on `Fs` >> simp [CL_Semantics_liftFields_def]
QED

(* Lean: ConLeche.Semantics.spineFit_liftFields  Semantics_Tower_SumTower.lean:1088 *)
Theorem CL_Semantics_spineFit_liftFields:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (Fs:CL_Term_Term list) (k:num) (sigma:num -> 'V) (ass:'V list).
       CL_Semantics_SpineFit L sigma (CL_Semantics_liftFields n k Fs) ass <=>
         CL_Semantics_SpineFit L (CL_Semantics_shiftE n k sigma) Fs ass)
Proof
  gen_tac >> strip_tac >> gen_tac >> Induct_on `Fs` >>
  rpt gen_tac >> Cases_on `ass` >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_liftFields_def,
        CL_Semantics_interp_liftN, GSYM CL_Semantics_cons_shiftE]
QED

(* Lean: ConLeche.Semantics.FieldsOkB_liftFields  Semantics_Tower_SumTower.lean:1101 *)
Theorem CL_Semantics_FieldsOkB_liftFields:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (n:num) (Fs:CL_Term_Term list) (k:num) (sigma:num -> 'V).
       CL_Semantics_FieldsOkB L w sigma (CL_Semantics_liftFields n k Fs) <=>
         CL_Semantics_FieldsOkB L w (CL_Semantics_shiftE n k sigma) Fs)
Proof
  gen_tac >> strip_tac >> rpt gen_tac >>
  qid_spec_tac `sigma` >> qid_spec_tac `k` >> Induct_on `Fs` >>
  simp [CL_Semantics_FieldsOkB_def, CL_Semantics_liftFields_def,
        CL_Semantics_WellDenoted_liftN, CL_Semantics_interp_liftN,
        GSYM CL_Semantics_cons_shiftE]
QED

(* Lean: ConLeche.Semantics.DomsBelow_liftFields  Semantics_Tower_SumTower.lean:1113 *)
Theorem CL_Semantics_DomsBelow_liftFields:
  !(n:num) (Fs:CL_Term_Term list) (k:num) (KK:num).
    k <= KK ==>
    CL_Semantics_DomsBelow KK Fs ==>
    CL_Semantics_DomsBelow (KK + n) (CL_Semantics_liftFields n k Fs)
Proof
  gen_tac >> Induct_on `Fs` >>
  simp [CL_Semantics_liftFields_def, CL_Semantics_DomsBelow_def] >>
  rpt strip_tac >- metis_tac [CL_Semantics_VExprAux_bvarsBelow_liftN] >>
  qpat_x_assum `!k KK. _ ==> _` (qspecl_then [`k + 1`,`KK + 1`] mp_tac) >>
  simp [AC ADD_ASSOC ADD_COMM]
QED

(* Lean: ConLeche.Semantics.idxEqsAt  Semantics_Tower_SumTower.lean:1135 *)
Definition CL_Semantics_idxEqsAt_def:
  (CL_Semantics_idxEqsAt : num -> num -> num -> CL_Term_Term list -> (CL_Term_Term # CL_Term_Term) list)
    (d:num)
    (nIdx:num)
    (nF:num)
    (Es:CL_Term_Term list) =
    MAP
      (\(l:num).
         (CL_Term_Term_liftN d (CL_List_getD Es l CL_Term_instInhabitedTerm) nF,
          CL_Term_Term_bvar (nF + nIdx - 1 - l)))
      (COUNT_LIST nIdx)
End

(* Lean: ConLeche.Semantics.rChain  Semantics_Tower_SumTower.lean:1140 *)
Definition CL_Semantics_rChain_def:
  (CL_Semantics_rChain : num -> num -> CL_Term_Term list -> CL_Term_Term list -> CL_Term_Term list) (d:num)
    (nIdx:num)
    (Fs:CL_Term_Term list)
    (Es:CL_Term_Term list) =
    CL_Semantics_liftFields d 0 Fs ++ [CL_Semantics_idxEqAV (CL_Semantics_idxEqsAt d nIdx (LENGTH Fs) Es)]
End

(* Lean: ConLeche.Semantics.rChains  Semantics_Tower_SumTower.lean:1144 *)
Definition CL_Semantics_rChains_def:
  (CL_Semantics_rChains : num -> num -> CL_Term_Term list list -> CL_Term_Term list list -> CL_Term_Term list list)
    (d:num)
    (nIdx:num)
    (Fss:CL_Term_Term list list)
    (Ess:CL_Term_Term list list) =
    MAP2 (CL_Semantics_rChain d nIdx) Fss Ess
End

(* Lean: ConLeche.Semantics.rChains_getElem?  Semantics_Tower_SumTower.lean:1149 *)
Theorem CL_Semantics_rChains_getElemQ:
  !(d:num) (nIdx:num) (Fss:CL_Term_Term list list) (Ess:CL_Term_Term list list) (j:num).
    oEL j (CL_Semantics_rChains d nIdx Fss Ess) =
      (case (oEL j Fss, oEL j Ess) of
         (SOME (Fs:CL_Term_Term list), SOME (Es:CL_Term_Term list)) =>
             SOME (CL_Semantics_rChain d nIdx Fs Es)
       | (_, _) => NONE)
Proof
  simp [CL_Semantics_rChains_def] >> ntac 2 gen_tac >>
  Induct_on `Fss` >> Cases_on `Ess` >> rw [oEL_def] >> Cases_on `oEL (j - 1) Fss` >> gvs []
QED

(* Lean: ConLeche.Semantics.frameIdx  Semantics_Tower_SumTower.lean:1156 *)
Definition CL_Semantics_frameIdx_def:
  (CL_Semantics_frameIdx : num -> (num -> 'V) -> 'V list) (nIdx:num) (sigma:num -> 'V) =
    MAP (\(l:num). sigma (nIdx - 1 - l)) (COUNT_LIST nIdx)
End

(* Lean: ConLeche.Semantics.frameIdx_eq_reverse_map  Semantics_Tower_SumTower.lean:1162 *)
Theorem CL_Semantics_frameIdx_eq_reverse_map:
  !(n:num) (sigma:num -> 'V). CL_Semantics_frameIdx n sigma = MAP sigma (REVERSE (COUNT_LIST n))
Proof
  rw [CL_Semantics_frameIdx_def, LIST_EQ_REWRITE, LENGTH_COUNT_LIST,
      EL_MAP, EL_REVERSE, EL_COUNT_LIST] >>
  `PRE (n - x) < n /\ PRE (n - x) = n - 1 - x` by decide_tac >>
  simp [EL_COUNT_LIST]
QED

(* Lean: ConLeche.Semantics.idxValsAt  Semantics_Tower_SumTower.lean:1170 *)
Definition CL_Semantics_idxValsAt_def:
  (CL_Semantics_idxValsAt : 'V CL_SetTheory_ops -> (num -> 'V) -> CL_Term_Term list -> 'V list -> 'V list)
    (L:'V CL_SetTheory_ops)
    (rhop:num -> 'V)
    (Es:CL_Term_Term list)
    (bs:'V list) =
    MAP (CL_Semantics_interp L (CL_Semantics_consList bs rhop)) Es
End

(* Lean: ConLeche.Semantics.shiftE_consList_len'  Semantics_Tower_SumTower.lean:1176 *)
Theorem CL_Semantics_shiftE_consList_len':
  !(n:num) (ass:'V list) (k:num) (sigma:num -> 'V).
    CL_Semantics_shiftE n (LENGTH ass + k) (CL_Semantics_consList ass sigma) =
      CL_Semantics_consList ass (CL_Semantics_shiftE n k sigma)
Proof
  gen_tac >> Induct_on `ass` >> simp [CL_Semantics_consList_def] >>
  rpt gen_tac >>
  `k + SUC (LENGTH ass) = LENGTH ass + (k + 1)` by decide_tac >>
  qpat_x_assum `k + SUC _ = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  simp [CL_Semantics_cons_shiftE]
QED

(* Lean: ConLeche.Semantics.shiftE_consList_len  Semantics_Tower_SumTower.lean:1186 *)
Theorem CL_Semantics_shiftE_consList_len:
  !(n:num) (ass:'V list) (sigma:num -> 'V).
    CL_Semantics_shiftE n (LENGTH ass) (CL_Semantics_consList ass sigma) =
      CL_Semantics_consList ass (CL_Semantics_shiftE n 0 sigma)
Proof
  rpt gen_tac >> qspecl_then [`n`,`ass`,`0`,`sigma`] mp_tac CL_Semantics_shiftE_consList_len' >> simp []
QED

(* Lean: ConLeche.Semantics.getD_mem_of_lt  Semantics_Tower_SumTower.lean:1191 *)
Theorem CL_Semantics_getD_mem_of_lt:
  !(l:num) (Es:CL_Term_Term list). l < LENGTH Es ==> MEM (CL_List_getD Es l CL_Term_instInhabitedTerm) Es
Proof
  simp [CLT_PreludeTheory.CL_List_getD_def, CLT_PreludeTheory.CL_Option_getD_def, oEL_THM, EL_MEM]
QED

(* Lean: ConLeche.Semantics.EqAll_idxEqsAt  Semantics_Tower_SumTower.lean:1196 *)
Theorem CL_Semantics_EqAll_idxEqsAt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(d:num) (nIdx:num) (nF:num) (Es:CL_Term_Term list).
       LENGTH Es = nIdx ==>
       (!(sigma:num -> 'V) (bs:'V list).
          LENGTH bs = nF ==>
          (CL_Semantics_EqAll L (CL_Semantics_consList bs sigma) (CL_Semantics_idxEqsAt d nIdx nF Es) <=>
             CL_Semantics_idxValsAt L (CL_Semantics_shiftE d 0 sigma) Es bs =
               CL_Semantics_frameIdx nIdx sigma)))
Proof
  rpt strip_tac >>
  `!l. l < nIdx ==>
    CL_Semantics_interp L (CL_Semantics_consList bs sigma)
      (CL_Term_Term_bvar (nF + nIdx - (l + 1))) = sigma (nIdx - (l + 1))` by
    (rpt strip_tac >>
     `nF + nIdx - (l + 1) = (nIdx - (l + 1)) + nF` by decide_tac >>
     qpat_x_assum `nF + nIdx - (l + 1) = _` SUBST1_TAC >>
     qpat_x_assum `LENGTH bs = nF` (SUBST1_TAC o SYM) >>
     simp [CL_Semantics_interp_def, CL_Semantics_consList_apply_add]) >>
  `!E. CL_Semantics_interp L (CL_Semantics_consList bs sigma)
      (CL_Term_Term_liftN d E nF) =
    CL_Semantics_interp L (CL_Semantics_consList bs (CL_Semantics_shiftE d 0 sigma)) E` by
    (qpat_x_assum `LENGTH bs = nF` (SUBST1_TAC o SYM) >>
     simp [CL_Semantics_interp_liftN, CL_Semantics_shiftE_consList_len]) >>
  simp [CL_Semantics_EqAll_def, CL_Semantics_idxEqsAt_def, GSYM EVERY_MEM,
    EVERY_MAP, combinTheory.o_DEF] >>
  simp [EVERY_MEM, MEM_COUNT_LIST, CL_Semantics_idxValsAt_def,
    CL_Semantics_frameIdx_def, LIST_EQ_REWRITE, LENGTH_COUNT_LIST, EL_MAP,
    EL_COUNT_LIST, CLT_PreludeTheory.CL_List_getD_def, CLT_PreludeTheory.CL_Option_getD_def, oEL_THM]
QED
