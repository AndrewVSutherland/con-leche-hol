Theory CL3_Semantics_Tower_FixTower_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT_Semantics_Interp CL_Semantics_Interp_1 CLT_Term_Syntax CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Core CL_SetTheory_Derive_Pt_2 CL_SetTheory_Derive_Univ_1 CLT_SetModel_TupleTower
  CL_SetModel_TupleTower_1 CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted CLT_Semantics_Tower_TowerKit
  CL_SetModel_Ops_2 CLT_SetModel_Ops CLT_SetTheory_Derive_TypeU CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3
  CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7
  CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.frameIdx_succ  Semantics_Tower_FixTower.lean:91 *)
Theorem CL_Semantics_frameIdx_succ:
  !(n:num) (rho:num -> 'V). CL_Semantics_frameIdx (n + 1) rho = rho n :: CL_Semantics_frameIdx n rho
Proof
  simp [CL_Semantics_frameIdx_eq_reverse_map, GSYM ADD1, COUNT_LIST_SNOC, REVERSE_SNOC]
QED

(* Lean: ConLeche.Semantics.frameIdx_consList'  Semantics_Tower_FixTower.lean:103 *)
Theorem CL_Semantics_frameIdx_consList':
  !(is:'V list) (rho:num -> 'V). CL_Semantics_frameIdx (LENGTH is) (CL_Semantics_consList is rho) = is
Proof
  Induct >- simp [CL_Semantics_frameIdx_def, COUNT_LIST_SNOC] >>
  simp [ADD1, CL_Semantics_frameIdx_succ, CL_Semantics_consList_def] >>
  rpt gen_tac >>
  qabbrev_tac `s = CL_Semantics_cons h rho` >>
  `CL_Semantics_consList is s (LENGTH is) = s 0` by
    metis_tac [CL_Semantics_consList_apply_add, ADD_CLAUSES] >>
  fs [Abbr `s`, CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Semantics.consList_frameIdx  Semantics_Tower_FixTower.lean:115 *)
Theorem CL_Semantics_consList_frameIdx:
  !(n:num) (rho:num -> 'V).
    CL_Semantics_consList (CL_Semantics_frameIdx n rho) (CL_Semantics_shiftE n 0 rho) = rho
Proof
  Induct_on `n`
  >- simp [CL_Semantics_frameIdx_def, COUNT_LIST_SNOC, CL_Semantics_consList_def,
           CL_Semantics_shiftE_def, ETA_AX] >>
  simp [SIMP_RULE std_ss [GSYM ADD1] CL_Semantics_frameIdx_succ,
        CL_Semantics_consList_def] >>
  gen_tac >>
  `CL_Semantics_cons (rho n) (CL_Semantics_shiftE (SUC n) 0 rho) =
   CL_Semantics_shiftE n 0 rho` by
    (rw [FUN_EQ_THM] >> Cases_on `x` >> simp [CL_Semantics_cons_def,
      CL_Semantics_shiftE_def, ADD_CLAUSES]) >>
  asm_rewrite_tac []
QED

(* Lean: ConLeche.Semantics.Xframe_X  Semantics_Tower_FixTower.lean:136 *)
Theorem CL_Semantics_Xframe_X:
  !(rhop:num -> 'V) (ass:'V list) (t:'V) (X:'V).
    CL_Semantics_consList ass (CL_Semantics_cons t (CL_Semantics_cons X rhop)) (LENGTH ass + 1) = X
Proof
  rpt gen_tac >> ONCE_REWRITE_TAC [ADD_COMM] >>
  PURE_REWRITE_TAC [CL_Semantics_consList_apply_add, ONE, CL_Semantics_cons_def] >> REFL_TAC
QED

(* Lean: ConLeche.Semantics.Xframe_t  Semantics_Tower_FixTower.lean:143 *)
Theorem CL_Semantics_Xframe_t:
  !(rhop:num -> 'V) (ass:'V list) (t:'V) (X:'V).
    CL_Semantics_consList ass (CL_Semantics_cons t (CL_Semantics_cons X rhop)) (LENGTH ass) = t
Proof
  rpt gen_tac >>
  MP_TAC (Q.SPECL [`ass`, `CL_Semantics_cons t (CL_Semantics_cons X rhop)`, `0`]
    CL_Semantics_consList_apply_add) >>
  simp [CL_Semantics_cons_def]
QED

Theorem fixTower_getD_cons[local]:
  (!h t d. CL_List_getD (h::t) 0 d = h) /\
  (!h t i d. CL_List_getD (h::t) (SUC i) d = CL_List_getD t i d)
Proof
  simp [CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

(* Lean: ConLeche.Semantics.spineFit_pt_of_bound0  Semantics_Tower_FixTower.lean:155 *)
Theorem CL_Semantics_spineFit_pt_of_bound0:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Fs:CL_Term_Term list) (ass:'V list).
       CL_Semantics_FieldsBound L 0 rho Fs ==>
       CL_Semantics_SpineFit L rho Fs ass ==>
       (!(l:num). l < LENGTH ass ==> CL_List_getD ass l (CL_SetTheory_pt L) = CL_SetTheory_pt L))
Proof
  gen_tac >> disch_tac >> Induct_on `Fs` >> Cases_on `ass` >>
  simp [CL_Semantics_FieldsBound_def, CL_Semantics_SpineFit_def] >>
  rpt strip_tac >> Cases_on `l` >>
  gvs [fixTower_getD_cons, CL_SetTheory_univ_zero] >-
    metis_tac [CL_SetTheory_eq_pt_of_mem_univZero] >>
  metis_tac []
QED

(* Lean: ConLeche.Semantics.projS_tupW  Semantics_Tower_FixTower.lean:171 *)
Theorem CL_Semantics_projS_tupW:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (rhop:num -> 'V) (Ids:CL_Term_Term list).
       CL_Semantics_IdxOk L u rhop Ids ==>
       (!(is:'V list).
          CL_Semantics_SpineFit L rhop Ids is ==>
          (!(l:num).
             l < LENGTH Ids ==>
             CL_SetTheory_Tower_projS L l (CL_Semantics_tupW L u is) = CL_List_getD is l (CL_SetTheory_pt L))))
Proof
  rpt strip_tac >>
  `l < LENGTH is` by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  Cases_on `u = 0` >-
    (gvs [CL_Semantics_tupW_zero, CL_SetTheory_Tower_projS_pt, CL_Semantics_IdxOk_def] >>
     metis_tac [CL_Semantics_spineFit_pt_of_bound0]) >>
  simp [CL_Semantics_tupW_pos, CL_SetTheory_Tower_projS_mkTower,
        CL_List_getD_def, CL_Option_getD_def, oEL_THM]
QED

(* Lean: ConLeche.Semantics.consList_snoc'  Semantics_Tower_FixTower.lean:191 *)
Theorem CL_Semantics_consList_snoc':
  !(a:'V) (ass:'V list) (rho:num -> 'V).
    CL_Semantics_cons a (CL_Semantics_consList ass rho) = CL_Semantics_consList (ass ++ [a]) rho
Proof
  simp [CL_Semantics_consList_append, CL_Semantics_consList_def]
QED

(* Lean: ConLeche.Semantics.WellDenoted_mkPisAV_of  Semantics_Tower_FixTower.lean:197 *)
Theorem CL_Semantics_WellDenoted_mkPisAV_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (R:CL_Term_Term) (gds:CL_Term_Term list) (sigma:num -> 'V).
       CL_Semantics_FieldsOkB L w sigma gds ==>
       (!(ass:'V list).
          CL_Semantics_SpineFit L sigma gds ass ==>
          CL_Semantics_WellDenoted L (CL_Semantics_consList ass sigma) R) ==>
       (!(ass:'V list).
          CL_Semantics_SpineFit L sigma gds ass ==>
          CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_consList ass sigma) R)) ==>
       CL_Semantics_WellDenoted L sigma (CL_Semantics_mkPisAV gds R))
Proof
  gen_tac >> disch_tac >>
  Induct_on `gds`
  >- (rw [CL_Semantics_mkPisAV_def] >>
      qpat_x_assum `!ss. _ ==> CL_Semantics_WellDenoted _ _ _` (qspec_then `[]` mp_tac) >>
      simp [CL_Semantics_consList_def, CL_Semantics_SpineFit_def]) >>
  rw [CL_Semantics_FieldsOkB_def, CL_Semantics_mkPisAV_def, CL_Semantics_WellDenoted_pi] >-
    (first_x_assum irule >> rw [] >>
     metis_tac [CL_Semantics_consList_def, CL_Semantics_SpineFit_def]) >>
  Cases_on `gds` >-
    (qpat_x_assum `!ss. _ ==> CL_SetTheory_IsTy _ _` (qspec_then `[x]` mp_tac) >>
     simp [CL_Semantics_mkPisAV_def, CL_Semantics_consList_def, CL_Semantics_SpineFit_def]) >>
  simp [CL_Semantics_mkPisAV_def, CL_Semantics_interp_pi, CL_SetModel_piV_def, CL_SetModel_IsTy_piR]
QED

(* Lean: ConLeche.Semantics.srcOfEs  Semantics_Tower_FixTower.lean:239 *)
Definition CL_Semantics_srcOfEs_def:
  (CL_Semantics_srcOfEs : CL_Term_Term list -> num -> num -> num option) (Es:CL_Term_Term list) (nF:num)
    (j:num) =
    FIND
      (\(l:num).
         case CL_List_getD Es l CL_Term_instInhabitedTerm of CL_Term_Term_bvar k => k = nF - 1 - j | _ => F)
      (COUNT_LIST (LENGTH Es))
End

(* Lean: ConLeche.Semantics.srcList  Semantics_Tower_FixTower.lean:249 *)
Definition CL_Semantics_srcList_def:
  (CL_Semantics_srcList : CL_Term_Term list -> num -> num option list) (Es:CL_Term_Term list) (nF:num) =
    MAP (CL_Semantics_srcOfEs Es nF) (COUNT_LIST nF)
End

(* Lean: ConLeche.Semantics.FixKI.spineFit_getD_mem'  Semantics_Tower_FixTower.lean:258 *)
Theorem CL_Semantics_FixKI_spineFit_getD_mem':
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Fs:CL_Term_Term list) (ass:'V list) (l:num).
       CL_Semantics_SpineFit L rho Fs ass ==>
       l < LENGTH Fs ==>
       L.Mem (CL_List_getD ass l (CL_SetTheory_pt L))
         (CL_Semantics_interp L (CL_Semantics_consList (TAKE l ass) rho)
            (CL_List_getD Fs l CL_Term_instInhabitedTerm)))
Proof
  gen_tac >> disch_tac >> Induct_on `Fs` >> Cases_on `ass` >>
  simp [CL_Semantics_SpineFit_def] >> Cases_on `l` >>
  rw [TAKE_def, fixTower_getD_cons, CL_Semantics_consList_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Semantics.frameIdx_of  Semantics_Tower_FixTower.lean:278 *)
Theorem CL_Semantics_frameIdx_of:
  !(nIdx:num) (ass:'V list) (is:'V list).
    LENGTH is = nIdx ==>
    (!(rhob:num -> 'V). CL_Semantics_frameIdx nIdx (CL_Semantics_consList (ass ++ is) rhob) = is)
Proof
  rw [CL_Semantics_consList_append] >>
  REWRITE_TAC [CL_Semantics_frameIdx_consList']
QED

(* Lean: ConLeche.Semantics.spineFit_prefix  Semantics_Tower_FixTower.lean:291 *)
Theorem CL_Semantics_spineFit_prefix:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Ds:CL_Term_Term list) (ass:'V list) (bs:'V list).
       CL_Semantics_SpineFit L rho Ds (ass ++ bs) ==> CL_Semantics_SpineFit L rho (TAKE (LENGTH ass) Ds) ass)
Proof
  gen_tac >> disch_tac >> Induct_on `ass` >> Cases_on `Ds` >>
  simp [TAKE_def, CL_Semantics_SpineFit_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.srcList_length  Semantics_Tower_FixTower.lean:326 *)
Theorem CL_Semantics_srcList_length:
  !(Es:CL_Term_Term list) (nF:num). LENGTH (CL_Semantics_srcList Es nF) = nF
Proof
  simp [CL_Semantics_srcList_def, LENGTH_COUNT_LIST]
QED

(* Lean: ConLeche.Semantics.srcVals_length  Semantics_Tower_FixTower.lean:329 *)
Theorem CL_Semantics_srcVals_length:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(is:'V list) (src:num option list). LENGTH (CL_Semantics_srcVals L is src) = LENGTH src)
Proof
  simp [CL_Semantics_srcVals_def]
QED
