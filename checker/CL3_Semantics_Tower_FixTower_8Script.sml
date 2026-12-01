Theory CL3_Semantics_Tower_FixTower_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax CLT_Prelude
  CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CL_Semantics_Interp_1 CLT_SetTheory_Core
  CL_SetTheory_Derive_Pt_2 CLT_SetTheory_Derive_Univ CL_SetTheory_Derive_Univ_1 CLT_SetModel_TupleTower
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
  CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_TupleTower_1
  CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5
  CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality fix8_find_some:
  !xs P x. FIND P xs = SOME x ==> MEM x xs /\ P x
Proof
  Induct >> rw [FIND_thm] >> gvs [AllCaseEqs()] >> metis_tac []
QED

Triviality fix8_find_none:
  !xs P x. FIND P xs = NONE ==> MEM x xs ==> ~P x
Proof
  Induct >> rw [FIND_thm] >> gvs [AllCaseEqs()] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.srcOfEs_some  Semantics_Tower_FixTower.lean:333 *)
Theorem CL_Semantics_srcOfEs_some:
  !(Es:CL_Term_Term list) (nF:num) (j:num) (l:num).
    CL_Semantics_srcOfEs Es nF j = SOME l ==>
    l < LENGTH Es /\ CL_List_getD Es l CL_Term_instInhabitedTerm = CL_Term_Term_bvar (nF - 1 - j)
Proof
  rw [CL_Semantics_srcOfEs_def] >> drule fix8_find_some >>
  simp [MEM_COUNT_LIST] >>
  Cases_on `CL_List_getD Es l CL_Term_instInhabitedTerm` >> simp []
QED

(* Lean: ConLeche.Semantics.srcOfEs_none  Semantics_Tower_FixTower.lean:343 *)
Theorem CL_Semantics_srcOfEs_none:
  !(Es:CL_Term_Term list) (nF:num) (j:num) (l:num).
    CL_Semantics_srcOfEs Es nF j = NONE ==> oEL l Es = SOME (CL_Term_Term_bvar (nF - 1 - j)) ==> F
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  fs [CL_Semantics_srcOfEs_def] >>
  `l < LENGTH Es` by fs [oEL_EQ_EL] >>
  drule fix8_find_none >> disch_then (qspec_then `l` mp_tac) >>
  simp [MEM_COUNT_LIST, CL_List_getD_def, CL_Option_getD_def]
QED

Triviality fix8_getD_el:
  !xs i d. i < LENGTH xs ==> CL_List_getD xs i d = EL i xs
Proof
  simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM]
QED

(* Lean: ConLeche.Semantics.srcVals_of_fit  Semantics_Tower_FixTower.lean:352 *)
Theorem CL_Semantics_srcVals_of_fit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rhop:num -> 'V) (Fs:CL_Term_Term list) (Es:CL_Term_Term list).
       (!(j:num).
          j < LENGTH Fs ==>
          CL_Semantics_srcOfEs Es (LENGTH Fs) j = NONE ==>
          (!(fs:'V list).
             CL_Semantics_SpineFit L rhop (TAKE j Fs) fs ==>
             L.Mem
               (CL_Semantics_interp L (CL_Semantics_consList fs rhop)
                  (CL_List_getD Fs j CL_Term_instInhabitedTerm))
               (CL_SetTheory_univZero L))) ==>
       (!(fs:'V list) (is:'V list).
          CL_Semantics_SpineFit L rhop Fs fs ==>
          CL_Semantics_idxValsAt L rhop Es fs = is ==>
          fs = CL_Semantics_srcVals L is (CL_Semantics_srcList Es (LENGTH Fs))))
Proof
  rpt strip_tac >>
  `LENGTH fs = LENGTH Fs` by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  irule LIST_EQ >>
  simp [CL_Semantics_srcVals_length, CL_Semantics_srcList_length] >>
  qx_gen_tac `j` >> strip_tac >>
  `j < LENGTH Fs` by decide_tac >>
  `j <= LENGTH fs` by decide_tac >>
  simp [CL_Semantics_srcVals_def, EL_MAP, CL_Semantics_srcList_def,
        LENGTH_COUNT_LIST, EL_COUNT_LIST] >>
  Cases_on `CL_Semantics_srcOfEs Es (LENGTH Fs) j` >> simp []
  >- (`CL_Semantics_SpineFit L rhop (TAKE j Fs) (TAKE j fs)` by
        (qpat_assum `CL_SetTheory L` (fn h =>
           mp_tac (Q.SPECL [`rhop`, `Fs`, `TAKE j fs`, `DROP j fs`]
                           (MATCH_MP CL_Semantics_spineFit_prefix h))) >>
         simp [LENGTH_TAKE]) >>
      `L.Mem (CL_Semantics_interp L (CL_Semantics_consList (TAKE j fs) rhop)
               (CL_List_getD Fs j CL_Term_instInhabitedTerm))
             (CL_SetTheory_univZero L)` by metis_tac [] >>
      qpat_assum `CL_SetTheory L` (fn h =>
        mp_tac (Q.SPECL [`rhop`, `Fs`, `fs`, `j`]
                        (MATCH_MP CL_Semantics_FixKI_spineFit_getD_mem' h))) >>
      simp [fix8_getD_el] >> strip_tac >> fs [fix8_getD_el] >>
      metis_tac [CL_SetTheory_eq_pt_of_mem_univZero])
  >> (rename1 `CL_Semantics_srcOfEs Es (LENGTH Fs) j = SOME l` >>
      drule CL_Semantics_srcOfEs_some >> strip_tac >>
      `EL l Es = CL_Term_Term_bvar (LENGTH Fs - 1 - j)` by
        (qpat_x_assum `CL_List_getD Es l _ = _` mp_tac >> simp [fix8_getD_el]) >>
      qabbrev_tac `k = LENGTH Fs - 1 - j` >>
      `k < LENGTH fs` by (fs [Abbr `k`] >> decide_tac) >>
      `LENGTH fs - 1 - k = j` by (fs [Abbr `k`] >> decide_tac) >>
      `CL_Semantics_consList fs rhop k = EL j fs` by
        (qpat_assum `CL_SetTheory L` (fn h =>
           mp_tac (Q.SPECL [`fs`, `rhop`, `k`]
                           (MATCH_MP CL_Semantics_consList_getD_of_lt h))) >>
         asm_rewrite_tac [] >> simp [fix8_getD_el]) >>
      qpat_x_assum `CL_Semantics_idxValsAt L rhop Es fs = is`
        (SUBST1_TAC o SYM) >>
      simp [fix8_getD_el, EL_MAP, CL_Semantics_idxValsAt_def,
            CL_Semantics_interp_bvar])
QED

(* Lean: ConLeche.Semantics.isOfW  Semantics_Tower_FixTower.lean:391 *)
Definition CL_Semantics_isOfW_def:
  (CL_Semantics_isOfW : 'V CL_SetTheory_ops -> num -> num -> 'V -> 'V list) (L:'V CL_SetTheory_ops) (u:num)
    (nIdx:num)
    (t:'V) =
    if u = 0 then REPLICATE nIdx (CL_SetTheory_pt L) else CL_SetTheory_Tower_projList L nIdx t
End

(* Lean: ConLeche.Semantics.spineFit_zero_replicate  Semantics_Tower_FixTower.lean:395 *)
Theorem CL_Semantics_spineFit_zero_replicate:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Fs:CL_Term_Term list) (rho:num -> 'V) (is:'V list).
       CL_Semantics_FieldsBound L 0 rho Fs ==>
       CL_Semantics_SpineFit L rho Fs is ==>
       is = REPLICATE (LENGTH Fs) (CL_SetTheory_pt L))
Proof
  gen_tac >> disch_tac >> Induct >> rpt gen_tac >> Cases_on `is` >>
  simp [CL_Semantics_FieldsBound_def, CL_Semantics_SpineFit_def,
        CL_SetTheory_univ_zero, REPLICATE] >> rpt strip_tac >>
  metis_tac [CL_SetTheory_eq_pt_of_mem_univZero]
QED

(* Lean: ConLeche.Semantics.isOfW_tupW  Semantics_Tower_FixTower.lean:412 *)
Theorem CL_Semantics_isOfW_tupW:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (rhop:num -> 'V) (Ids:CL_Term_Term list).
       CL_Semantics_IdxOk L u rhop Ids ==>
       (!(is:'V list).
          CL_Semantics_SpineFit L rhop Ids is ==>
          CL_Semantics_isOfW L u (LENGTH Ids) (CL_Semantics_tupW L u is) = is))
Proof
  rpt strip_tac >> Cases_on `u = 0` >>
  fs [CL_Semantics_isOfW_def, CL_Semantics_tupW_def, CL_Semantics_IdxOk_def] >>
  metis_tac [CL_Semantics_spineFit_zero_replicate, CL_Semantics_SpineFit_length_eq,
             CL_SetTheory_Tower_projList_mkTower]
QED
