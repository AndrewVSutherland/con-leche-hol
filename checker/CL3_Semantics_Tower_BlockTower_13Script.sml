Theory CL3_Semantics_Tower_BlockTower_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax CLT_Prelude
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetModel_TupleTower
  CL_SetTheory_Derive_Empty_1 CLT_Semantics_Interp CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_SetModel_TaggedSum_1 CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2
  CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4 CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6
  CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8 CL3_SetModel_TupleTower_9 CL3_Semantics_SubstAV_1
  CL3_Semantics_SubstAV_2 CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2
  CL3_Semantics_Tower_BlockTower_3 CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5
  CL3_Semantics_Tower_BlockTower_6 CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8
  CL3_Semantics_Tower_BlockTower_9 CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_11
  CL3_Semantics_Tower_BlockTower_12
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem blockTower_teleOfFields_ok[local]:
  !Fs L rho. CL_TeleS_ok (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs)
Proof
  Induct >> simp [CL_Semantics_teleOfFields_def, CL_TeleS_ok_nil, CL_TeleS_ok_cons]
QED

Theorem blockTower_sumSet_mem[local]:
  !L w f x. CL_SetTheory L ==>
    (L.Mem x (CL_SetTheory_Tower_sumSet L w f) <=>
     ?j a. L.Mem a (f j) /\
           x = if w = 0 then CL_SetTheory_pt L else CL_SetTheory_Tower_inj L j a)
Proof
  rpt gen_tac >> disch_tac >> Cases_on `w = 0` >> gvs [] >>
  eq_tac >> strip_tac
  >- metis_tac [CL_SetTheory_Tower_sumSet_zero_elim]
  >- metis_tac [CL_SetTheory_Tower_pt_mem_sumSet_zero]
  >- metis_tac [CL_SetTheory_Tower_sumSet_elim]
  >- metis_tac [CL_SetTheory_Tower_inj_mem]
QED

Theorem blockTower_towerSet_mem[local]:
  !L w Fs rho a. CL_SetTheory L ==>
    (L.Mem a (CL_SetTheory_Tower_towerSet L w (LENGTH Fs) (CL_Semantics_teleOfFields L rho Fs)) <=>
     ?bs. CL_Semantics_SpineFit L rho Fs bs /\
          a = if w = 0 then CL_SetTheory_pt L else CL_SetTheory_Tower_mkTower L bs)
Proof
  rpt gen_tac >> disch_tac >> Cases_on `w = 0` >> gvs [] >>
  eq_tac >> strip_tac
  >- metis_tac [CL_SetTheory_Tower_towerSet_zero_elim, blockTower_teleOfFields_ok,
                CL_Semantics_fitsS_teleOfFields]
  >- metis_tac [CL_Semantics_pt_mem_tower_teleOfFields]
  >- metis_tac [CL_Semantics_towerSet_elim_teleOfFields]
  >- metis_tac [CL_Semantics_mkTower_mem_teleOfFields]
QED

Theorem blockTower_oEL_count_map[local]:
  !f n j. oEL j (MAP f (COUNT_LIST n)) = if j < n then SOME (f j) else NONE
Proof
  rpt gen_tac >> Cases_on `j < n` >> simp [oEL_THM, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST]
QED

Theorem blockTower_sumFibre_count_map[local]:
  !L w rho f n j a. CL_SetTheory L ==>
    (L.Mem a (CL_Semantics_sumFibre L w rho (MAP f (COUNT_LIST n)) j) <=>
     j < n /\ ?bs. CL_Semantics_SpineFit L rho (f j) bs /\
          a = if w = 0 then CL_SetTheory_pt L else CL_SetTheory_Tower_mkTower L bs)
Proof
  rpt strip_tac >> Cases_on `j < n` >>
  simp [CL_Semantics_sumFibre_def, blockTower_oEL_count_map,
        CL_SetTheory_not_mem_empty, blockTower_towerSet_mem]
QED

(* Lean: ConLeche.Semantics.sumSet_termChs_mem_iff  Semantics_Tower_BlockTower.lean:1123 *)
Theorem CL_Semantics_sumSet_termChs_mem_iff:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (sigma:num -> 'V) (Ents:CL_Term_Term list list) (Eqs:(CL_Term_Term # CL_Term_Term) list list) (x:'V).
       L.Mem x
         (CL_SetTheory_Tower_sumSet L w
            (CL_Semantics_sumFibre L w sigma
               (MAP (\(j:num). CL_List_getD Ents j [] ++ [CL_Semantics_idxEqAV (CL_List_getD Eqs j [])])
                  (COUNT_LIST (LENGTH Ents))))) <=>
         (?(j:num) (fs:'V list).
            j < LENGTH Ents /\
            CL_Semantics_SpineFit L sigma (CL_List_getD Ents j []) fs /\
            CL_Semantics_EqAll L (CL_Semantics_consList fs sigma) (CL_List_getD Eqs j []) /\
            x =
              (if w = 0 then
                 CL_SetTheory_pt L
               else
                 CL_SetTheory_Tower_inj L j (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L])))))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >>
  simp [blockTower_sumSet_mem, blockTower_sumFibre_count_map, CL_Semantics_spineFit_append_idxEq] >>
  Cases_on `w = 0` >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.blockStepG_termChs_mem_iff  Semantics_Tower_BlockTower.lean:1186 *)
Theorem CL_Semantics_blockStepG_termChs_mem_iff:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (rhop:num -> 'V) (Ents:num -> CL_Term_Term list list) (Eqs:num -> (CL_Term_Term # CL_Term_Term) list list) (m:num) (Y:'V) (t:'V) (x:'V).
       L.Mem x (CL_Semantics_blockStepG L w rhop (CL_Semantics_termChs Ents Eqs) m Y t) <=>
         (?(j:num) (fs:'V list).
            j < LENGTH (Ents m) /\
            CL_Semantics_SpineFit L (CL_Semantics_cons t (CL_Semantics_cons Y rhop))
              (CL_List_getD (Ents m) j [])
              fs /\
            CL_Semantics_EqAll L (CL_Semantics_consList fs (CL_Semantics_cons t (CL_Semantics_cons Y rhop)))
              (CL_List_getD (Eqs m) j []) /\
            x =
              (if w = 0 then
                 CL_SetTheory_pt L
               else
                 CL_SetTheory_Tower_inj L j (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L])))))
Proof
  gen_tac >> disch_tac >>
  simp [CL_Semantics_blockStepG_def, CL_Semantics_termChs_def, CL_Semantics_sumSet_termChs_mem_iff]
QED

Theorem blockTower_getD_count_map[local]:
  !f n j d. j < n ==> CL_List_getD (MAP f (COUNT_LIST n)) j d = f j
Proof
  simp [CL_List_getD_def, blockTower_oEL_count_map, CL_Option_getD_def]
QED

Theorem blockTower_getD_map[local]:
  !f xs j d. j < LENGTH xs ==>
    CL_List_getD (MAP f xs) j d = f (CL_List_getD xs j [])
Proof
  simp [CL_List_getD_def, oEL_THM, EL_MAP, CL_Option_getD_def]
QED

Theorem blockTower_spineFit_holeEntsAV[local]:
  !L k H Fs rho fs. CL_SetTheory L ==>
    (CL_Semantics_SpineFit L rho (CL_Semantics_holeEntsAV k H 0 Fs) fs <=>
     CL_Semantics_SpineFit L (CL_Semantics_substE L (CL_Semantics_holeTau k H) 0 rho) Fs fs)
Proof
  rpt gen_tac >> disch_tac >>
  drule_then (qspecl_then [`k`, `H`, `Fs`, `[]`, `rho`, `fs`] mp_tac)
    CL_Semantics_spineFit_holeEntsAV >>
  simp [CL_Semantics_consList_def]
QED

(* Lean: ConLeche.Semantics.blockStepG_holeChs_mem_iff  Semantics_Tower_BlockTower.lean:1201 *)
Theorem CL_Semantics_blockStepG_holeChs_mem_iff:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (k:num) (rhop:num -> 'V) (H:num -> CL_Term_Term) (nIdxs:num -> num) (Fsss:num -> CL_Term_Term list list) (Esss:num -> CL_Term_Term list list) (m:num) (Y:'V) (t:'V) (x:'V).
       L.Mem x (CL_Semantics_blockStepG L w rhop (CL_Semantics_holeChs k H nIdxs Fsss Esss) m Y t) <=>
         (?(j:num) (fs:'V list).
            j < LENGTH (Fsss m) /\
            CL_Semantics_SpineFit L
              (CL_Semantics_substE L (CL_Semantics_holeTau k H) 0
                 (CL_Semantics_cons t (CL_Semantics_cons Y rhop)))
              (CL_List_getD (Fsss m) j [])
              fs /\
            (!(l:num).
               l < nIdxs m ==>
               CL_Semantics_interp L
                 (CL_Semantics_consList fs
                    (CL_Semantics_substE L (CL_Semantics_holeTau k H) 0
                       (CL_Semantics_cons t (CL_Semantics_cons Y rhop))))
                 (CL_List_getD (CL_List_getD (Esss m) j []) l CL_Term_instInhabitedTerm) =
                 CL_SetTheory_Tower_projS L l t) /\
            x =
              (if w = 0 then
                 CL_SetTheory_pt L
               else
                 CL_SetTheory_Tower_inj L j (CL_SetTheory_Tower_mkTower L (fs ++ [CL_SetTheory_pt L])))))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >>
  simp [CL_Semantics_holeChs_def, CL_Semantics_blockStepG_termChs_mem_iff] >>
  ntac 2 (AP_TERM_TAC >> ABS_TAC) >>
  Cases_on `j < LENGTH (Fsss m)` >>
  simp [blockTower_getD_map, blockTower_getD_count_map,
        blockTower_spineFit_holeEntsAV] >>
  eq_tac >> strip_tac >>
  `LENGTH (fs:'V list) = LENGTH (CL_List_getD (Fsss m) j [])`
    by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  drule_then (qspecl_then [`k`, `H`, `rhop`, `t`, `Y`, `nIdxs m`,
                          `LENGTH (CL_List_getD (Fsss m) j [])`,
                          `CL_List_getD (Esss m) j []`, `fs`] mp_tac)
    CL_Semantics_eqAll_holeEqsAV >>
  asm_simp_tac std_ss [] >> metis_tac []
QED
