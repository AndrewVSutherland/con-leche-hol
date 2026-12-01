Theory CL3_Model_Inductives_BlockHoleGrade_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Prelude CLT_Term_Syntax
  CLT_Verify_Denote_VClosed CLT_Term_Subst CLT_Verify_Denote CLT_Kernel_Name CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Semantics_SubstAV_1
  CL3_Semantics_SubstAV_2 CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2
  CL3_Semantics_Tower_BlockTower_3 CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5
  CL3_Semantics_Tower_BlockTower_6 CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8
  CL3_Semantics_Tower_BlockTower_9 CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_11
  CL3_Semantics_Tower_BlockTower_12 CL3_Semantics_Tower_BlockTower_13 CL3_Semantics_Tower_BlockTower_14
  CL3_Semantics_Tower_BlockTower_15 CL3_Semantics_Tower_BlockTower_16 CL3_Semantics_Tower_BlockTower_17
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Env_LfpHoleOp_1
  CL3_Model_Env_LfpHoleOp_2 CL3_Model_Env_LfpHoleOp_3 CL3_Model_Env_LfpHoleOp_4 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Inductives_BlockHoleGrade_1 CL3_Model_Inductives_BlockHoleGrade_2
  CL3_Model_Inductives_BlockHoleGrade_3 CL3_Model_Inductives_BlockHoleGrade_4
  CL3_Model_Inductives_BlockHoleGrade_5 CL3_Model_Inductives_BlockHoleGrade_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.bvarsBelow_substAV  Model_Inductives_BlockHoleGrade.lean:619 *)
Theorem CL_Model_bvarsBelow_substAV:
  !(tau:num -> CL_Term_Term) (n:num) (b:num).
    (!(j:num). j < n ==> CL_Term_Term_bvarsBelow b (tau j)) ==>
    (!(e:CL_Term_Term) (k:num).
       CL_Term_Term_bvarsBelow (k + n) e ==> CL_Term_Term_bvarsBelow (k + b) (CL_Term_Term_substAV tau e k))
Proof
  rpt gen_tac >> strip_tac >> Induct
  >> simp [CL_Term_Term_substAV_def, CL_Term_Term_bvarsBelow_def,
           GSYM ADD1, ADD_CLAUSES]
  >- (rpt strip_tac >> IF_CASES_TAC >> simp [CL_Term_Term_bvarsBelow_def]
      >> TRY decide_tac
      >> qmatch_goalsub_rename_tac `CL_Term_Term_liftN k (_ (j - k)) 0`
      >> `CL_Term_Term_bvarsBelow b (tau (j - k))` by
           (first_x_assum irule >> decide_tac)
      >> mp_tac (Q.SPECL [`k`, `tau (j - k)`, `b`, `0`]
                          CL_Semantics_VExprAux_bvarsBelow_liftN)
      >> simp [AC ADD_ASSOC ADD_COMM])
  >> rpt strip_tac
  >> (FIRST
       [qmatch_goalsub_rename_tac `CL_Term_Term_substAV _ tm k`,
        qmatch_goalsub_rename_tac `CL_Term_Term_substAV _ tm (SUC k)`])
  >> qpat_x_assum `!cut. _ ==> CL_Term_Term_bvarsBelow _ (CL_Term_Term_substAV _ tm _)`
       (fn th => mp_tac (Q.SPEC `k` th) >> mp_tac (Q.SPEC `SUC k` th))
  >> simp [ADD_CLAUSES]
QED

(* Lean: ConLeche.Model.holeTau_below  Model_Inductives_BlockHoleGrade.lean:662 *)
Theorem CL_Model_holeTau_below:
  !(k:num) (nP:num) (H:num -> CL_Term_Term).
    (!(m:num). m < k ==> CL_Term_Term_bvarsBelow (nP + 2) (H m)) ==>
    (!(j:num). j < k + nP ==> CL_Term_Term_bvarsBelow (nP + 2) (CL_Semantics_holeTau k H j))
Proof
  rpt strip_tac >> simp [CL_Semantics_holeTau_def]
  >> IF_CASES_TAC >> simp [CL_Term_Term_bvarsBelow_def]
  >> TRY decide_tac
  >> first_x_assum irule >> decide_tac
QED

(* Lean: ConLeche.Model.domsBelow_holeEntsAV  Model_Inductives_BlockHoleGrade.lean:674 *)
Theorem CL_Model_domsBelow_holeEntsAV:
  !(k:num) (nP:num) (H:num -> CL_Term_Term).
    (!(m:num). m < k ==> CL_Term_Term_bvarsBelow (nP + 2) (H m)) ==>
    (!(Fs:CL_Term_Term list) (i:num).
       CL_Semantics_DomsBelow (i + (k + nP)) Fs ==>
       CL_Semantics_DomsBelow (nP + 2 + i) (CL_Semantics_holeEntsAV k H i Fs))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `Fs`
  >> simp [CL_Semantics_DomsBelow_def, CL_Semantics_holeEntsAV_def,
           GSYM ADD1, ADD_CLAUSES]
  >> rpt strip_tac
  >- (qmatch_goalsub_rename_tac `CL_Term_Term_substAV _ tm i`
      >> mp_tac (Q.SPECL [`CL_Semantics_holeTau k H`, `k + nP`, `nP + 2`]
                         CL_Model_bvarsBelow_substAV)
      >> impl_tac >-
           (qpat_x_assum `!m. m < k ==> _` (fn th =>
              ACCEPT_TAC (MP (Q.SPECL [`k`, `nP`, `H`] CL_Model_holeTau_below) th)))
      >> disch_then (qspecl_then [`tm`, `i`] mp_tac)
      >> simp [AC ADD_ASSOC ADD_COMM])
  >> qmatch_goalsub_rename_tac `CL_Semantics_holeEntsAV _ _ (SUC i) fs0`
  >> qpat_x_assum `!i. _ ==> CL_Semantics_DomsBelow _ (CL_Semantics_holeEntsAV _ _ i fs0)`
       (qspec_then `SUC i` mp_tac)
  >> simp [ADD_CLAUSES]
QED

(* Lean: ConLeche.Model.holeTmAV_below  Model_Inductives_BlockHoleGrade.lean:691 *)
Theorem CL_Model_holeTmAV_below:
  !(u:num) (m:num) (nP:num) (Is:CL_Term_Term list).
    CL_Semantics_DomsBelow nP Is ==> CL_Term_Term_bvarsBelow (nP + 2) (CL_Semantics_holeTmAV u m Is)
Proof
  rpt strip_tac >> PURE_REWRITE_TAC [CL_Semantics_holeTmAV_def]
  >> `CL_Semantics_DomsBelow (nP + 2) (CL_Semantics_liftFields 2 0 Is)` by
       (mp_tac (Q.SPECL [`2`, `Is`, `0`, `nP`] CL_Semantics_DomsBelow_liftFields) >> simp [])
  >> irule CL_Semantics_mkLamsAV_below
  >> simp [CL_Term_Term_bvarsBelow_def]
  >> conj_tac
  >- (irule CL_Semantics_projNV_below
      >> simp [CL_Term_Term_bvarsBelow_def, CL_Semantics_liftFields_length]
      >> TRY decide_tac)
  >> mp_tac (Q.SPECL [`u`, `CL_Semantics_liftFields 2 0 Is`, `nP + 2`]
                       CL_Semantics_mkTowerGo_below)
  >> simp []
QED

(* Lean: ConLeche.Model.LfpDatum.holeChains_below  Model_Inductives_BlockHoleGrade.lean:709 *)
Theorem CL_Model_LfpDatum_holeChains_below:
  !(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (nP:num).
    (!(m:num). m < D.k ==> CL_Semantics_DomsBelow nP (D.ids m psi)) ==>
    (!(c:num).
       (!(j:num).
          j < D.nctors c ==>
          CL_Semantics_DomsBelow (nP + D.k) (D.fields psi c j) /\
          (!(e:CL_Term_Term).
             MEM e (D.resIdx psi c j) ==> CL_Term_Term_bvarsBelow (nP + D.k + LENGTH (D.fields psi c j)) e) /\
          LENGTH (D.resIdx psi c j) = LENGTH (D.ids c psi)) ==>
       (!(chain:CL_Term_Term list).
          MEM chain (CL_Model_LfpDatum_holeChains D psi c) ==> CL_Semantics_DomsBelow (nP + 2) chain))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac
  >> `!m. m < D.k ==> CL_Term_Term_bvarsBelow (nP + 2) (CL_Model_LfpDatum_holeTm D psi m)` by
       (rw [CL_Model_LfpDatum_holeTm_def] >> irule CL_Model_holeTmAV_below >> simp [])
  >> simp [CL_Model_LfpDatum_holeChains_def, CL_Semantics_holeChs_def,
           CL_Semantics_termChs_def, LENGTH_COUNT_LIST, MEM_MAP, MEM_COUNT_LIST]
  >> rpt strip_tac
  >> qpat_x_assum `!j. j < D.nctors c ==> _` (drule_then strip_assume_tac)
  >> simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM, EL_MAP, EL_COUNT_LIST, LENGTH_COUNT_LIST]
  >> irule CL_Semantics_DomsBelow_append_idxEq
  >> conj_tac
  >- (simp [CL_Semantics_holeEqsAV_def, MEM_MAP, MEM_COUNT_LIST, CL_Semantics_holeEntsAV_length]
      >> rpt strip_tac >> simp []
      >- (qmatch_goalsub_rename_tac `CL_List_getD (D.resIdx psi c j) l _`
          >> `l < LENGTH (D.resIdx psi c j)` by fs []
          >> `MEM (CL_List_getD (D.resIdx psi c j) l CL_Term_instInhabitedTerm)
                   (D.resIdx psi c j)` by
               (simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM]
                >> REWRITE_TAC [MEM_EL] >> qexists_tac `l` >> simp [])
          >> mp_tac (Q.SPECL [`CL_Semantics_holeTau D.k (CL_Model_LfpDatum_holeTm (D:'V CL_Model_LfpDatum) psi)`,
                              `(D:'V CL_Model_LfpDatum).k + nP`, `nP + 2`] CL_Model_bvarsBelow_substAV)
          >> impl_tac >-
               (qpat_x_assum `!m. m < D.k ==> CL_Term_Term_bvarsBelow _ _` (fn th =>
                  ACCEPT_TAC (MP (Q.SPECL [`(D:'V CL_Model_LfpDatum).k`, `nP`, `CL_Model_LfpDatum_holeTm (D:'V CL_Model_LfpDatum) psi`]
                                          CL_Model_holeTau_below) th)))
          >> disch_then (qspecl_then
               [`CL_List_getD ((D:'V CL_Model_LfpDatum).resIdx psi c j) l CL_Term_instInhabitedTerm`,
                `LENGTH ((D:'V CL_Model_LfpDatum).fields psi c j)`] mp_tac)
          >> qpat_x_assum `!e. MEM e (D.resIdx psi c j) ==> _`
               (qspec_then `CL_List_getD ((D:'V CL_Model_LfpDatum).resIdx psi c j) l CL_Term_instInhabitedTerm` mp_tac)
          >> `LENGTH (D.fields psi c j) + (D.k + nP) =
              nP + D.k + LENGTH (D.fields psi c j)` by decide_tac
          >> `LENGTH (D.fields psi c j) + (nP + 2) =
              nP + (LENGTH (D.fields psi c j) + 2)` by decide_tac
          >> PURE_ASM_REWRITE_TAC [] >> tautLib.TAUT_TAC)
      >> irule CL_Semantics_projNV_below
      >> simp [CL_Term_Term_bvarsBelow_def]
      >> TRY decide_tac)
  >> (qpat_x_assum `!m. m < D.k ==> CL_Term_Term_bvarsBelow _ _` (fn th =>
        mp_tac (Q.SPECL [`(D:'V CL_Model_LfpDatum).fields psi c j`, `0`]
                  (MP (Q.SPECL [`(D:'V CL_Model_LfpDatum).k`, `nP`,
                               `CL_Model_LfpDatum_holeTm (D:'V CL_Model_LfpDatum) psi`]
                                CL_Model_domsBelow_holeEntsAV) th)))
      >> PURE_REWRITE_TAC [ADD_CLAUSES]
      >> disch_then match_mp_tac
      >> `D.k + nP = nP + D.k` by decide_tac
      >> PURE_ASM_REWRITE_TAC [])
QED
