Theory CL3_Model_Env_BlockLfp_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetModel_Ops CLT_SetTheory_Core CL_Semantics_Interp_1 CL_Semantics_Sat_1
  CLT_Semantics_Sat CLT_Kernel_Name CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.holeFam  Model_Env_BlockLfp.lean:75 *)
Definition CL_Model_holeFam_def:
  (CL_Model_holeFam : 'V CL_SetTheory_ops -> (num -> 'V) -> CL_Term_Term list -> ('V list -> 'V) -> 'V)
    (L:'V CL_SetTheory_ops)
    (rho:num -> 'V)
    []
    (g:'V list -> 'V) =
    g [] /\
  (CL_Model_holeFam : 'V CL_SetTheory_ops -> (num -> 'V) -> CL_Term_Term list -> ('V list -> 'V) -> 'V)
    (L:'V CL_SetTheory_ops)
    (rho:num -> 'V)
    ((FF:CL_Term_Term) :: (Fs:CL_Term_Term list))
    (g:'V list -> 'V) =
    CL_SetModel_lamV L (CL_Semantics_interp L rho FF)
      (\(a:'V). CL_Model_holeFam L (CL_Semantics_cons a rho) Fs (\(ass:'V list). g (a :: ass)))
End

(* Lean: ConLeche.Model.shiftE_one_succ  Model_Env_BlockLfp.lean:84 *)
Theorem CL_Model_shiftE_one_succ:
  !(n:num) (rho:num -> 'V).
    CL_Semantics_shiftE n 0 (\(j:num). rho (j + 1)) = CL_Semantics_shiftE (n + 1) 0 rho
Proof
  rpt gen_tac >> PURE_REWRITE_TAC [CL_Semantics_shiftE_def, prim_recTheory.NOT_LESS_0,
                    COND_CLAUSES, ADD_ASSOC] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >> REFL_TAC
QED

(* Lean: ConLeche.Model.frameIdx_concat  Model_Env_BlockLfp.lean:89 *)
Theorem CL_Model_frameIdx_concat:
  !(n:num) (rho:num -> 'V).
    CL_Semantics_frameIdx (n + 1) rho = CL_Semantics_frameIdx n (\(j:num). rho (j + 1)) ++ [rho 0]
Proof
  rpt gen_tac >> PURE_REWRITE_TAC [GSYM ADD1, CL_Semantics_frameIdx_def,
                    COUNT_LIST_SNOC, SNOC_APPEND, MAP_APPEND] >>
  SIMP_TAC bool_ss [MAP, SUC_SUB1, SUB_EQUAL_0, SUB_0, APPEND_11] >>
  irule MAP_CONG >> simp [MEM_COUNT_LIST] >>
  rpt strip_tac >> AP_TERM_TAC >> decide_tac
QED

Theorem blockLfp_consList_append[local]:
  !xs ys (rho:num -> 'V).
    CL_Semantics_consList (xs ++ ys) rho =
    CL_Semantics_consList ys (CL_Semantics_consList xs rho)
Proof
  Induct >> simp [CL_Semantics_consList_def]
QED

Theorem blockLfp_consList_frameIdx[local]:
  !n (rho:num -> 'V).
    CL_Semantics_consList (CL_Semantics_frameIdx n rho)
      (CL_Semantics_shiftE n 0 rho) = rho
Proof
  Induct
  >- simp [CL_Semantics_frameIdx_def, COUNT_LIST_SNOC, CL_Semantics_consList_def,
           CL_Semantics_shiftE_def, FUN_EQ_THM] >>
  simp [ADD1, CL_Model_frameIdx_concat, Once (GSYM CL_Model_shiftE_one_succ),
        blockLfp_consList_append, CL_Semantics_consList_def, FUN_EQ_THM] >>
  rpt gen_tac >> rename1 `CL_Semantics_cons _ _ i = _` >>
  Cases_on `i` >> simp [CL_Semantics_cons_def, GSYM ADD1]
QED

Theorem blockLfp_spineFit_append[local]:
  !Fs1 as1 Fs2 as2 (L:'V CL_SetTheory_ops) rho.
    CL_Semantics_SpineFit L rho Fs1 as1 ==>
    CL_Semantics_SpineFit L (CL_Semantics_consList as1 rho) Fs2 as2 ==>
    CL_Semantics_SpineFit L rho (Fs1 ++ Fs2) (as1 ++ as2)
Proof
  Induct_on `Fs1` >> Cases_on `as1` >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.spineFit_frameIdx_of_sat_len  Model_Env_BlockLfp.lean:101 *)
Theorem CL_Model_spineFit_frameIdx_of_sat_len:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (Ds:CL_Term_Term list) (rho:num -> 'V).
       LENGTH Ds = n ==>
       CL_Semantics_Sat L (REVERSE Ds) rho ==>
       CL_Semantics_SpineFit L (CL_Semantics_shiftE (LENGTH Ds) 0 rho) Ds
         (CL_Semantics_frameIdx (LENGTH Ds) rho))
Proof
  gen_tac >> disch_tac >> Induct_on `n`
  >- (rpt strip_tac >>
      gvs [CL_Semantics_frameIdx_def, COUNT_LIST_SNOC, CL_Semantics_SpineFit_def]) >>
  rpt strip_tac >> qspec_then `Ds` strip_assume_tac SNOC_CASES >>
  gvs [SNOC_APPEND, REVERSE_APPEND] >>
  rename1 `CL_Semantics_Sat L (D :: REVERSE Ds) rho` >>
  `CL_Semantics_Sat L (REVERSE Ds) (\j. rho (j + 1))` by
    metis_tac [CL_Semantics_Sat_tail] >>
  `L.Mem (rho 0) (CL_Semantics_interp L (\j. rho (j + 1)) D)` by
    (qpat_x_assum `CL_Semantics_Sat L (D :: REVERSE Ds) rho`
      (mp_tac o REWRITE_RULE [CL_Semantics_Sat_def]) >>
     disch_then (qspecl_then [`0`, `D`] mp_tac) >> simp [oEL_def]) >>
  simp [ADD1, CL_Model_frameIdx_concat, Once (GSYM CL_Model_shiftE_one_succ)] >>
  irule blockLfp_spineFit_append >>
  simp [blockLfp_consList_frameIdx, CL_Semantics_SpineFit_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.spineFit_frameIdx_of_sat  Model_Env_BlockLfp.lean:122 *)
Theorem CL_Model_spineFit_frameIdx_of_sat:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Ds:CL_Term_Term list) (sigma:num -> 'V).
       CL_Semantics_Sat L (REVERSE Ds) sigma ==>
       CL_Semantics_SpineFit L (CL_Semantics_shiftE (LENGTH Ds) 0 sigma) Ds
         (CL_Semantics_frameIdx (LENGTH Ds) sigma))
Proof
  metis_tac [CL_Model_spineFit_frameIdx_of_sat_len]
QED

(* Lean: ConLeche.Model.LfpDatum  Model_Env_BlockLfp.lean:131 *)
Datatype:
  CL_Model_LfpDatum = <|
    names : CL_Name list ;
    k : num ;
    N : num ;
    w : (CL_Name -> num) -> num ;
    params : (CL_Name -> num) -> CL_Term_Term list ;
    pars : num -> (CL_Name -> num) -> CL_Term_Term list ;
    ids : num -> (CL_Name -> num) -> CL_Term_Term list ;
    u : num -> (CL_Name -> num) -> num ;
    Phi : (CL_Name -> num) -> (num -> 'V) -> (num -> 'V) -> num -> 'V ;
    inj : (CL_Name -> num) -> num -> num -> 'V list -> 'V ;
    nctors : num -> num ;
    ctorName : num -> num -> CL_Name ;
    fields : (CL_Name -> num) -> num -> num -> CL_Term_Term list ;
    resIdx : (CL_Name -> num) -> num -> num -> CL_Term_Term list
  |>
End

(* Lean: ConLeche.Model.LfpDatum.member  Model_Env_BlockLfp.lean:174 *)
Definition CL_Model_LfpDatum_member_def:
  (CL_Model_LfpDatum_member : 'V CL_Model_LfpDatum -> num -> CL_Name) (D:'V CL_Model_LfpDatum) (mm:num) =
    CL_List_getD D.names mm CL_Name_anonymous
End
