Theory CL3_Model_Inductives_SumKit_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_Kernel_Env CLT_Kernel_Expr CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CL_Semantics_Tower_TowerKit_1 CL_Model_OpenedCtx_1 CLT_Semantics_Interp CL_Semantics_Sat_1
  CLT_Semantics_WellDenoted CLT_Semantics_Tower_TowerKit CLT_Kernel_Level CLT_Semantics_Sat CLT_Model_Currency
  CLT_SetTheory_Derive_TypeU CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Model_IndTele_1
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_StructRecKit_1
  CL3_Model_Inductives_StructRecKit_2 CL3_Model_Inductives_SumKit_1 CL3_Model_Inductives_SumKit_2
  CL3_Model_Inductives_SumKit_3 CL3_Model_Inductives_SumKit_4 CL3_Model_Inductives_SumKit_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.ctorDataList  Model_Inductives_SumKit.lean:796 *)
Definition CL_Model_ctorDataList_def:
  (CL_Model_ctorDataList : (num -> (CL_Name -> num) -> CL_Term_Term list) -> (num -> (CL_Name -> num) -> CL_Term_Term list) -> (CL_Name -> num) -> (CL_ConstantVal # num) list -> num -> (CL_Name # (num # (CL_Term_Term list # CL_Term_Term list))) list)
    (dsF:num -> (CL_Name -> num) -> CL_Term_Term list)
    (esF:num -> (CL_Name -> num) -> CL_Term_Term list)
    (psi:CL_Name -> num)
    []
    _ =
    [] /\
  (CL_Model_ctorDataList : (num -> (CL_Name -> num) -> CL_Term_Term list) -> (num -> (CL_Name -> num) -> CL_Term_Term list) -> (CL_Name -> num) -> (CL_ConstantVal # num) list -> num -> (CL_Name # (num # (CL_Term_Term list # CL_Term_Term list))) list)
    (dsF:num -> (CL_Name -> num) -> CL_Term_Term list)
    (esF:num -> (CL_Name -> num) -> CL_Term_Term list)
    (psi:CL_Name -> num)
    ((c:CL_ConstantVal # num) :: (cs:(CL_ConstantVal # num) list))
    (j:num) =
    ((FST c).name, (SND c, (dsF j psi, esF j psi))) :: CL_Model_ctorDataList dsF esF psi cs (j + 1)
End

(* Lean: ConLeche.Model.ctorDataList_getElem?  Model_Inductives_SumKit.lean:803 *)
Theorem CL_Model_ctorDataList_getElemQ:
  !(dsF:num -> (CL_Name -> num) -> CL_Term_Term list) (esF:num -> (CL_Name -> num) -> CL_Term_Term list) (psi:CL_Name -> num) (cs:(CL_ConstantVal # num) list) (j:num) (i:num).
    oEL i (CL_Model_ctorDataList dsF esF psi cs j) =
      OPTION_MAP (\(c:CL_ConstantVal # num). ((FST c).name, (SND c, (dsF (j + i) psi, esF (j + i) psi))))
        (oEL i cs)
Proof
  ntac 3 gen_tac >> Induct >> simp [CL_Model_ctorDataList_def, oEL_def] >>
  gen_tac >> Cases_on `i` >> simp [CL_Model_ctorDataList_def, oEL_def] >>
  first_x_assum (qspecl_then [`j + 1`,`n`] mp_tac) >>
  `j + 1 + n = j + SUC n` by decide_tac >> simp []
QED

(* Lean: ConLeche.Model.ctorDataList_params  Model_Inductives_SumKit.lean:813 *)
Theorem CL_Model_ctorDataList_params:
  !(dsF:num -> (CL_Name -> num) -> CL_Term_Term list) (esF:num -> (CL_Name -> num) -> CL_Term_Term list) (psi1:CL_Name -> num) (psi2:CL_Name -> num) (cs:(CL_ConstantVal # num) list) (j:num).
    (!(i:num). i < LENGTH cs ==> dsF (j + i) psi1 = dsF (j + i) psi2 /\ esF (j + i) psi1 = esF (j + i) psi2) ==>
    CL_Model_ctorDataList dsF esF psi1 cs j = CL_Model_ctorDataList dsF esF psi2 cs j
Proof
  ntac 4 gen_tac >> Induct >- simp [CL_Model_ctorDataList_def] >>
  rpt gen_tac >> disch_tac >>
  `dsF j psi1 = dsF j psi2 /\ esF j psi1 = esF j psi2` by
    (first_x_assum (qspec_then `0` mp_tac) >> simp []) >>
  simp [CL_Model_ctorDataList_def] >> first_x_assum irule >>
  rpt gen_tac >> disch_tac >>
  `j + 1 + i = j + SUC i` by decide_tac >>
  first_x_assum (qspec_then `SUC i` mp_tac) >> simp []
QED

(* Lean: ConLeche.Model.CtorFactsAt  Model_Inductives_SumKit.lean:829 *)
Definition CL_Model_CtorFactsAt_def:
  (CL_Model_CtorFactsAt : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Name -> CL_Name list -> num -> num -> CL_Level -> bool -> bool -> (num -> CL_Expr list) -> (num -> (CL_Name -> num) -> CL_Term_Term list) -> (num -> (CL_Name -> num) -> CL_Term_Term list) -> (num -> num option list) -> num -> CL_ConstantVal # num -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (TT:CL_Name)
    (lps:CL_Name list)
    (nP:num)
    (nIdx:num)
    (resSort:CL_Level)
    (isProp:bool)
    (large:bool)
    (idxF:num -> CL_Expr list)
    (dsF:num -> (CL_Name -> num) -> CL_Term_Term list)
    (esF:num -> (CL_Name -> num) -> CL_Term_Term list)
    (srcsF:num -> num option list)
    (j:num)
    (ctor:CL_ConstantVal # num) <=>
    CL_Env_findQ env (FST ctor).name = SOME (CL_ConstantInfo_ctorInfo (FST ctor) nP (SND ctor) TT) /\
    (FST ctor).levelParams = lps /\
    CL_Model_CtorDataI L env m TT lps (FST ctor) nP (SND ctor) nIdx resSort isProp large (idxF j) (dsF j)
      (esF j)
      (srcsF j)
End

(* Lean: ConLeche.Model.formerWalksS  Model_Inductives_SumKit.lean:847 *)
Theorem CL_Model_formerWalksS:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(cvT:CL_ConstantVal) (nP:num) (resSort:CL_Level) (pps:(CL_Name -> num) -> CL_Term_Term list).
          CL_Model_FormerData L env m cvT nP resSort pps ==>
          (!(Fss:(CL_Name -> num) -> CL_Term_Term list list).
             (!(psi:CL_Name -> num) (rho:num -> 'V).
                CL_Semantics_Sat L (REVERSE (pps psi)) rho ==>
                CL_Semantics_SumFieldsOkB L (CL_Level_eval psi resSort) rho (Fss psi)) ==>
             (!(psi:CL_Name -> num) (rho:num -> 'V).
                CL_Semantics_ParamsOkS L (CL_Level_eval psi resSort) rho (Fss psi) (pps psi)))))
Proof
  rpt strip_tac >> fs [CL_Model_FormerData_def] >>
  qabbrev_tac `ps = pps psi` >>
  qabbrev_tac `w = CL_Level_eval psi resSort` >>
  qabbrev_tac `R = CL_Term_Term_sort w` >>
  qabbrev_tac `TT = CL_Semantics_mkPisAV ps R` >>
  `LENGTH ps = nP` by (unabbrev_all_tac >> simp []) >>
  `CL_Model_PiTeleAV nP TT (REVERSE ps) R` by
    (irule CL_Model_piTeleAV_of_stripPisAV >>
     qunabbrev_tac `TT` >>
     Q.SPECL_THEN [`ps`,`R`] mp_tac CL_Model_stripPisAV_mkPisAV >> simp []) >>
  qpat_assum `CL_SetTheory L` (fn h =>
    Q.SPECL_THEN [`nP`,`TT`,`REVERSE ps`,`R`] mp_tac
      (MATCH_MP CL_Model_piTeleAV_graded h)) >>
  simp [] >> disch_then (qspec_then `[]` mp_tac) >>
  impl_tac >- (unabbrev_all_tac >> simp []) >>
  simp [] >> strip_tac >>
  `!i. i < nP ==> ?p. oEL i ps = SOME p /\
      p = CL_List_getD (REVERSE ps) (nP - 1 - i) CL_Term_instInhabitedTerm` by
    (rpt strip_tac >> qexists_tac `EL i ps` >> simp [oEL_THM] >>
     Q.SPECL_THEN [`ps`,`nP`] mp_tac CL_Model_getD_reverse_of_peel >> simp [] >>
     disch_then (qspec_then `i` mp_tac) >> simp [oEL_EQ_EL]) >>
  `!r. CL_Semantics_Sat L (REVERSE ps) r ==>
       CL_Semantics_ParamsOkS L w r (Fss psi) []` by
    (qunabbrev_tac `ps` >> qunabbrev_tac `w` >> simp [CL_Semantics_ParamsOkS_def]) >>
  `!r d ds. MEM d ps ==> CL_Model_WellDenotedTy L r d ==>
      (!a. L.Mem a (CL_Semantics_interp L r d) ==>
           CL_Semantics_ParamsOkS L w (CL_Semantics_cons a r) (Fss psi) ds) ==>
      CL_Semantics_ParamsOkS L w r (Fss psi) (d::ds)` by
    simp [CL_Semantics_ParamsOkS_def, CL_Model_WellDenotedTy_def] >>
  qpat_assum `CL_SetTheory L` (fn h =>
    Q.SPECL_THEN [`\r ds. CL_Semantics_ParamsOkS L w r (Fss psi) ds`,
      `nP`,`REVERSE ps`,`ps`] mp_tac (MATCH_MP CL_Model_hereditaryWalk h)) >>
  simp [] >> disch_then (qspec_then `0` mp_tac) >> simp [] >>
  `DROP nP (REVERSE ps) = []` by simp [] >>
  disch_then (qspec_then `rho` mp_tac) >> simp [CL_Semantics_Sat_nil]
QED

(* Lean: ConLeche.Model.frameIdx_consList  Model_Inductives_SumKit.lean:903 *)
Theorem CL_Model_frameIdx_consList:
  !(nIdx:num) (is:'V list).
    LENGTH is = nIdx ==> (!(X:num -> 'V). CL_Semantics_frameIdx nIdx (CL_Semantics_consList is X) = is)
Proof
  rpt strip_tac >>
  simp [CL_Semantics_frameIdx_def, LIST_EQ_REWRITE, LENGTH_COUNT_LIST] >>
  rpt strip_tac >>
  simp [EL_MAP, LENGTH_COUNT_LIST, EL_COUNT_LIST] >>
  `nIdx - 1 - x < LENGTH is` by decide_tac >>
  simp [CL_Model_consList_apply_lt] >>
  `LENGTH is - 1 - (nIdx - 1 - x) = x` by decide_tac >>
  simp [oEL_THM, CLT_PreludeTheory.CL_Option_getD_def]
QED
