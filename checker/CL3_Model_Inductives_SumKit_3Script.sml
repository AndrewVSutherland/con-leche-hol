Theory CL3_Model_Inductives_SumKit_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Prelude CLT_Term_Syntax
  CLT_Verify_Denote_VClosed CLT_SetModel_Ops CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_SetTheory_Core
  CL_Semantics_WellDenoted_1 CL_Semantics_Interp_1 CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Graphs
  CL_SetModel_Ops_3 CL_SetTheory_Derive_Graphs_1 CL_SetModel_Ops_2 CLT_SetTheory_Derive_TypeU
  CLT_Semantics_Tower_TowerKit CLT_Semantics_Sat CLT_Model_Currency CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Verify_Denote_Lemmas CLT_Verify_Denote CLT_Kernel_Level CLT_SetTheory_Derive_Univ
  CL_Semantics_Sat_1 CLT_Model_Env_EnvModel CLT3_Kernel_Inductives_StructParts CLT_Kernel_ExprOps
  CL3_Term_Syntax_1 CL3_Term_Syntax_2 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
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
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3
  CL3_Model_Install_4 CL3_Model_Install_5 CL3_Model_Install_6 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2
  CL3_Model_Inductives_SumKit_1 CL3_Model_Inductives_SumKit_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.bvarsBelow_mkAppN_inv  Model_Inductives_SumKit.lean:78 *)
Theorem CL_Model_bvarsBelow_mkAppN_inv:
  !(k:num) (ass:CL_Term_Term list) (f:CL_Term_Term).
    CL_Term_Term_bvarsBelow k (CL_Term_Term_mkAppN f ass) ==>
    CL_Term_Term_bvarsBelow k f /\ (!(a:CL_Term_Term). MEM a ass ==> CL_Term_Term_bvarsBelow k a)
Proof
  gen_tac >> Induct_on `ass` >> simp [CL_Term_Term_mkAppN_def] >>
  rpt gen_tac >> disch_tac >>
  first_x_assum (qspec_then `CL_Term_Term_app f h` mp_tac) >>
  simp [CL_Term_Term_bvarsBelow_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.WellDenoted.mkAppN_inv  Model_Inductives_SumKit.lean:90 *)
Theorem CL_Model_WellDenoted_mkAppN_inv:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (args:CL_Term_Term list) (f:CL_Term_Term).
       CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN f args) ==>
       CL_Semantics_WellDenoted L rho f /\
       (!(a:CL_Term_Term). MEM a args ==> CL_Semantics_WellDenoted L rho a))
Proof
  rpt (gen_tac ORELSE disch_tac) >> pop_assum mp_tac >> qid_spec_tac `f` >>
  Induct_on `args` >> simp [CL_Term_Term_mkAppN_def] >>
  rpt gen_tac >> disch_tac >>
  first_x_assum (qspec_then `CL_Term_Term_app f h` mp_tac) >>
  simp [CL_Semantics_WellDenoted_app] >> metis_tac []
QED

Theorem interp_spine_pt:
  !L. CL_SetTheory L ==> !rho args f.
    CL_Semantics_interp L rho f = CL_SetTheory_pt L ==>
    CL_Semantics_interp L rho (CL_Term_Term_mkAppN f args) = CL_SetTheory_pt L
Proof
  rpt (gen_tac ORELSE disch_tac) >> pop_assum mp_tac >> qid_spec_tac `f` >>
  Induct_on `args` >> simp [CL_Term_Term_mkAppN_def] >>
  metis_tac [CL_Semantics_interp_def, CL_SetTheory_app_pt]
QED

(* Lean: ConLeche.Model.spineFit_of_wellDenoted_lams  Model_Inductives_SumKit.lean:104 *)
Theorem CL_Model_spineFit_of_wellDenoted_lams:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(b:CL_Term_Term) (args:CL_Term_Term list) (ds:CL_Term_Term list) (sigma:num -> 'V) (rho:num -> 'V) (f:CL_Term_Term).
       LENGTH args <= LENGTH ds ==>
       CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN f args) ==>
       CL_Semantics_interp L rho (CL_Term_Term_mkAppN f args) <> CL_SetTheory_pt L ==>
       CL_Semantics_interp L rho f = CL_Semantics_interp L sigma (CL_Semantics_mkLamsAV ds b) ==>
       CL_Semantics_SpineFit L sigma (TAKE (LENGTH args) ds) (MAP (CL_Semantics_interp L rho) args))
Proof
  gen_tac >> disch_tac >> gen_tac >> Induct_on `args`
  >- simp [CL_Semantics_SpineFit_def] >>
  gen_tac >> Cases_on `ds` >>
  simp [CL_Term_Term_mkAppN_def, CL_Semantics_SpineFit_def] >>
  rpt gen_tac >> rpt disch_tac >>
  rename1 `CL_Semantics_interp L rho f = _` >>
  rename1 `CL_Semantics_SpineFit L _ (TAKE _ ds) _` >>
  rename1 `L.Mem (CL_Semantics_interp L rho a) (CL_Semantics_interp L sigma d)` >>
  `CL_Semantics_interp L rho f <> CL_SetTheory_pt L` by
    metis_tac [interp_spine_pt, CL_Semantics_interp_def, CL_SetTheory_app_pt] >>
  `CL_SetModel_AppliesTo L (CL_Semantics_interp L rho f) (CL_Semantics_interp L rho a)` by
    (drule_all CL_Model_WellDenoted_mkAppN_inv >> simp [CL_Semantics_WellDenoted_app]) >>
  qabbrev_tac `D = CL_Semantics_interp L sigma d` >>
  qabbrev_tac `B = \x. CL_Semantics_interp L (CL_Semantics_cons x sigma) (CL_Semantics_mkLamsAV ds b)` >>
  `CL_Semantics_interp L rho f = CL_SetModel_lamV L D B` by
    fs [Abbr `D`, Abbr `B`, CL_Semantics_mkLamsAV_def, CL_Semantics_interp_def] >>
  `L.Mem (CL_Semantics_interp L rho a) D` by
    (`CL_SetModel_lamV L D B = CL_SetTheory_graph L B D` by
       metis_tac [CL_SetModel_lamV_eq_graph] >>
     metis_tac [CL_SetModel_appliesTo_graph]) >>
  simp [] >>
  `CL_Semantics_interp L rho (CL_Term_Term_app f a) = B (CL_Semantics_interp L rho a)` by
    simp [CL_Semantics_interp_def, CL_SetModel_app_lamV] >>
  qpat_x_assum `!ds sigma rho f. _` (qspecl_then [`ds`,
    `CL_Semantics_cons (CL_Semantics_interp L rho a) sigma`, `rho`,
    `CL_Term_Term_app f a`] mp_tac) >>
  fs [Abbr `B`]
QED

(* Lean: ConLeche.Model.IsTy_body_of_mkPisAV  Model_Inductives_SumKit.lean:145 *)
Theorem CL_Model_IsTy_body_of_mkPisAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:CL_Term_Term) (ds:CL_Term_Term list) (rho:num -> 'V) (vs:'V list).
       CL_Semantics_WellDenoted L rho (CL_Semantics_mkPisAV ds R) ==>
       CL_SetTheory_IsTy L (CL_Semantics_interp L rho (CL_Semantics_mkPisAV ds R)) ==>
       CL_Semantics_SpineFit L rho ds vs ==>
       CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_consList vs rho) R))
Proof
  gen_tac >> disch_tac >> gen_tac >> Induct_on `ds` >>
  rpt gen_tac >> Cases_on `vs` >> simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def,
     CL_Semantics_mkPisAV_def, CL_Semantics_WellDenoted_pi] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.IsTy_body_of_sat  Model_Inductives_SumKit.lean:160 *)
Theorem CL_Model_IsTy_body_of_sat:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:CL_Term_Term) (ds:CL_Term_Term list) (sigma:num -> 'V).
       (!(rho:num -> 'V). CL_Model_WellDenotedTy L rho (CL_Semantics_mkPisAV ds R)) ==>
       CL_Semantics_Sat L (REVERSE ds) sigma ==>
       CL_SetTheory_IsTy L (CL_Semantics_interp L sigma R))
Proof
  rpt strip_tac >>
  drule CL_Model_spineFit_of_sat >>
  disch_then (qspecl_then [`ds`, `[]`, `sigma`] mp_tac) >>
  simp [] >> strip_tac >>
  drule CL_Model_IsTy_body_of_mkPisAV >>
  disch_then (qspecl_then [`R`, `ds`, `\j. sigma (j + LENGTH ds)`,
     `MAP sigma (REVERSE (COUNT_LIST (LENGTH ds)))`] mp_tac) >>
  qpat_x_assum `!rho. CL_Model_WellDenotedTy L rho _`
    (qspec_then `\j. sigma (j + LENGTH ds)` mp_tac) >>
  simp [CL_Model_WellDenotedTy_def, CL_Model_consList_range_reverse]
QED

(* Lean: ConLeche.Model.DenoteSpine.cons_mono  Model_Inductives_SumKit.lean:171 *)
Theorem CL_Model_DenoteSpine_cons_mono:
  !(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
    CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
    (!(psi:CL_Name -> num) (d:num) (ass:CL_Expr list) (vs:CL_Term_Term list).
       (!(a:CL_Expr). MEM a ass ==> CL_Verify_ConstsBound env a) ==>
       CL_Verify_DenoteSpine acval env psi d ass vs ==>
       CL_Verify_DenoteSpine (CL_Verify_acvalWith acval (CL_ConstantInfo_name c0) A)
         <| consts := (c0 :: env.consts) ; tables := env.tables |>
         psi
         d
         ass
         vs)
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> gen_tac >>
  `!ass vs. CL_Verify_DenoteSpine acval env psi d ass vs ==>
    (!a. MEM a ass ==> CL_Verify_ConstsBound env a) ==>
    CL_Verify_DenoteSpine (CL_Verify_acvalWith acval (CL_ConstantInfo_name c0) A)
      <| consts := c0 :: env.consts; tables := env.tables |> psi d ass vs`
    suffices_by metis_tac [] >>
  ho_match_mp_tac CL_Verify_DenoteSpine_ind >> simp [CL_Verify_DenoteSpine_nil] >>
  rpt strip_tac >> irule CL_Verify_DenoteSpine_cons >>
  metis_tac [CL_Model_denote_cons_mono]
QED

(* Lean: ConLeche.Model.consList_params_apply  Model_Inductives_SumKit.lean:184 *)
Theorem CL_Model_consList_params_apply:
  !(nP:num) (rho:num -> 'V) (X:num -> 'V) (i:num).
    i < nP ==> CL_Semantics_consList (MAP rho (REVERSE (COUNT_LIST nP))) X i = rho i
Proof
  rpt strip_tac >>
  `nP - 1 - i < nP /\ PRE (nP - (nP - 1 - i)) = i` by
    (simp [PRE_SUB1] >> decide_tac) >>
  simp [CL_Model_consList_apply_lt, oEL_THM, LENGTH_COUNT_LIST, EL_MAP,
        EL_REVERSE, EL_COUNT_LIST, CL_Option_getD_def, GSYM ADD1]
QED

(* Lean: ConLeche.Model.firstIdx  Model_Inductives_SumKit.lean:198 *)
Definition CL_Model_firstIdx_def:
  (CL_Model_firstIdx : CL_Expr -> CL_Expr list -> num option) (x:CL_Expr) [] = NONE /\
  (CL_Model_firstIdx : CL_Expr -> CL_Expr list -> num option) (x:CL_Expr)
    ((a:CL_Expr) :: (ass:CL_Expr list)) =
    (if a = x then SOME 0 else OPTION_MAP (\(x1:num). x1 + 1) (CL_Model_firstIdx x ass))
End

(* Lean: ConLeche.Model.firstIdx_some  Model_Inductives_SumKit.lean:203 *)
Theorem CL_Model_firstIdx_some:
  !(l:CL_Expr list) (x:CL_Expr) (i:num). CL_Model_firstIdx x l = SOME i ==> oEL i l = SOME x
Proof
  Induct >> simp [CL_Model_firstIdx_def] >> rpt gen_tac >>
  IF_CASES_TAC >> simp [oEL_def, GSYM ADD1] >> Cases_on `CL_Model_firstIdx x l` >>
  simp [oEL_def, GSYM ADD1] >> metis_tac []
QED

(* Lean: ConLeche.Model.firstIdx_of_mem  Model_Inductives_SumKit.lean:215 *)
Theorem CL_Model_firstIdx_of_mem:
  !(l:CL_Expr list) (x:CL_Expr). MEM x l ==> (?(i:num). CL_Model_firstIdx x l = SOME i)
Proof
  Induct >> simp [CL_Model_firstIdx_def] >> rpt gen_tac >>
  IF_CASES_TAC >> simp [] >> metis_tac [OPTION_MAP_DEF]
QED

(* Lean: ConLeche.Model.srcsOf  Model_Inductives_SumKit.lean:226 *)
Definition CL_Model_srcsOf_def:
  (CL_Model_srcsOf : CL_Expr list -> CL_Expr list -> CL_Level list -> num -> num option list)
    (xFvs:CL_Expr list)
    (idxArgs:CL_Expr list)
    (sorts:CL_Level list)
    (nF:num) =
    MAP
      (\(j:num).
         if CL_Level_isEquiv (CL_List_getD sorts j CL_Level_zero) CL_Level_zero = SOME T then
           NONE
         else
           CL_Model_firstIdx (CL_List_getD xFvs j CL_instInhabitedExpr) idxArgs)
      (COUNT_LIST nF)
End

(* Lean: ConLeche.Model.srcsOf_length  Model_Inductives_SumKit.lean:234 *)
Theorem CL_Model_srcsOf_length:
  !(xFvs:CL_Expr list) (idxArgs:CL_Expr list) (sorts:CL_Level list) (nF:num).
    LENGTH (CL_Model_srcsOf xFvs idxArgs sorts nF) = nF
Proof
  simp [CL_Model_srcsOf_def, LENGTH_COUNT_LIST]
QED

(* Lean: ConLeche.Model.srcsOf_getElem?  Model_Inductives_SumKit.lean:237 *)
Theorem CL_Model_srcsOf_getElemQ:
  !(xFvs:CL_Expr list) (idxArgs:CL_Expr list) (sorts:CL_Level list) (nF:num) (j:num).
    j < nF ==>
    oEL j (CL_Model_srcsOf xFvs idxArgs sorts nF) =
      SOME
        (if CL_Level_isEquiv (CL_List_getD sorts j CL_Level_zero) CL_Level_zero = SOME T then
           NONE
         else
           CL_Model_firstIdx (CL_List_getD xFvs j CL_instInhabitedExpr) idxArgs)
Proof
  simp [CL_Model_srcsOf_def, oEL_THM, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST]
QED

(* Lean: ConLeche.Model.FieldsBoundSrc  Model_Inductives_SumKit.lean:243 *)
Definition CL_Model_FieldsBoundSrc_def:
  ((CL_Model_FieldsBoundSrc : 'V CL_SetTheory_ops -> (num -> 'V) -> CL_Term_Term list -> num option list -> bool)
     (L:'V CL_SetTheory_ops)
     (rho:num -> 'V)
     []
     _ <=>
     T) /\
  ((CL_Model_FieldsBoundSrc : 'V CL_SetTheory_ops -> (num -> 'V) -> CL_Term_Term list -> num option list -> bool)
     (L:'V CL_SetTheory_ops)
     (rho:num -> 'V)
     (_ :: _)
     [] <=>
     T) /\
  ((CL_Model_FieldsBoundSrc : 'V CL_SetTheory_ops -> (num -> 'V) -> CL_Term_Term list -> num option list -> bool)
     (L:'V CL_SetTheory_ops)
     (rho:num -> 'V)
     ((FF:CL_Term_Term) :: (Fs:CL_Term_Term list))
     ((s:num option) :: (ss:num option list)) <=>
     (s = NONE ==> L.Mem (CL_Semantics_interp L rho FF) (CL_SetTheory_univ L 0)) /\
     (!(a:'V).
        L.Mem a (CL_Semantics_interp L rho FF) ==> CL_Model_FieldsBoundSrc L (CL_Semantics_cons a rho) Fs ss))
End

(* Lean: ConLeche.Model.fieldsBoundSrc_of_frame  Model_Inductives_SumKit.lean:251 *)
Theorem CL_Model_fieldsBoundSrc_of_frame:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Gamma:CL_Term_Term list) (k:num) (nP:num) (nF:num) (srcs:num option list).
       k = nP + nF ==>
       LENGTH Gamma = k ==>
       (!(j:num).
          j < nF ==>
          oEL j srcs = SOME NONE ==>
          (!(rho:num -> 'V).
             CL_Semantics_Sat L (DROP (k - (nP + j)) Gamma) rho ==>
             L.Mem
               (CL_Semantics_interp L rho (CL_List_getD Gamma (k - 1 - (nP + j)) CL_Term_instInhabitedTerm))
               (CL_SetTheory_univ L 0))) ==>
       (!(j:num).
          j <= nF ==>
          (!(rho:num -> 'V).
             CL_Semantics_Sat L (DROP (k - (nP + j)) Gamma) rho ==>
             CL_Model_FieldsBoundSrc L rho (CL_Model_fieldsFrom Gamma k nP nF j) (DROP j srcs))))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >> disch_tac >> disch_tac >>
  `!m j. nF - j = m ==> j <= nF ==> !rho.
     CL_Semantics_Sat L (DROP (k - (nP + j)) Gamma) rho ==>
     CL_Model_FieldsBoundSrc L rho (CL_Model_fieldsFrom Gamma k nP nF j) (DROP j srcs)`
    suffices_by metis_tac [] >>
  Induct_on `m`
  >- (rpt strip_tac >> `j = nF` by decide_tac >>
      simp [CL_Model_fieldsFrom_def, COUNT_LIST_def, CL_Model_FieldsBoundSrc_def]) >>
  rpt strip_tac >> `j < nF` by decide_tac >> simp [CL_Model_fieldsFrom_succ] >>
  Cases_on `DROP j srcs` >> simp [CL_Model_FieldsBoundSrc_def] >>
  `oEL j srcs = SOME h` by
    (Q.ISPECL_THEN [`0`, `j`, `srcs`] mp_tac (Q.GENL [`n`, `m`, `xs`] oEL_DROP) >> simp [oEL_def]) >>
  conj_tac >- (strip_tac >>
    `k - 1 - (nP + j) = nF - (j + 1)` by decide_tac >> metis_tac []) >>
  rpt strip_tac >>
  `DROP (j + 1) srcs = t` by
    (Q.ISPECL_THEN [`1`, `j`, `srcs`] mp_tac DROP_DROP_T >> simp [DROP_def, GSYM ADD1, ADD_COMM]) >>
  `DROP (k - (nP + (j + 1))) Gamma =
    CL_List_getD Gamma (k - 1 - (nP + j)) CL_Term_instInhabitedTerm ::
    DROP (k - (nP + j)) Gamma` by
    (`k - (nP + (j + 1)) = k - 1 - (nP + j) /\
      k - 1 - (nP + j) < LENGTH Gamma /\
      k - 1 - (nP + j) + 1 = k - (nP + j)` by decide_tac >>
     Q.ISPECL_THEN [`Gamma`, `k - 1 - (nP + j)`] mp_tac DROP_EL_CONS >>
     simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def]) >>
  `nF - (j + 1) = m /\ j + 1 <= nF` by decide_tac >>
  qpat_x_assum `!j. nF - j = m ==> _`
    (qspec_then `j + 1` mp_tac) >>
  simp [] >>
  rename1 `L.Mem a (CL_Semantics_interp L rho _)` >>
  disch_then (qspec_then `CL_Semantics_cons a rho` mp_tac) >>
  fs [] >> `k - (j + nP) = SUC m` by decide_tac >>
  metis_tac [CL_Semantics_Sat_cons]
QED

(* Lean: ConLeche.Model.ctorBodyAVI  Model_Inductives_SumKit.lean:298 *)
Definition CL_Model_ctorBodyAVI_def:
  (CL_Model_ctorBodyAVI : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Name -> num -> num -> (CL_Name -> num) -> CL_Term_Term list -> CL_Term_Term)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (TT:CL_Name)
    (nP:num)
    (nF:num)
    (psi:CL_Name -> num)
    (Es:CL_Term_Term list) =
    CL_Term_Term_mkAppN (m TT psi) (CL_Model_paramBvars nP nF ++ Es)
End

(* Lean: ConLeche.Model.CtorDataI  Model_Inductives_SumKit.lean:304 *)
Definition CL_Model_CtorDataI_def:
  CL_Model_CtorDataI (L:'V CL_SetTheory_ops) (env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (TT:CL_Name)
    (lps:CL_Name list)
    (cvC:CL_ConstantVal)
    (nP:num)
    (nF:num)
    (nIdx:num)
    (resSort:CL_Level)
    (isProp:bool)
    (large:bool)
    (idxArgs:CL_Expr list)
    (ds:(CL_Name -> num) -> CL_Term_Term list)
    (Es:(CL_Name -> num) -> CL_Term_Term list)
    (srcs:num option list) <=>
    (?(cbs:CL_Expr list) (es:CL_Expr list).
       CL_Expr_stripPis (nP + nF) cvC.type =
         SOME (cbs, CL_Expr_mkAppN (CL_Expr_const TT (MAP CL_Level_param lps)) (CL_structPsAt nF nP ++ es)) /\
       LENGTH es = nIdx) /\
    (!(psi:CL_Name -> num).
       CL_Verify_denote m env psi 0 cvC.type =
         SOME (CL_Semantics_mkPisAV (ds psi) (CL_Model_ctorBodyAVI L env m TT nP nF psi (Es psi)))) /\
    (!(psi:CL_Name -> num). LENGTH (ds psi) = nP + nF) /\
    (!(psi:CL_Name -> num). LENGTH (Es psi) = nIdx) /\
    LENGTH idxArgs = nIdx /\
    (!(psi:CL_Name -> num). CL_Verify_DenoteSpine m env psi (nP + nF) idxArgs (Es psi)) /\
    (!(psi:CL_Name -> num) (rho:num -> 'V).
       CL_Model_WellDenotedTy L rho
         (CL_Semantics_mkPisAV (ds psi) (CL_Model_ctorBodyAVI L env m TT nP nF psi (Es psi)))) /\
    (!(psi:CL_Name -> num). CL_Semantics_DomsBelow 0 (ds psi)) /\
    (!(psi:CL_Name -> num) (E:CL_Term_Term). MEM E (Es psi) ==> CL_Term_Term_bvarsBelow (nP + nF) E) /\
    (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
       (!(q:CL_Name). MEM q cvC.levelParams ==> psi1 q = psi2 q) ==> ds psi1 = ds psi2 /\ Es psi1 = Es psi2) /\
    LENGTH srcs = nF /\
    (!(s:num option). MEM s srcs ==> (!(l:num). s = SOME l ==> l < nIdx)) /\
    (!(j:num) (l:num).
       oEL j srcs = SOME (SOME l) ==>
       (!(psi:CL_Name -> num). oEL l (Es psi) = SOME (CL_Term_Term_bvar (nF - 1 - j)))) /\
    (large ==>
     (!(psi:CL_Name -> num).
        CL_Level_eval psi resSort = 0 ==>
        (!(rho:num -> 'V).
           CL_Semantics_Sat L (REVERSE (TAKE nP (ds psi))) rho ==>
           CL_Model_FieldsBoundSrc L rho (DROP nP (ds psi)) srcs)))
End

(* Lean: ConLeche.Model.CtorDataI.okTyV  Model_Inductives_SumKit.lean:340 *)
Theorem CL_Model_CtorDataI_okTyV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(TT:CL_Name) (lps:CL_Name list) (cvC:CL_ConstantVal) (nP:num) (nF:num) (nIdx:num) (resSort:CL_Level) (isProp:bool) (large:bool) (idxArgs:CL_Expr list) (ds:(CL_Name -> num) -> CL_Term_Term list) (Es:(CL_Name -> num) -> CL_Term_Term list) (srcs:num option list).
          CL_Model_CtorDataI L env m TT lps cvC nP nF nIdx resSort isProp large idxArgs ds Es srcs ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             CL_Semantics_WellDenoted L rho
               (CL_Semantics_mkPisAV (ds psi) (CL_Model_ctorBodyAVI L env m TT nP nF psi (Es psi))))))
Proof
  rw [CL_Model_CtorDataI_def, CL_Model_WellDenotedTy_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.CtorDataI.cross  Model_Inductives_SumKit.lean:350 *)
Theorem CL_Model_CtorDataI_cross:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(TT:CL_Name) (lps:CL_Name list) (cvC:CL_ConstantVal) (nP:num) (nF:num) (nIdx:num) (resSort:CL_Level) (isProp:bool) (large:bool) (idxArgs:CL_Expr list) (ds:(CL_Name -> num) -> CL_Term_Term list) (Es:(CL_Name -> num) -> CL_Term_Term list) (srcs:num option list).
          CL_Model_CtorDataI L env m TT lps cvC nP nF nIdx resSort isProp large idxArgs ds Es srcs ==>
          (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
             CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
             TT <> CL_ConstantInfo_name c0 ==>
             CL_Verify_ConstsBound env cvC.type ==>
             (!(e:CL_Expr). MEM e idxArgs ==> CL_Verify_ConstsBound env e) ==>
             (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
                CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 ==>
                m2 = CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A ==>
                CL_Model_CtorDataI L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 TT lps cvC
                  nP
                  nF
                  nIdx
                  resSort
                  isProp
                  large
                  idxArgs
                  ds
                  Es
                  srcs))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `!psi. CL_Model_ctorBodyAVI L <|consts := c0 :: env.consts; tables := env.tables|>
      m2 TT nP nF psi (Es psi) = CL_Model_ctorBodyAVI L env m TT nP nF psi (Es psi)` by
    simp [CL_Model_ctorBodyAVI_def, CL_Verify_acvalWith_ne] >>
  gvs [CL_Model_CtorDataI_def] >>
  metis_tac [CL_Model_denote_cons_mono, CL_Model_DenoteSpine_cons_mono]
QED
