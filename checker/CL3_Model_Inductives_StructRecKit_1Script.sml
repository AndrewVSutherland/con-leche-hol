Theory CL3_Model_Inductives_StructRecKit_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Prelude CLT_Term_Syntax
  CLT_Semantics_Interp CL_Semantics_Tower_TowerKit_1 CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Semantics_WellDenoted CLT_Kernel_ExprOps CL_Model_OpenedCtx_1 CLT_Semantics_Tower_TowerKit CLT_Kernel_Env
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote CLT_SetTheory_Derive_Univ CL_Semantics_Sat_1
  CLT_Semantics_Sat CLT_Verify_Denote_VClosed CL_Semantics_Kit_1 CL_Verify_Denote_1 CLT_Verify_Denote_Lemmas
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Interp_1
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Model_IndTele_1
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
  CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.paramBvars  Model_Inductives_StructRecKit.lean:43 *)
Definition CL_Model_paramBvars_def:
  (CL_Model_paramBvars : num -> num -> CL_Term_Term list) (nP:num) (nF:num) =
    MAP (\(k:num). CL_Term_Term_bvar (nP + nF - 1 - k)) (COUNT_LIST nP)
End

(* Lean: ConLeche.Model.consList_range_reverse  Model_Inductives_StructRecKit.lean:49 *)
Theorem CL_Model_consList_range_reverse:
  !(n:num) (rho:num -> 'V).
    CL_Semantics_consList (MAP rho (REVERSE (COUNT_LIST n))) (\(j:num). rho (j + n)) = rho
Proof
  Induct_on ‘n’ >- simp [COUNT_LIST_SNOC, CL_Semantics_consList_def, ETA_AX] >>
  simp [COUNT_LIST_SNOC, REVERSE_SNOC, CL_Semantics_consList_def] >>
  gen_tac >>
  ‘CL_Semantics_cons (rho n) (\j. rho (j + SUC n)) = (\j. rho (j + n))’ by
    (simp [FUN_EQ_THM] >> Cases >> simp [CL_Semantics_cons_def, ADD_CLAUSES]) >>
  asm_rewrite_tac []
QED

(* Lean: ConLeche.Model.reverse_map_take_drop  Model_Inductives_StructRecKit.lean:67 *)
Theorem CL_Model_reverse_map_take_drop:
  !(ds:CL_Term_Term list) (nP:num). REVERSE ds = REVERSE (DROP nP ds) ++ REVERSE (TAKE nP ds)
Proof
  simp [GSYM REVERSE_APPEND, TAKE_DROP]
QED

(* Lean: ConLeche.Model.opened_of_peel  Model_Inductives_StructRecKit.lean:83 *)
Theorem CL_Model_opened_of_peel:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(k:num) (e:CL_Expr) (fvs:CL_Expr list) (oo:CL_Expr) (pps:CL_Term_Term list) (b:CL_Term_Term).
          CL_openPisAtFvars k e 0 = SOME (fvs, oo) ==>
          ~CL_Expr_hasFvar e ==>
          CL_Expr_looseBVarsBounded 0 e ==>
          CL_Verify_denote m env phi 0 e = SOME (CL_Semantics_mkPisAV pps b) ==>
          LENGTH pps = k ==>
          (!(rho:num -> 'V). CL_Semantics_WellDenoted L rho (CL_Semantics_mkPisAV pps b)) ==>
          CL_Model_Opened L env m phi k e fvs oo (REVERSE pps) b))
Proof
  rpt strip_tac >>
  ‘CL_Model_PiTeleAV k (CL_Semantics_mkPisAV pps b) (REVERSE pps) b’ by
    (irule CL_Model_piTeleAV_of_stripPisAV >>
     metis_tac [CL_Model_stripPisAV_mkPisAV]) >>
  drule CL_Model_opened_of >> disch_then drule >> disch_then drule >>
  disch_then drule >> disch_then drule >> disch_then drule >>
  disch_then drule >> strip_tac >>
  metis_tac [CL_Model_PiTeleAV_unique]
QED

Triviality getD_reverse_index:
  !xs i d. i < LENGTH xs ==>
    CL_List_getD (REVERSE xs) (LENGTH xs - 1 - i) d = EL i xs
Proof
  rpt strip_tac >>
  ‘LENGTH xs - 1 - i < LENGTH xs’ by intLib.ARITH_TAC >>
  simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def, EL_REVERSE] >>
  AP_THM_TAC >> AP_TERM_TAC >> intLib.ARITH_TAC
QED

(* Lean: ConLeche.Model.fieldsFrom_eq_drop  Model_Inductives_StructRecKit.lean:99 *)
Theorem CL_Model_fieldsFrom_eq_drop:
  !(ds:CL_Term_Term list) (nP:num) (nF:num).
    LENGTH ds = nP + nF ==> CL_Model_fieldsFrom (REVERSE ds) (nP + nF) nP nF 0 = DROP nP ds
Proof
  rpt strip_tac >>
  simp [CL_Model_fieldsFrom_def, LIST_EQ_REWRITE, LENGTH_COUNT_LIST, LENGTH_DROP] >>
  rpt strip_tac >>
  ‘x < LENGTH (COUNT_LIST nF)’ by simp [LENGTH_COUNT_LIST] >>
  ‘x + nP < LENGTH ds /\ nP + x < LENGTH ds’ by intLib.ARITH_TAC >>
  simp [EL_MAP, EL_COUNT_LIST] >>
  ‘EL x (DROP nP ds) = EL (nP + x) ds’ by metis_tac [EL_DROP, ADD_COMM] >>
  ‘nF - (x + 1) = LENGTH ds - 1 - (nP + x)’ by intLib.ARITH_TAC >>
  metis_tac [getD_reverse_index]
QED

(* Lean: ConLeche.Model.drop_fields_eq  Model_Inductives_StructRecKit.lean:113 *)
Theorem CL_Model_drop_fields_eq:
  !(ds:CL_Term_Term list) (nP:num) (nF:num).
    LENGTH ds = nP + nF ==>
    (!(i:num). i <= nP ==> DROP (nP + nF - i) (REVERSE ds) = DROP (nP - i) (REVERSE (TAKE nP ds)))
Proof
  rpt strip_tac >>
  sg ‘DROP (nP + nF - i) (REVERSE ds) =
      DROP (nP + nF - i) (REVERSE (DROP nP ds) ++ REVERSE (TAKE nP ds))’
  >- metis_tac [CL_Model_reverse_map_take_drop] >>
  pop_assum SUBST1_TAC >>
  ‘LENGTH (REVERSE (DROP nP ds)) = nF’ by simp [LENGTH_DROP] >>
  ‘LENGTH (REVERSE (DROP nP ds)) <= nP + nF - i’ by intLib.ARITH_TAC >>
  ‘nP + nF - i - nF = nP - i’ by intLib.ARITH_TAC >>
  simp [DROP_APPEND2]
QED

(* Lean: ConLeche.Model.fieldsBound_of_frame  Model_Inductives_StructRecKit.lean:125 *)
Theorem CL_Model_fieldsBound_of_frame:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Gamma:CL_Term_Term list) (k:num) (nP:num) (nF:num) (w:num).
       k = nP + nF ==>
       LENGTH Gamma = k ==>
       (!(j:num).
          j < nF ==>
          (!(rho:num -> 'V).
             CL_Semantics_Sat L (DROP (k - (nP + j)) Gamma) rho ==>
             L.Mem
               (CL_Semantics_interp L rho (CL_List_getD Gamma (k - 1 - (nP + j)) CL_Term_instInhabitedTerm))
               (CL_SetTheory_univ L w))) ==>
       (!(j:num).
          j <= nF ==>
          (!(rho:num -> 'V).
             CL_Semantics_Sat L (DROP (k - (nP + j)) Gamma) rho ==>
             CL_Semantics_FieldsBound L w rho (CL_Model_fieldsFrom Gamma k nP nF j))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  qsuff_tac ‘!r j. nF - j = r ==> j <= nF ==> !rho.
    CL_Semantics_Sat L (DROP (k - (nP + j)) Gamma) rho ==>
    CL_Semantics_FieldsBound L w rho (CL_Model_fieldsFrom Gamma k nP nF j)’
  >- (disch_then (fn th => gen_tac >> mp_tac (Q.SPECL [‘nF - j’, ‘j’] th)) >> simp []) >>
  Induct_on ‘r’ >> rpt strip_tac
  >- (‘j = nF’ by intLib.ARITH_TAC >>
      simp [CL_Model_fieldsFrom_def, COUNT_LIST_SNOC, CL_Semantics_FieldsBound_def]) >>
  ‘j < nF’ by intLib.ARITH_TAC >>
  ‘CL_Model_fieldsFrom Gamma k nP nF j =
     CL_List_getD Gamma (k - 1 - (nP + j)) CL_Term_instInhabitedTerm ::
       CL_Model_fieldsFrom Gamma k nP nF (j + 1)’ by
    metis_tac [CL_Model_fieldsFrom_succ] >>
  pop_assum (fn th => PURE_REWRITE_TAC [th, CL_Semantics_FieldsBound_def]) >>
  conj_tac
  >- (qpat_x_assum ‘!j. j < nF ==> _’ (fn th =>
        mp_tac (Q.SPEC ‘rho’ (UNDISCH (Q.SPEC ‘j’ th)))) >> asm_rewrite_tac []) >>
  rpt strip_tac >>
  ‘nF - (j + 1) = r’ by intLib.ARITH_TAC >>
  ‘j + 1 <= nF’ by intLib.ARITH_TAC >>
  qpat_x_assum ‘!j. nF - j = r ==> _’ (fn th =>
    irule (Q.SPEC ‘CL_Semantics_cons a rho’ (UNDISCH (UNDISCH (Q.SPEC ‘j + 1’ th))))) >>
  qabbrev_tac ‘i = k - 1 - (nP + j)’ >>
  ‘k - (nP + (j + 1)) = i /\ k - (nP + j) = SUC i /\ i < LENGTH Gamma’ by
    (unabbrev_all_tac >> intLib.ARITH_TAC) >>
  ‘DROP i Gamma = EL i Gamma :: DROP (SUC i) Gamma’ by simp [Once DROP_CONS_EL] >>
  ‘r = i’ by (unabbrev_all_tac >> intLib.ARITH_TAC) >>
  fs [CL_List_getD_def, oEL_THM, CL_Option_getD_def] >>
  metis_tac [CL_Semantics_Sat_cons]
QED

(* Lean: ConLeche.Model.consN_eq_consList  Model_Inductives_StructRecKit.lean:163 *)
Theorem CL_Model_consN_eq_consList:
  !(ts:'V list) (rho:num -> 'V). CL_Model_consN ts rho = CL_Semantics_consList ts rho
Proof
  Induct_on ‘ts’ >> simp [CL_Model_consN_def, CL_Semantics_consList_def]
QED

(* Lean: ConLeche.Model.range_reverse_map_consList  Model_Inductives_StructRecKit.lean:168 *)
Theorem CL_Model_range_reverse_map_consList:
  !(ass:'V list) (rho:num -> 'V).
    MAP (CL_Semantics_consList ass rho) (REVERSE (COUNT_LIST (LENGTH ass))) = ass
Proof
  Induct_on ‘ass’ >> simp [COUNT_LIST_SNOC, REVERSE_SNOC, CL_Semantics_consList_def] >>
  rpt gen_tac >>
  mp_tac (Q.SPECL [‘ass’, ‘CL_Semantics_cons h rho’, ‘0’] CL_Semantics_consList_apply_add) >>
  simp [CL_Semantics_cons_def]
QED

Triviality spineFit_transfer:
  !L Ds1 Ds2 rho ass.
    CL_SetTheory L ==>
    LENGTH Ds1 = LENGTH Ds2 ==>
    (!s. CL_Semantics_Sat L (REVERSE Ds1) s ==> CL_Semantics_Sat L (REVERSE Ds2) s) ==>
    LENGTH ass = LENGTH Ds1 ==>
    CL_Semantics_SpineFit L rho Ds1 ass ==>
    CL_Semantics_SpineFit L rho Ds2 ass
Proof
  rpt strip_tac >>
  ‘CL_Semantics_Sat L (REVERSE Ds1 ++ []) (CL_Semantics_consList ass rho)’ by
    (irule CL_Model_sat_of_spineFit >> simp [CL_Semantics_Sat_nil]) >>
  ‘CL_Semantics_Sat L (REVERSE Ds2 ++ []) (CL_Semantics_consList ass rho)’ by
    metis_tac [APPEND_NIL] >>
  ‘LENGTH Ds2 = LENGTH ass’ by metis_tac [] >>
  ‘(\j. CL_Semantics_consList ass rho (j + LENGTH Ds2)) = rho’ by
    (qpat_x_assum ‘LENGTH Ds2 = LENGTH ass’ (fn th =>
       SIMP_TAC bool_ss [th, FUN_EQ_THM, CL_Semantics_consList_apply_add])) >>
  ‘MAP (CL_Semantics_consList ass rho) (REVERSE (COUNT_LIST (LENGTH Ds2))) = ass’ by
    (qpat_x_assum ‘LENGTH Ds2 = LENGTH ass’ (fn th =>
       REWRITE_TAC [th, CL_Model_range_reverse_map_consList])) >>
  qspecl_then [‘L’] (fn th =>
    qspecl_then [‘Ds2’, ‘[]’, ‘CL_Semantics_consList ass rho’] mp_tac
      (UNDISCH th)) CL_Model_spineFit_of_sat >>
  asm_rewrite_tac []
QED

(* Lean: ConLeche.Model.spineFit_iff_of_sat_iff  Model_Inductives_StructRecKit.lean:182 *)
Theorem CL_Model_spineFit_iff_of_sat_iff:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Ds1:CL_Term_Term list) (Ds2:CL_Term_Term list).
       LENGTH Ds1 = LENGTH Ds2 ==>
       (!(rho:num -> 'V). CL_Semantics_Sat L (REVERSE Ds1) rho <=> CL_Semantics_Sat L (REVERSE Ds2) rho) ==>
       (!(rho:num -> 'V) (ass:'V list).
          LENGTH ass = LENGTH Ds1 ==>
          (CL_Semantics_SpineFit L rho Ds1 ass <=> CL_Semantics_SpineFit L rho Ds2 ass)))
Proof
  rpt strip_tac >> eq_tac >> metis_tac [spineFit_transfer]
QED

(* Lean: ConLeche.Model.getD_reverse_take  Model_Inductives_StructRecKit.lean:207 *)
Theorem CL_Model_getD_reverse_take:
  !(ds:CL_Term_Term list) (nP:num) (nF:num).
    LENGTH ds = nP + nF ==>
    (!(i:num).
       i < nP ==>
       CL_List_getD (REVERSE ds) (nP + nF - 1 - i) CL_Term_instInhabitedTerm =
         CL_List_getD (REVERSE (TAKE nP ds)) (nP - 1 - i) CL_Term_instInhabitedTerm)
Proof
  rpt strip_tac >>
  ‘i < LENGTH ds /\ nP <= LENGTH ds’ by intLib.ARITH_TAC >>
  ‘LENGTH (TAKE nP ds) = nP’ by simp [LENGTH_TAKE_EQ] >>
  ‘CL_List_getD (REVERSE ds) (nP + nF - 1 - i) CL_Term_instInhabitedTerm = EL i ds’ by
    metis_tac [getD_reverse_index] >>
  ‘CL_List_getD (REVERSE (TAKE nP ds)) (nP - 1 - i) CL_Term_instInhabitedTerm = EL i (TAKE nP ds)’ by
    metis_tac [getD_reverse_index] >>
  simp [EL_TAKE]
QED

(* Lean: ConLeche.Model.spineFit_congr_below  Model_Inductives_StructRecKit.lean:236 *)
Theorem CL_Model_spineFit_congr_below:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(pds:CL_Term_Term list) (k:num) (rho:num -> 'V) (rho':num -> 'V) (ass:'V list).
       CL_Semantics_DomsBelow k pds ==>
       (!(i:num). i < k ==> rho i = rho' i) ==>
       CL_Semantics_SpineFit L rho pds ass ==>
       CL_Semantics_SpineFit L rho' pds ass)
Proof
  gen_tac >> strip_tac >>
  Induct_on ‘pds’ >> rpt gen_tac >> Cases_on ‘ass’ >>
  simp [CL_Semantics_DomsBelow_def, CL_Semantics_SpineFit_def] >>
  rpt strip_tac
  >- (‘CL_Semantics_interp L rho h = CL_Semantics_interp L rho' h’ by
        (irule CL_Semantics_interp_congr_below >> metis_tac []) >>
      metis_tac []) >>
  first_x_assum irule >>
  qexistsl_tac [‘k + 1’, ‘CL_Semantics_cons h' rho’] >> simp [] >>
  Cases >> simp [CL_Semantics_cons_def, ADD1]
QED

(* Lean: ConLeche.Model.paramBvarsAt  Model_Inductives_StructRecKit.lean:255 *)
Definition CL_Model_paramBvarsAt_def:
  (CL_Model_paramBvarsAt : num -> num -> CL_Term_Term list) (nP:num) (D:num) =
    MAP (\(k:num). CL_Term_Term_bvar (D - 1 - k)) (COUNT_LIST nP)
End

(* Lean: ConLeche.Model.paramBvars_eq_paramBvarsAt  Model_Inductives_StructRecKit.lean:259 *)
Theorem CL_Model_paramBvars_eq_paramBvarsAt:
  !(nP:num) (nF:num). CL_Model_paramBvars nP nF = CL_Model_paramBvarsAt nP (nP + nF)
Proof
  simp [CL_Model_paramBvars_def, CL_Model_paramBvarsAt_def]
QED

(* Lean: ConLeche.Model.denoteSpine_fvars  Model_Inductives_StructRecKit.lean:262 *)
Theorem CL_Model_denoteSpine_fvars:
  !(env:CL_Env) (phi:CL_Name -> num) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (D:num) (fvs:CL_Expr list) (k0:num).
    (!(k:num) (x:CL_Expr). oEL k fvs = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar (k0 + k) ty)) ==>
    CL_Verify_DenoteSpine acval env phi D fvs
      (MAP (\(k:num). CL_Term_Term_bvar (D - 1 - (k0 + k))) (COUNT_LIST (LENGTH fvs)))
Proof
  ntac 4 gen_tac >> Induct_on ‘fvs’
  >- simp [MAP_COUNT_LIST, GENLIST, CL_Verify_DenoteSpine_nil] >>
  rpt strip_tac >>
  ‘?ty. h = CL_Expr_fvar k0 ty’ by
    (qpat_x_assum ‘!k x. oEL k (h::fvs) = SOME x ==> _’
      (fn th => mp_tac (Q.SPECL [‘0’, ‘h’] th)) >>
     SIMP_TAC (srw_ss()) [oEL_def]) >>
  qpat_x_assum ‘h = _’ SUBST_ALL_TAC >>
  simp [MAP_COUNT_LIST, GENLIST_CONS, combinTheory.o_DEF] >>
  irule CL_Verify_DenoteSpine_cons >>
  simp [CL_Verify_denote_fvar, ADD_CLAUSES] >>
  ‘!k x. oEL k fvs = SOME x ==> ?ty. x = CL_Expr_fvar (SUC k0 + k) ty’ by
    (rpt strip_tac >>
     qpat_x_assum ‘!k x. oEL k (CL_Expr_fvar _ _::fvs) = SOME x ==> _’
       (qspecl_then [‘SUC k’, ‘x’] mp_tac) >>
     simp [oEL_def, ADD_CLAUSES]) >>
  qpat_x_assum ‘!k0. _ ==> CL_Verify_DenoteSpine _ _ _ _ fvs _’
    (fn th => mp_tac (UNDISCH (Q.SPEC ‘SUC k0’ th))) >>
  simp [MAP_COUNT_LIST, ADD_CLAUSES, AC ADD_ASSOC ADD_COMM] >>
  ‘(\k. CL_Term_Term_bvar (D - SUC (k + (k0 + 1)))) =
   (\x. CL_Term_Term_bvar (D - SUC (k0 + (x + 1))))’ by
    (SIMP_TAC bool_ss [FUN_EQ_THM] >> gen_tac >> AP_TERM_TAC >> intLib.ARITH_TAC) >>
  asm_rewrite_tac []
QED

(* Lean: ConLeche.Model.map_paramBvarsAt_interp  Model_Inductives_StructRecKit.lean:288 *)
Theorem CL_Model_map_paramBvarsAt_interp:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(nP:num) (e:num) (rhop:num -> 'V) (sigma:num -> 'V).
       (!(j:num). sigma (j + e) = rhop j) ==>
       MAP (CL_Semantics_interp L sigma) (CL_Model_paramBvarsAt nP (nP + e)) =
         MAP rhop (REVERSE (COUNT_LIST nP)))
Proof
  rpt strip_tac >>
  simp [CL_Model_paramBvarsAt_def, LIST_EQ_REWRITE, LENGTH_COUNT_LIST] >>
  rpt strip_tac >>
  ‘x < LENGTH (COUNT_LIST nP)’ by simp [LENGTH_COUNT_LIST] >>
  ‘x < LENGTH (REVERSE (COUNT_LIST nP))’ by simp [LENGTH_COUNT_LIST] >>
  ‘x < LENGTH (MAP (\k. CL_Term_Term_bvar (nP + e - 1 - k)) (COUNT_LIST nP))’ by
    simp [LENGTH_COUNT_LIST] >>
  ‘PRE (nP - x) < nP’ by intLib.ARITH_TAC >>
  simp [EL_MAP, EL_COUNT_LIST, EL_REVERSE, LENGTH_COUNT_LIST, CL_Semantics_interp_def] >>
  ‘e + nP - (x + 1) = PRE (nP - x) + e’ by intLib.ARITH_TAC >>
  asm_rewrite_tac []
QED
