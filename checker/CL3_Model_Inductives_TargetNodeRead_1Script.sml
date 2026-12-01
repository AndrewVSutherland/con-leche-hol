Theory CL3_Model_Inductives_TargetNodeRead_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Env CLT_Verify_Denote CL_Verify_Denote_1
  CLT_Semantics_Tower_TowerKit CL_Kernel_ExprOps_1 CL3_Model_Inductives_TargetRecRead_1
  CL3_Model_Inductives_TargetRecRead_2 CL3_Model_Inductives_TargetRecRead_3 CL3_Kernel_Inductives_FieldTele_1
  CL3_Kernel_Inductives_FieldTele_2 CL3_Kernel_Inductives_FieldTele_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.teleDoms  Model_Inductives_TargetNodeRead.lean:50 *)
Definition CL_Model_teleDoms_def:
  (CL_Model_teleDoms : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> (CL_Name -> num) -> num -> CL_Expr list -> CL_Expr list -> CL_Term_Term list option)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (env:CL_Env)
    (phi:CL_Name -> num)
    (D:num)
    _
    [] =
    SOME [] /\
  (CL_Model_teleDoms : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> (CL_Name -> num) -> num -> CL_Expr list -> CL_Expr list -> CL_Term_Term list option)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (env:CL_Env)
    (phi:CL_Name -> num)
    (D:num)
    (os:CL_Expr list)
    ((ty:CL_Expr) :: (tys:CL_Expr list)) =
    (case CL_Verify_denote acval env phi (D + LENGTH os) (CL_Expr_instantiateList ty os 0) of
       NONE => NONE
     | SOME a =>
           (case CL_Model_teleDoms acval env phi D (CL_Expr_fvar (D + LENGTH os) (CL_Expr_instantiateList ty os 0) :: os) tys of
              NONE => NONE
            | SOME r => SOME (a :: r)))
End

(* Lean: ConLeche.Model.teleDoms_length  Model_Inductives_TargetNodeRead.lean:62 *)
Theorem CL_Model_teleDoms_length:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (D:num) (os:CL_Expr list) (tys:CL_Expr list) (ds:CL_Term_Term list).
    CL_Model_teleDoms acval env phi D os tys = SOME ds ==> LENGTH ds = LENGTH tys
Proof
  rpt gen_tac >> map_every qid_spec_tac [‘ds’, ‘os’] >> Induct_on ‘tys’ >>
  simp [CL_Model_teleDoms_def, AllCaseEqs()] >> rw [] >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.denote_mkPisOf  Model_Inductives_TargetNodeRead.lean:77 *)
Theorem CL_Model_denote_mkPisOf:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (D:num) (tele:CL_Expr list) (X:CL_Expr) (q:num) (os:CL_Expr list) (P:CL_Term_Term).
    CL_Model_LocList D q os ==>
    CL_Verify_denote acval env phi (D + q) (CL_Expr_instantiateList (CL_Expr_mkPisOf tele X) os 0) = SOME P ==>
    (?(ds:CL_Term_Term list) (Xr:CL_Term_Term) (os':CL_Expr list).
       P = CL_Semantics_mkPisAV ds Xr /\
       CL_Model_teleDoms acval env phi D os tele = SOME ds /\
       CL_Model_LocList D (q + LENGTH tele) os' /\
       CL_Verify_denote acval env phi (D + (q + LENGTH tele)) (CL_Expr_instantiateList X os' 0) = SOME Xr)
Proof
  ntac 4 gen_tac >> Induct_on ‘tele’
  >- (simp [CL_Expr_mkPisOf_def] >> rpt strip_tac >>
      qexistsl_tac [‘[]’, ‘P’, ‘os’] >> simp [CL_Semantics_mkPisAV_def, CL_Model_teleDoms_def]) >>
  rpt gen_tac >> disch_tac >>
  PURE_REWRITE_TAC [CL_Expr_mkPisOf_def] >>
  ONCE_REWRITE_TAC [CL_Expr_instantiateList_def] >>
  ONCE_REWRITE_TAC [CL_Verify_denote_forallE] >>
  ONCE_REWRITE_TAC [GSYM CL_Expr_instantiateList_cons] >>
  simp [AllCaseEqs()] >> rpt strip_tac >>
  qpat_assum ‘CL_Model_LocList D q os’ (fn th =>
    assume_tac (CONJUNCT1 (REWRITE_RULE [CL_Model_LocList_def] th)) >>
    assume_tac (Q.SPEC ‘CL_Expr_instantiateList h os 0’ (MATCH_MP CL_Model_LocList_cons th))) >>
  first_x_assum (qspecl_then [‘X’, ‘q + 1’,
    ‘CL_Expr_fvar (D + q) (CL_Expr_instantiateList h os 0) :: os’, ‘ba’] mp_tac) >>
  impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
  impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
  strip_tac >> qexistsl_tac [‘ta :: ds’, ‘Xr’, ‘os'’] >>
  conj_tac >- fs [CL_Semantics_mkPisAV_def] >>
  conj_tac >- fs [CL_Model_teleDoms_def] >>
  ‘q + SUC (LENGTH tele) = (q + 1) + LENGTH tele’ by numLib.ARITH_TAC >>
  pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
  conj_tac >> FIRST_ASSUM ACCEPT_TAC
QED

(* Lean: ConLeche.Model.locOpen  Model_Inductives_TargetNodeRead.lean:112 *)
Definition CL_Model_locOpen_def:
  (CL_Model_locOpen : num -> num -> CL_Expr list) (B:num) (m:num) =
    MAP (\(j:num). CL_Expr_fvar (B + m - 1 - j) (CL_Expr_sort CL_Level_zero)) (COUNT_LIST m)
End

(* Lean: ConLeche.Model.locOpen_locList  Model_Inductives_TargetNodeRead.lean:116 *)
Theorem CL_Model_locOpen_locList:
  !(B:num) (m:num). CL_Model_LocList B m (CL_Model_locOpen B m)
Proof
  simp [CL_Model_LocList_def, CL_Model_locOpen_def, rich_listTheory.LENGTH_COUNT_LIST,
        oEL_EQ_EL, EL_MAP, rich_listTheory.EL_COUNT_LIST]
QED

(* Lean: ConLeche.Model.LocList.take  Model_Inductives_TargetNodeRead.lean:120 *)
Theorem CL_Model_LocList_take:
  !(B:num) (d:num) (m:num) (xs:CL_Expr list).
    CL_Model_LocList B d xs ==> m <= d ==> CL_Model_LocList (B + (d - m)) m (TAKE m xs)
Proof
  rpt gen_tac >> REWRITE_TAC [CL_Model_LocList_def] >> strip_tac >> disch_tac >>
  ‘m <= LENGTH xs’ by metis_tac [] >>
  ‘LENGTH (TAKE m xs) = m’ by metis_tac [LENGTH_TAKE] >>
  conj_tac >- FIRST_ASSUM ACCEPT_TAC >>
  Q.X_GEN_TAC ‘j’ >> disch_tac >>
  ‘j < d’ by intLib.ARITH_TAC >>
  ‘EL j (TAKE m xs) = EL j xs’ by metis_tac [EL_TAKE] >>
  ‘B + (d - m) + m - 1 - j = B + d - 1 - j’ by intLib.ARITH_TAC >>
  pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
  metis_tac [oEL_EQ_EL]
QED
