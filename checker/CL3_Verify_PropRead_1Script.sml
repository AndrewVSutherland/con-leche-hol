Theory CL3_Verify_PropRead_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_PropRead CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Kernel_PropRead CL_Verify_Shift_1 CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CL_Verify_PropRead_1 CLT_Kernel_PropWhen CL3_Verify_Shift_1
  CL3_Verify_Shift_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.numArgs_shiftFrom  Verify_PropRead.lean:23 *)
Theorem CL_Expr_numArgs_shiftFrom:
  !(p:num) (e:CL_Expr). CL_Expr_numArgs (CL_Expr_shiftFrom p e) = CL_Expr_numArgs e
Proof
  gen_tac >> Induct >> simp [CL_Expr_shiftFrom_def, CL_Expr_numArgs_def] >>
  gen_tac >> IF_CASES_TAC >> simp [CL_Expr_numArgs_def]
QED

(* Lean: ConLeche.List.getD_map_shiftFrom  Verify_PropRead.lean:29 *)
Theorem CL_List_getD_map_shiftFrom:
  !(p:num) (l:CL_Expr list) (i:num) (d:CL_Expr).
    CL_List_getD (MAP (CL_Expr_shiftFrom p) l) i (CL_Expr_shiftFrom p d) =
      CL_Expr_shiftFrom p (CL_List_getD l i d)
Proof
  simp [CL_List_getD_def, oEL_THM, LENGTH_MAP] >>
  rw [CL_Option_getD_def, EL_MAP]
QED

Triviality propRead_getAppFn_shift:
  !p e. CL_Expr_getAppFn (CL_Expr_shiftFrom p e) =
        CL_Expr_shiftFrom p (CL_Expr_getAppFn e)
Proof
  gen_tac >> Induct >> simp [CL_Expr_shiftFrom_def, CL_Expr_getAppFn_def] >>
  gen_tac >> IF_CASES_TAC >> simp [CL_Expr_getAppFn_def]
QED

Triviality propRead_getAppArgs_shift:
  !p e. CL_Expr_getAppArgs (CL_Expr_shiftFrom p e) =
        MAP (CL_Expr_shiftFrom p) (CL_Expr_getAppArgs e)
Proof
  gen_tac >> Induct >> simp [CL_Expr_shiftFrom_def, CL_Expr_getAppArgs_def, MAP_APPEND] >>
  gen_tac >> IF_CASES_TAC >> simp [CL_Expr_getAppArgs_def]
QED

(* Lean: ConLeche.shiftFrom_getAppFn_not_const  Verify_PropRead.lean:39 *)
Theorem CL_shiftFrom_getAppFn_not_const:
  !(p:num) (e:CL_Expr).
    (!(c:CL_Name) (us:CL_Level list). CL_Expr_getAppFn e <> CL_Expr_const c us) ==>
    (!(c:CL_Name) (us:CL_Level list). CL_Expr_getAppFn (CL_Expr_shiftFrom p e) <> CL_Expr_const c us)
Proof
  rpt gen_tac >> simp [propRead_getAppFn_shift] >>
  Cases_on `CL_Expr_getAppFn e` >> simp [CL_Expr_shiftFrom_def] >>
  IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.unwrapIdDefs_shiftFrom  Verify_PropRead.lean:48 *)
Theorem CL_unwrapIdDefs_shiftFrom:
  !(findQ:CL_Name -> CL_ConstantInfo option) (p:num) (k:num) (e:CL_Expr).
    CL_unwrapIdDefs findQ k (CL_Expr_shiftFrom p e) = CL_Expr_shiftFrom p (CL_unwrapIdDefs findQ k e)
Proof
  ntac 2 gen_tac >> Induct >>
  simp [CL_unwrapIdDefs_def, propRead_getAppFn_shift] >> gen_tac >>
  Cases_on `CL_Expr_getAppFn e` >> simp [CL_Expr_shiftFrom_def] >>
  TRY (IF_CASES_TAC >> simp [] >> NO_TAC) >>
  simp [propRead_getAppArgs_shift] >>
  CASE_TAC >> simp [] >> CASE_TAC >> simp [] >>
  CASE_TAC >> simp [FORALL_PROD] >> CASE_TAC >>
  simp [CL_List_getD_map_shiftFrom] >> IF_CASES_TAC >> simp []
QED

Triviality propRead_unwrap_forall:
  !findQ k A b. CL_unwrapIdDefs findQ k (CL_Expr_forallE A b) = CL_Expr_forallE A b
Proof
  rpt gen_tac >> Cases_on `k` >> simp [CL_unwrapIdDefs_def, CL_Expr_getAppFn_def]
QED

Triviality propRead_peel_suc:
  !findQ n e. CL_peelPisW findQ (SUC n) e =
    case CL_unwrapIdDefs findQ 4 e of
      CL_Expr_forallE _ b => CL_peelPisW findQ n b
    | _ => NONE
Proof
  rpt gen_tac >> Cases_on `e` >> simp [CL_peelPisW_def, propRead_unwrap_forall]
QED

(* Lean: ConLeche.peelPisW_shiftFrom  Verify_PropRead.lean:89 *)
Theorem CL_peelPisW_shiftFrom:
  !(findQ:CL_Name -> CL_ConstantInfo option) (p:num) (n:num) (e:CL_Expr).
    CL_peelPisW findQ n (CL_Expr_shiftFrom p e) = OPTION_MAP (CL_Expr_shiftFrom p) (CL_peelPisW findQ n e)
Proof
  ntac 2 gen_tac >> Induct
  >- simp [CL_peelPisW_def, CL_unwrapIdDefs_shiftFrom] >>
  simp [propRead_peel_suc, CL_unwrapIdDefs_shiftFrom] >>
  gen_tac >>
  Cases_on `CL_unwrapIdDefs findQ 4 e` >>
  simp [CL_Expr_shiftFrom_def] >> IF_CASES_TAC >> simp []
QED

(* Lean: ConLeche.residualPW_map_shiftFrom  Verify_PropRead.lean:103 *)
Theorem CL_residualPW_map_shiftFrom:
  !(p:num) (oo:CL_Expr option). CL_residualPW (OPTION_MAP (CL_Expr_shiftFrom p) oo) = CL_residualPW oo
Proof
  rpt gen_tac >> Cases_on `oo` >> simp [CL_residualPW_def] >>
  rename1 `CL_Expr_shiftFrom p e` >> Cases_on `e` >> simp [CL_Expr_shiftFrom_def, CL_residualPW_def] >>
  IF_CASES_TAC >> simp [CL_residualPW_def]
QED

(* Lean: ConLeche.binderDom_shiftFrom  Verify_PropRead.lean:111 *)
Theorem CL_binderDom_shiftFrom:
  !(p:num) (k:num) (e:CL_Expr).
    CL_Expr_binderDom k (CL_Expr_shiftFrom p e) = OPTION_MAP (CL_Expr_shiftFrom p) (CL_Expr_binderDom k e)
Proof
  rpt gen_tac >> qid_spec_tac `k` >> qid_spec_tac `e` >> Induct >> rpt gen_tac >> Cases_on `k` >>
  simp [CL_Expr_shiftFrom_def, CL_Expr_binderDom_def] >>
  IF_CASES_TAC >> simp [CL_Expr_binderDom_def]
QED

(* Lean: ConLeche.headTypePW_shiftFrom  Verify_PropRead.lean:117 *)
Theorem CL_headTypePW_shiftFrom:
  !(findQ:CL_Name -> CL_ConstantInfo option) (p:num) (root:CL_Expr) (d:num) (h:CL_Expr) (n:num).
    CL_headTypePW findQ (CL_Expr_shiftFrom p root) d (CL_Expr_shiftFrom p h) n =
      CL_headTypePW findQ root d h n
Proof
  rpt gen_tac >> Cases_on `h` >>
  simp [CL_Expr_shiftFrom_def, CL_headTypePW_def, CL_binderDom_shiftFrom] >>
  TRY (IF_CASES_TAC >> simp [CL_headTypePW_def, CL_peelPisW_shiftFrom,
                            CL_residualPW_map_shiftFrom] >> NO_TAC) >>
  rename1 `CL_Expr_binderDom k root` >>
  Cases_on `CL_Expr_binderDom k root` >>
  simp [CL_peelPisW_shiftFrom, CL_residualPW_map_shiftFrom]
QED

(* Lean: ConLeche.typeSortPWGo_shiftFrom  Verify_PropRead.lean:131 *)
Theorem CL_typeSortPWGo_shiftFrom:
  !(findQ:CL_Name -> CL_ConstantInfo option) (p:num) (root:CL_Expr) (R:CL_Expr) (d:num).
    CL_typeSortPWGo findQ (CL_Expr_shiftFrom p root) (CL_Expr_shiftFrom p R) d =
      CL_typeSortPWGo findQ root R d
Proof
  ntac 3 gen_tac >> Induct >> rpt gen_tac >>
  simp [CL_Expr_shiftFrom_def, CL_typeSortPWGo_def, CL_Expr_getAppFn_def,
        CL_Expr_numArgs_def, propRead_getAppFn_shift, CL_Expr_numArgs_shiftFrom,
        CL_headTypePW_shiftFrom, CL_headTypePW_def, CL_binderDom_shiftFrom] >>
  TRY (IF_CASES_TAC >> simp [CL_typeSortPWGo_def, CL_Expr_getAppFn_def,
                            CL_Expr_numArgs_def, CL_headTypePW_def,
                            CL_peelPisW_shiftFrom, CL_residualPW_map_shiftFrom] >> NO_TAC) >>
  rename1 `CL_Expr_binderDom k root` >>
  Cases_on `CL_Expr_binderDom k root` >>
  simp [CL_peelPisW_shiftFrom, CL_residualPW_map_shiftFrom]
QED

(* Lean: ConLeche.typeSortPW_shiftFrom  Verify_PropRead.lean:159 *)
Theorem CL_typeSortPW_shiftFrom:
  !(findQ:CL_Name -> CL_ConstantInfo option) (p:num) (TT:CL_Expr).
    CL_typeSortPW findQ (CL_Expr_shiftFrom p TT) = CL_typeSortPW findQ TT
Proof
  simp [CL_typeSortPW_def, CL_typeSortPWGo_shiftFrom]
QED

(* Lean: ConLeche.headProofPW_shiftFrom  Verify_PropRead.lean:164 *)
Theorem CL_headProofPW_shiftFrom:
  !(findQ:CL_Name -> CL_ConstantInfo option) (findTableQ:CL_Name -> CL_ProjTable option) (p:num) (h:CL_Expr).
    CL_headProofPW findQ findTableQ (CL_Expr_shiftFrom p h) = CL_headProofPW findQ findTableQ h
Proof
  rpt gen_tac >> Cases_on `h` >>
  simp [CL_Expr_shiftFrom_def, CL_headProofPW_def] >>
  IF_CASES_TAC >> simp [CL_headProofPW_def, CL_typeSortPW_shiftFrom]
QED

(* Lean: ConLeche.proofPW_shiftFrom  Verify_PropRead.lean:173 *)
Theorem CL_proofPW_shiftFrom:
  !(findQ:CL_Name -> CL_ConstantInfo option) (findTableQ:CL_Name -> CL_ProjTable option) (p:num) (a:CL_Expr).
    CL_proofPW findQ findTableQ (CL_Expr_shiftFrom p a) = CL_proofPW findQ findTableQ a
Proof
  ntac 3 gen_tac >> Induct >> rpt gen_tac >>
  simp [CL_Expr_shiftFrom_def, CL_proofPW_def, CL_headProofPW_def] >>
  IF_CASES_TAC >> simp [CL_proofPW_def, CL_headProofPW_def, CL_typeSortPW_shiftFrom]
QED

(* Lean: ConLeche.notProofFast_shiftFrom  Verify_PropRead.lean:188 *)
Theorem CL_notProofFast_shiftFrom:
  !(findQ:CL_Name -> CL_ConstantInfo option) (findTableQ:CL_Name -> CL_ProjTable option) (p:num) (a:CL_Expr).
    CL_notProofFast findQ findTableQ (CL_Expr_shiftFrom p a) <=> CL_notProofFast findQ findTableQ a
Proof
  simp [CL_notProofFast_def, CL_proofPW_shiftFrom]
QED

(* Lean: ConLeche.isProofFast_shiftFrom  Verify_PropRead.lean:194 *)
Theorem CL_isProofFast_shiftFrom:
  !(findQ:CL_Name -> CL_ConstantInfo option) (findTableQ:CL_Name -> CL_ProjTable option) (p:num) (a:CL_Expr).
    CL_isProofFast findQ findTableQ (CL_Expr_shiftFrom p a) <=> CL_isProofFast findQ findTableQ a
Proof
  simp [CL_isProofFast_def, CL_proofPW_shiftFrom]
QED
