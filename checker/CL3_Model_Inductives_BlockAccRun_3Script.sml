Theory CL3_Model_Inductives_BlockAccRun_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_LooseBVar_1 CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CL_Kernel_CoreDefs_1
  CLT_Kernel_ExprOps CL_Kernel_ExprOps_1 CL_Verify_Shift_2 CL_Verify_Denote_IndFrame_1 CLT_Verify_Shift
  CLT3_Kernel_Inductives_Positivity CLT_Term_Syntax CL3_Kernel_Inductives_Positivity_1
  CL3_Model_Inductives_StructEntryKit_1 CL3_Model_Inductives_StructEntryKit_2
  CL3_Model_Inductives_StructEntryKit_3 CL3_Model_Inductives_StructEntryKit_4
  CL3_Model_Inductives_StructEntryKit_5 CL3_Model_Inductives_StructEntryKit_6
  CL3_Model_Inductives_StructEntryKit_7 CL3_Model_Inductives_StructEntryKit_8
  CL3_Model_Inductives_StructEntryKit_9 CL3_Model_Inductives_NestPosAcc_1 CL3_Model_Inductives_NestPosAcc_2
  CL3_Model_Inductives_DeclaredShapes_1 CL3_Model_Inductives_DeclaredShapes_2
  CL3_Model_Inductives_DeclaredShapes_3 CL3_Model_Inductives_DeclaredShapes_4 CL3_Semantics_NoBVar_1
  CL3_Model_Inductives_BlockAccRun_1 CL3_Model_Inductives_BlockAccRun_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.u4_nestOccAt  Model_Inductives_BlockAccRun.lean:202 *)
Theorem CL_Model_u4_nestOccAt:
  !(b:num) (nF:num) (j:num) (l:num) (tyN:CL_Expr) (rest:CL_Expr) (xs:CL_Expr list) (x:CL_Expr).
    CL_openPisAtFvars nF tyN b = SOME (xs, rest) ==>
    CL_Expr_WScoped b tyN ==>
    ~CL_structUsedLater tyN 0 j ==>
    j < nF ==>
    j < l ==>
    oEL l xs = SOME x ==>
    ~CL_Expr_nestOcc [] (b + j) (b + j + 1) (CL_Expr_fvarTypeD x)
Proof
  rpt gen_tac >> ntac 6 disch_tac >>
  irule CL_Model_nestOcc_nil_of_leaves >>
  `j + 1 <= nF` by decide_tac >>
  `IS_SOME (CL_Expr_stripPis (j + 1) tyN)` by
    metis_tac [CL_Model_stripPis_of_openPis] >>
  `?bs r. CL_Expr_stripPis (j + 1) tyN = SOME (bs,r)` by
    (Cases_on `CL_Expr_stripPis (j + 1) tyN` >> gvs [] >> PairCases_on `x'` >> simp []) >>
  `~CL_Expr_hasLooseBVar 0 r` by
    fs [CL_structUsedLater_def, CL_Expr_hasLooseBVarB_eq] >>
  `!z. MEM z (CL_Expr_fvarLeaves tyN) ==> FST z <> b + j` by
    (rpt strip_tac >>
     `FST z < b` by metis_tac [CL_Expr_fvarLeaves_lt_of_wscoped] >> decide_tac) >>
  `!z. MEM z (CL_Expr_fvarLeaves x) ==> FST z <> b + j` by
    metis_tac [CL_Model_openPisAtFvars_leaf_free] >>
  `?ty. x = CL_Expr_fvar (b + l) ty` by metis_tac [CL_openPisAtFvars_index] >>
  fs [CL_Expr_fvarTypeD_def, CL_Expr_fvarLeaves_def]
QED

(* Lean: ConLeche.Model.u4_nestOcc  Model_Inductives_BlockAccRun.lean:222 *)
Theorem CL_Model_u4_nestOcc:
  !(ctx:CL_NestCtx) (nF:num) (j:num) (l:num) (tyN:CL_Expr) (rest:CL_Expr) (xs:CL_Expr list) (x:CL_Expr).
    CL_openPisAtFvars nF tyN (CL_NestCtx_hiAt ctx 0) = SOME (xs, rest) ==>
    CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0) tyN ==>
    ~CL_structUsedLater tyN 0 j ==>
    j < nF ==>
    j < l ==>
    oEL l xs = SOME x ==>
    ~CL_Expr_nestOcc [] (CL_NestCtx_hiAt ctx 0 + j) (CL_NestCtx_hiAt ctx 0 + j + 1) (CL_Expr_fvarTypeD x)
Proof
  metis_tac [CL_Model_u4_nestOccAt]
QED

(* Lean: ConLeche.Model.noBVar_or  Model_Inductives_BlockAccRun.lean:233 *)
Theorem CL_Model_noBVar_or:
  !(P1:num -> bool) (P2:num -> bool) (e:CL_Term_Term).
    CL_Semantics_NoBVar P1 e ==> CL_Semantics_NoBVar P2 e ==> CL_Semantics_NoBVar (\(i:num). P1 i \/ P2 i) e
Proof
  `!P Q:num -> bool.
    CL_Semantics_shiftP (\i. P i \/ Q i) =
      (\i. CL_Semantics_shiftP P i \/ CL_Semantics_shiftP Q i)` by
    (simp [FUN_EQ_THM] >> rpt gen_tac >> Cases_on `i` >> simp [CL_Semantics_shiftP_def]) >>
  rpt gen_tac >> qid_spec_tac `P2` >> qid_spec_tac `P1` >> qid_spec_tac `e` >>
  Induct >> simp [CL_Semantics_NoBVar_def] >>
  rpt strip_tac >> first_x_assum irule >> simp []
QED
