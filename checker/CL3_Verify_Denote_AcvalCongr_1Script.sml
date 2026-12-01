Theory CL3_Verify_Denote_AcvalCongr_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Term_Syntax CLT_Verify_Denote CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_Basis_Names CLT_Kernel_ExprOps CL_Verify_EnvGuards_1 CLT_Kernel_CoreDefs CLT_Kernel_Level
  CL_Verify_EnvGuards_2 CLT_Verify_Level CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

val agree_at = fn names =>
  qpat_x_assum `!n. IS_SOME _ ==> _` (fn th =>
    MAP_EVERY (fn nm => qspec_then nm mp_tac th) names) >> simp [];

Theorem denote_acval_congr_ind:
  !acval1 env phi acval2.
    (!n. IS_SOME (CL_Env_findQ env n) ==> acval1 n = acval2 n) ==>
    !e d. CL_Verify_denote acval1 env phi d e = CL_Verify_denote acval2 env phi d e
Proof
  rpt gen_tac >> disch_tac >>
  measureInduct_on `CL_Expr_sizeB e` >>
  Cases_on `e` >>
  TRY (qmatch_goalsub_rename_tac `CL_Expr_lit lit` >> Cases_on `lit`) >>
  simp [CL_Verify_denote_def, CL_Expr_sizeB_def, CLT_sizeB_instantiate1]
  >- (qmatch_goalsub_rename_tac `CL_Env_findQ env nm` >>
      Cases_on `CL_Env_findQ env nm` >> simp [] >> agree_at [`nm`])
  >- (Cases_on `CL_natLitSupported env` >> simp [] >>
      drule CL_natLitSupported_inv >> rpt strip_tac >>
      agree_at [`CL_natZeroName`, `CL_natSuccName`])
  >- (Cases_on `CL_strLitSupported env` >> simp [] >>
      drule CL_strLitSupported_inv >> rpt strip_tac >>
      drule CL_natLitSupported_inv >> rpt strip_tac >>
      agree_at [`CL_stringOfListName`, `CL_listNilName`, `CL_listConsName`,
                `CL_charName`, `CL_charOfNatName`, `CL_natZeroName`, `CL_natSuccName`])
QED

(* Lean: ConLeche.Verify.denote_acval_congr  Verify_Denote_AcvalCongr.lean:32 *)
Theorem CL_Verify_denote_acval_congr:
  !(env:CL_Env) (phi:CL_Name -> num) (acval1:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (acval2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
    (!(n:CL_Name). IS_SOME (CL_Env_findQ env n) ==> acval1 n = acval2 n) ==>
    (!(d:num) (e:CL_Expr). CL_Verify_denote acval1 env phi d e = CL_Verify_denote acval2 env phi d e)
Proof
  metis_tac [denote_acval_congr_ind]
QED

(* Lean: ConLeche.Verify.denote_acvalWith_fresh  Verify_Denote_AcvalCongr.lean:105 *)
Theorem CL_Verify_denote_acvalWith_fresh:
  !(env:CL_Env) (phi:CL_Name -> num) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (n:CL_Name) (A:(CL_Name -> num) -> CL_Term_Term).
    CL_Env_findQ env n = NONE ==>
    (!(d:num) (e:CL_Expr).
       CL_Verify_denote (CL_Verify_acvalWith acval n A) env phi d e = CL_Verify_denote acval env phi d e)
Proof
  rpt gen_tac >> disch_tac >>
  irule CL_Verify_denote_acval_congr >>
  rpt strip_tac >>
  simp [FUN_EQ_THM, CL_Verify_acvalWith_def] >>
  gen_tac >> IF_CASES_TAC >> gvs []
QED
