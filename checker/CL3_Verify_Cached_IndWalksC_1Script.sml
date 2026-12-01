Theory CL3_Verify_Cached_IndWalksC_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT3_Cached_ExprNodes CLT3_Kernel_ExprOps CLT3_Cached_ExprOpsC CL_Kernel_Name_1
  CLT_Kernel_ExprOps CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_AbstractRange_1 CL3_Verify_Cached_OpsC_1
  CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5
  CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9
  CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13
  CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15 CL3_Verify_Cached_OpsC_16 CL3_Verify_Cached_OpsC_17
  CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19 CL3_Verify_Cached_OpsC_20 CL3_Cached_ExprNodes_1
  CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_Inductives_RecCheck_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.replaceFVars_of_fvarRange_zero  Verify_Cached_IndWalksC.lean:29 *)
Theorem CL_Expr_replaceFVars_of_fvarRange_zero:
  !(f:num -> CL_Expr option) (e:CL_Expr). CL_Expr_fvarRange e = 0 ==> CL_Expr_replaceFVars f e = e
Proof
  gen_tac >> Induct >>
  simp [CL_Expr_fvarRange_def, CL_Expr_replaceFVars_def] >>
  rw [] >> fs []
QED

(* Lean: ConLeche.Expr.replaceFVarsP_spec  Verify_Cached_IndWalksC.lean:37 *)
Theorem CL_Expr_replaceFVarsP_spec:
  !(f:num -> CL_Expr option) (e:CL_Expr). CL_Expr_replaceFVarsP f e = CL_Expr_replaceFVars f e
Proof
  gen_tac >> Induct >>
  ONCE_REWRITE_TAC [CL_Expr_replaceFVarsP_def] >>
  REWRITE_TAC [CL_Expr_fvarB_eq] >>
  rpt strip_tac >> TRY COND_CASES_TAC >>
  simp [CL_Expr_replaceFVars_of_fvarRange_zero] >>
  simp [CL_Expr_replaceFVars_def,
        CL_Expr_mkApp_eq, CL_Expr_mkLam_eq, CL_Expr_mkForallE_eq,
        CL_Expr_mkLetE_eq, CL_Expr_mkProj_eq]
QED

(* Lean: ConLeche.Expr.replaceFVarsC_spec  Verify_Cached_IndWalksC.lean:50 *)
Theorem CL_Expr_replaceFVarsC_spec:
  !(f:num -> CL_Expr option) (e:CL_Expr). CL_Expr_replaceFVarsC f e = CL_Expr_replaceFVars f e
Proof
  rw [CL_Expr_replaceFVarsC_def, CL_Expr_fvarB_eq,
      CL_Expr_replaceFVars_of_fvarRange_zero, CL_Expr_replaceFVarsP_spec]
QED

(* Lean: ConLeche.Expr.nestOccP_spec  Verify_Cached_IndWalksC.lean:61 *)
Theorem CL_Expr_nestOccP_spec:
  !(names:CL_Name list) (lo:num) (hi:num) (e:CL_Expr).
    CL_Expr_nestOccP names lo hi e <=> CL_Expr_nestOcc names lo hi e
Proof
  rpt gen_tac >> Induct_on `e` >>
  simp [CL_Expr_nestOccP_def, CL_Expr_nestOcc_def]
QED

(* Lean: ConLeche.Expr.nestOccC_spec  Verify_Cached_IndWalksC.lean:67 *)
Theorem CL_Expr_nestOccC_spec:
  !(names:CL_Name list) (lo:num) (hi:num) (e:CL_Expr).
    CL_Expr_nestOccC names lo hi e <=> CL_Expr_nestOcc names lo hi e
Proof
  simp [CL_Expr_nestOccC_def, CL_Expr_nestOccP_spec]
QED

(* Lean: ConLeche.Expr.mentionsAnyConstP_spec  Verify_Cached_IndWalksC.lean:72 *)
Theorem CL_Expr_mentionsAnyConstP_spec:
  !(names:CL_Name list) (e:CL_Expr). CL_Expr_mentionsAnyConstP names e <=> CL_Expr_mentionsAnyConst names e
Proof
  gen_tac >> Induct >>
  simp [CL_Expr_mentionsAnyConstP_def, CL_Expr_mentionsAnyConst_def]
QED

(* Lean: ConLeche.Expr.mentionsAnyConstC_spec  Verify_Cached_IndWalksC.lean:78 *)
Theorem CL_Expr_mentionsAnyConstC_spec:
  !(names:CL_Name list) (e:CL_Expr). CL_Expr_mentionsAnyConstC names e <=> CL_Expr_mentionsAnyConst names e
Proof
  simp [CL_Expr_mentionsAnyConstC_def, CL_Expr_mentionsAnyConstP_spec]
QED

(* Lean: ConLeche.Expr.piDomsMentionAnyC_spec  Verify_Cached_IndWalksC.lean:83 *)
Theorem CL_Expr_piDomsMentionAnyC_spec:
  !(names:CL_Name list) (e:CL_Expr). CL_Expr_piDomsMentionAnyC names e <=> CL_Expr_piDomsMentionAny names e
Proof
  gen_tac >> Induct >>
  simp [CL_Expr_piDomsMentionAnyC_def, CL_Expr_piDomsMentionAny_def,
        CL_Expr_mentionsAnyConstC_spec]
QED

(* Lean: ConLeche.Expr.closeTelescopeGoC_eq  Verify_Cached_IndWalksC.lean:91 *)
Theorem CL_Expr_closeTelescopeGoC_eq:
  !(i:num) (k:num) (bs:CL_Expr list) (body:CL_Expr).
    CL_Expr_closeTelescopeGoC i k bs body = CL_Expr_abstractRange (CL_closeTelescope bs (i + k) body) i k 0
Proof
  gen_tac >> Induct_on `bs` >>
  simp [CL_Expr_closeTelescopeGoC_def, CL_closeTelescope_def,
        CL_Expr_abstractRangeC_spec, CL_Expr_mkForallE_eq,
        CL_Expr_abstractRange_def] >>
  ONCE_REWRITE_TAC [CL_abstractRange_succ] >> simp []
QED

(* Lean: ConLeche.Expr.closeTelescopeC_eq  Verify_Cached_IndWalksC.lean:101 *)
Theorem CL_Expr_closeTelescopeC_eq:
  !(bs:CL_Expr list) (i:num) (body:CL_Expr). CL_Expr_closeTelescopeC bs i body = CL_closeTelescope bs i body
Proof
  simp [CL_Expr_closeTelescopeC_def, CL_Expr_closeTelescopeGoC_eq, CL_abstractRange_zero]
QED

(* Lean: ConLeche.Expr.closeLamsGoC_eq  Verify_Cached_IndWalksC.lean:106 *)
Theorem CL_Expr_closeLamsGoC_eq:
  !(i:num) (k:num) (bs:CL_Expr list) (body:CL_Expr).
    CL_Expr_closeLamsGoC i k bs body = CL_Expr_abstractRange (CL_closeLams bs (i + k) body) i k 0
Proof
  gen_tac >> Induct_on `bs` >>
  simp [CL_Expr_closeLamsGoC_def, CL_closeLams_def,
        CL_Expr_abstractRangeC_spec, CL_Expr_mkLam_eq,
        CL_Expr_abstractRange_def] >>
  ONCE_REWRITE_TAC [CL_abstractRange_succ] >> simp []
QED

(* Lean: ConLeche.Expr.closeLamsC_eq  Verify_Cached_IndWalksC.lean:115 *)
Theorem CL_Expr_closeLamsC_eq:
  !(bs:CL_Expr list) (i:num) (body:CL_Expr). CL_Expr_closeLamsC bs i body = CL_closeLams bs i body
Proof
  simp [CL_Expr_closeLamsC_def, CL_Expr_closeLamsGoC_eq, CL_abstractRange_zero]
QED

(* Lean: ConLeche.Expr.abstractPrefixC_eq  Verify_Cached_IndWalksC.lean:120 *)
Theorem CL_Expr_abstractPrefixC_eq:
  !(k:num) (c:num) (e:CL_Expr). CL_Expr_abstractPrefixC k c e = CL_Expr_abstractPrefix k c e
Proof
  REWRITE_TAC [CL_Expr_abstractPrefixC_def, CL_Expr_abstractRangeC_spec] >>
  Induct >> simp [CL_Expr_abstractPrefix_def, CL_abstractRange_zero] >>
  simp [ADD1] >> ONCE_REWRITE_TAC [CL_abstractRange_succ] >> simp []
QED

(* Lean: ConLeche.Expr.targetAbsP_spec  Verify_Cached_IndWalksC.lean:131 *)
Theorem CL_Expr_targetAbsP_spec:
  !(names:CL_Name list) (lvls:CL_Level list) (holes:CL_Expr list) (e:CL_Expr).
    CL_Expr_targetAbsP names lvls holes e = CL_targetAbs names lvls holes e
Proof
  rpt gen_tac >> Induct_on `e` >>
  simp [CL_Expr_targetAbsP_def, CL_targetAbs_def, CL_Expr_targetAbsConst_def,
        CL_Expr_mkApp_eq, CL_Expr_mkLam_eq, CL_Expr_mkForallE_eq,
        CL_Expr_mkLetE_eq, CL_Expr_mkProj_eq]
QED
