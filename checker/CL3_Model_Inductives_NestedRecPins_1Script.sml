Theory CL3_Model_Inductives_NestedRecPins_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level
  CLT_Kernel_Name CLT_Verify_Denote_OpenVars CL_Verify_Subst_1 CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2 CL3_Verify_AbstractRange_1
  CL3_Verify_Inductives_TargetAuxFire_1 CL3_Verify_Inductives_TargetAuxFire_2
  CL3_Verify_Inductives_TargetAuxFire_3 CL3_Verify_Inductives_TargetAuxFire_4
  CL3_Verify_Inductives_TargetAuxFire_5 CL3_Verify_Subst_1 CL3_Verify_Subst_2 CL3_Verify_Subst_3
  CL3_Verify_Subst_4 CL3_Verify_Subst_5 CL3_Verify_Subst_6 CL3_Verify_Inductives_DirectGen_1
  CL3_Verify_Inductives_DirectGen_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.instSeq_abstractRange_open  Model_Inductives_NestedRecPins.lean:42 *)
Theorem CL_instSeq_abstractRange_open:
  !(pre:CL_Expr list).
    (!(j:num). j < LENGTH pre ==> (?(ty:CL_Expr). EL j pre = CL_Expr_fvar j ty)) ==>
    (!(x:CL_Expr) (c:num).
       CL_Expr_looseBVarsBounded c x ==>
       (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves x) ==> FST l < LENGTH pre) ==>
       CL_Expr_ErasedEq
         (CL_Expr_instSeq pre (c + LENGTH pre - 1) (CL_Expr_abstractRange x 0 (LENGTH pre) c))
         x)
Proof
  gen_tac >> strip_tac >>
  ‘!a. MEM a pre ==> CL_Expr_looseBVarsBounded 0 a’ by
    (pure_rewrite_tac [MEM_EL] >> rpt strip_tac >>
     ‘?ty. EL n pre = CL_Expr_fvar n ty’ by metis_tac [] >>
     fs [CL_Expr_looseBVarsBounded_def]) >>
  Cases_on ‘LENGTH pre’ >-
    (‘pre = []’ by fs [] >>
     simp [CL_abstractRange_zero, CL_Expr_instSeq_def, CL_Expr_ErasedEq_rfl]) >>
  ‘!c. c + SUC n - 1 = c + n’ by intLib.ARITH_TAC >>
  asm_rewrite_tac [] >>
  ‘!c. LENGTH pre <= c + n + 1’ by
    (asm_rewrite_tac [] >> intLib.ARITH_TAC) >>
  Induct >>
  simp [CL_Expr_abstractRange_def, CL_Expr_looseBVarsBounded_def,
        CL_Expr_fvarLeaves_def, DISJ_IMP_THM, FORALL_AND_THM,
        CL_Expr_instSeq_app, CL_instSeq_proj, CL_instSeq_lam,
        CL_instSeq_letE, CL_Expr_instSeq_forallE, AC ADD_ASSOC ADD_COMM,
        CL_Expr_ErasedEq_def] >>
  rpt strip_tac
  >~ [‘CL_Expr_ErasedEq _ (CL_Expr_bvar _)’] >-
    (rename1 ‘CL_Expr_ErasedEq _ (CL_Expr_bvar i)’ >>
     ‘i + LENGTH pre <= c + n’ by (fs [] >> intLib.ARITH_TAC) >>
     simp [CL_instSeq_bvar_below, CL_Expr_ErasedEq_rfl])
  >~ [‘CL_Expr_ErasedEq _ (CL_Expr_fvar _ _)’] >-
    (rename1 ‘CL_Expr_ErasedEq _ (CL_Expr_fvar j ty)’ >>
     qmatch_goalsub_abbrev_tac ‘CL_Expr_bvar kk’ >>
     ‘j < LENGTH pre’ by fs [] >>
     ‘?ty2. EL j pre = CL_Expr_fvar j ty2’ by metis_tac [] >>
     ‘kk <= c + n /\ c + n - kk = j’ by
       (fs [Abbr ‘kk’] >> intLib.ARITH_TAC) >>
     qspecl_then [‘pre’, ‘c + n’, ‘kk’] mp_tac CL_Expr_instSeq_bvar >>
     simp [oEL_THM] >> disch_then (SUBST1_TAC o SYM) >>
     simp [CL_Expr_ErasedEq_def]) >>
  fs [AC ADD_ASSOC ADD_COMM, CL_Expr_ErasedEq_rfl, CL_Expr_instSeq_eq_self, CL_Expr_looseBVarsBounded_def] >>
  ‘c + (n + 1) = (c + 1) + n’ by intLib.ARITH_TAC >>
  pop_assum SUBST1_TAC >> metis_tac []
QED
