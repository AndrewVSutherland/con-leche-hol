Theory CL3_Verify_Inductives_TargetAuxFire_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CL_Verify_Subst_1 CL3_Verify_AbstractRange_1 CL3_Verify_Subst_1
  CL3_Verify_Subst_2 CL3_Verify_Subst_3 CL3_Verify_Subst_4 CL3_Verify_Subst_5 CL3_Verify_Subst_6
  CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2 CL3_Verify_Inductives_DirectGen_1 CL3_Verify_Inductives_DirectGen_2
  CL3_Verify_Inductives_TargetAuxFire_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.abstractRange_instSeq_open  Verify_Inductives_TargetAuxFire.lean:102 *)
Theorem CL_abstractRange_instSeq_open:
  !(pre:CL_Expr list).
    (!(j:num). j < LENGTH pre ==> (?(ty:CL_Expr). EL j pre = CL_Expr_fvar j ty)) ==>
    (!(p:CL_Expr) (c:num).
       ~CL_Expr_hasFvar p ==>
       CL_Expr_looseBVarsBounded (c + LENGTH pre) p ==>
       CL_Expr_abstractRange (CL_Expr_instSeq pre (c + LENGTH pre - 1) p) 0 (LENGTH pre) c = p)
Proof
  gen_tac >> disch_tac >>
  ‘!a. MEM a pre ==> CL_Expr_looseBVarsBounded 0 a’ by
    (gen_tac >> simp [MEM_EL, PULL_EXISTS] >>
     qx_gen_tac ‘j’ >> strip_tac >>
     qpat_x_assum ‘!j. j < LENGTH pre ==> _’ (qspec_then ‘j’ mp_tac) >>
     asm_simp_tac (srw_ss()) [] >> strip_tac >>
     gvs [CL_Expr_looseBVarsBounded_def]) >>
  Cases_on ‘pre = []’ >- gvs [CL_Expr_instSeq_def, CL_abstractRange_zero] >>
  ‘0 < LENGTH pre’ by (Cases_on ‘pre’ >> fs []) >>
  Induct_on ‘p’ >>
  simp [CL_Expr_hasFvar_def, CL_Expr_looseBVarsBounded_def] >>
  rpt strip_tac >>
  TRY (simp [CL_Expr_instSeq_eq_self, CL_Expr_looseBVarsBounded_def,
             CL_Expr_abstractRange_def] >> NO_TAC) >>
  TRY (simp [CL_Expr_instSeq_app, CL_instSeq_proj, CL_Expr_abstractRange_def] >> NO_TAC) >>
  TRY (
    ‘c + (LENGTH pre + 1) = (c + 1) + LENGTH pre’ by decide_tac >>
    pop_assum (fn arith =>
      qpat_x_assum ‘CL_Expr_looseBVarsBounded (_ + (LENGTH (pre:CL_Expr list) + 1)) _’
        (assume_tac o ONCE_REWRITE_RULE [arith])) >>
    ‘LENGTH pre <= c + LENGTH pre - 1 + 1’ by decide_tac >>
    ‘c + LENGTH pre - 1 + 1 = (c + 1) + LENGTH pre - 1’ by decide_tac >>
    qpat_x_assum ‘_ = (c + 1) + LENGTH pre - 1’ (fn shift =>
      asm_simp_tac bool_ss [CL_instSeq_lam, CL_Expr_instSeq_forallE, CL_instSeq_letE,
                            CL_Expr_abstractRange_def, CL_Expr_11] >>
      asm_simp_tac bool_ss [shift]) >> NO_TAC) >>
  qmatch_goalsub_rename_tac ‘CL_Expr_bvar n’ >>
  Cases_on ‘n < c’
  >- (‘n + LENGTH pre <= c + LENGTH pre - 1’ by decide_tac >>
      simp [CL_instSeq_bvar_below, CL_Expr_abstractRange_def]) >>
  ‘n <= c + LENGTH pre - 1’ by decide_tac >>
  ‘c + LENGTH pre - 1 - n < LENGTH pre’ by decide_tac >>
  drule_all (Q.SPECL [‘pre’, ‘c + LENGTH pre - 1’, ‘n’] CL_Expr_instSeq_bvar) >>
  simp [oEL_THM] >>
  qpat_x_assum ‘!j. j < LENGTH pre ==> _’
    (qspec_then ‘c + LENGTH pre - 1 - n’ mp_tac) >>
  simp [] >> strip_tac >> simp [] >>
  disch_then (SUBST1_TAC o SYM) >> simp [CL_Expr_abstractRange_def] >>
  decide_tac
QED
