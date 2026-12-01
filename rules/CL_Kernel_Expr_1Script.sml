Theory CL_Kernel_Expr_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Kernel_Basis CLT_Kernel_Basis_And CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Empty CLT_Kernel_Basis_Eq
  CLT_Kernel_Basis_False CLT_Kernel_Basis_Names CLT_Kernel_Basis_Nat CLT_Kernel_Basis_Quot CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Inductives_IotaEq CLT_Kernel_Level
  CLT_Kernel_MixHash CLT_Kernel_Name CLT_Kernel_NatHash CLT_Kernel_PropRead CLT_Kernel_PropWhen
  CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Model_Rules_IORel CLT_Model_Rules_Inputs
  CLT_Model_Rules_Motive CLT_Prelude CLT_Rules_Rel CLT_Semantics_Interp CLT_Semantics_Sat
  CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted CLT_SetModel_Ops CLT_SetModel_Tower
  CLT_SetModel_TupleTower CLT_SetModel_Value CLT_SetTheory_Basic CLT_SetTheory_Core CLT_SetTheory_Derive_Choice
  CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpFam
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Natrec CLT_SetTheory_Derive_Omega
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Quot CLT_SetTheory_Derive_Sep
  CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Tg CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Univ
  CLT_Term_Const CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Denote_Lemmas
  CLT_Verify_Denote_OpenVars CLT_Verify_Denote_Pinned CLT_Verify_Denote_VClosed CLT_Verify_EnvPreds
  CLT_Verify_EnvWF CLT_Verify_Inductives_NestedRead CLT_Verify_InferLeaves CLT_Verify_Level CLT_Verify_ProjTele
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.instLawfulBEqLevel  Kernel_Expr.lean:132 *)
Theorem CL_instLawfulBEqLevel:
  (!a. CL_Level_beq a a) /\
  (!a b. CL_Level_beq a b ==> a = b)
Proof
  simp[CL_Level_beq_def]
QED

Triviality CL_expr_word_mod_bound:
  !z:word64. w2n (word_mod z 32768w) < 32768
Proof
  gen_tac >>
  `w2n z MOD 32768 < 32768` by simp[DIVISION] >>
  simp[word_mod_def, w2n_n2w, LESS_MOD]
QED

(* Lean: ConLeche.bvarOfData_lt  Kernel_Expr.lean:311 *)
Theorem CL_bvarOfData_lt:
  !w. w2n (CL_bvarOfData w) < 32768
Proof
  simp[CL_bvarOfData_def, CL_expr_word_mod_bound]
QED

(* Lean: ConLeche.fvarOfData_lt  Kernel_Expr.lean:314 *)
Theorem CL_fvarOfData_lt:
  !w. w2n (CL_fvarOfData w) < 32768
Proof
  simp[CL_fvarOfData_def, CL_expr_word_mod_bound]
QED

(* Lean: ConLeche.satSucc_lt  Kernel_Expr.lean:317 *)
Theorem CL_satSucc_lt:
  !n. w2n (CL_satSucc n) < 32768
Proof
  simp[CL_satSucc_def, CL_satRange_def, MIN_DEF] >>
  rw[] >> simp[LESS_MOD] >> decide_tac
QED

(* Lean: ConLeche.toNat_max  Kernel_Expr.lean:320 *)
Theorem CL_toNat_max:
  !a b. w2n (CL_UInt64_max a b) = MAX (w2n a) (w2n b)
Proof
  rw[CL_UInt64_max_def, WORD_LS, MAX_DEF] >>
  REWRITE_TAC[GSYM w2n_11] >> decide_tac
QED

(* Lean: ConLeche.toNat_sub_one  Kernel_Expr.lean:325 *)
Theorem CL_toNat_sub_one:
  !x:word64. w2n x <> 0 ==> w2n (x - 1w) = w2n x - 1
Proof
  rpt strip_tac >>
  `word_ls 1w x` by (simp[WORD_LS] >> decide_tac) >>
  simp[word_sub_w2n]
QED

(* Lean: ConLeche.satPred_lt  Kernel_Expr.lean:333 *)
Theorem CL_satPred_lt:
  !x. w2n x < 32768 ==> w2n (CL_satPred x) < 32768
Proof
  rw[CL_satPred_def] >>
  simp[SIMP_RULE (srw_ss()) [] CL_toNat_sub_one] >> decide_tac
QED

(* Lean: ConLeche.max_lt_32768  Kernel_Expr.lean:346 *)
Theorem CL_max_lt_32768:
  !a b. w2n a < 32768 ==> w2n b < 32768 ==>
    w2n (CL_UInt64_max a b) < 32768
Proof
  rw[CL_toNat_max, MAX_DEF]
QED

Triviality CL_expr_bvar_n2w:
  !n. CL_bvarOfData (n2w n) = n2w ((n MOD 2147483648) DIV 65536)
Proof
  gen_tac >>
  `(n MOD 18446744073709551616) DIV 65536 < 18446744073709551616` by
    (irule LESS_EQ_LESS_TRANS >> qexists_tac `n MOD 18446744073709551616` >>
     simp[DIV_LESS_EQ, MOD_LESS]) >>
  simp[CL_bvarOfData_def, word_mod_def, word_div_def, dimword_def, LESS_MOD] >>
  simp[DIV_MOD_MOD_DIV,
       SIMP_RULE (srw_ss()) [] (Q.SPECL [`8589934592`, `2147483648`] MOD_MULT_MOD)]
QED

(* Lean: ConLeche.bvarOfData_pack  Kernel_Expr.lean:350 *)
Theorem CL_bvarOfData_pack:
  !h b f lp. w2n b < 32768 ==> w2n f < 32768 ==>
    CL_bvarOfData (CL_packData h b f lp) = b
Proof
  rpt strip_tac >>
  qabbrev_tac `r = if lp then 1:num else 0` >>
  `r < 2` by rw[Abbr`r`] >>
  `(if lp then 1w else 0w):word64 = n2w r` by rw[Abbr`r`] >>
  `CL_packData h b f lp =
     n2w (w2n h * 4294967296 + w2n b * 65536 + w2n f * 2 + r)` by
    simp[CL_packData_def, word_mul_def, word_add_n2w] >>
  PURE_ASM_REWRITE_TAC [CL_expr_bvar_n2w] >>
  `w2n h * 4294967296 + w2n b * 65536 + w2n f * 2 + r =
   (w2n h * 2) * 2147483648 + (w2n b * 65536 + (w2n f * 2 + r))` by
    decide_tac >>
  `w2n f * 2 + r < 65536` by decide_tac >>
  `w2n b * 65536 + (w2n f * 2 + r) < 2147483648` by decide_tac >>
  `((w2n b * 65536 + (w2n f * 2 + r)) DIV 65536) = w2n b` by
    (irule DIV_MULT >> simp[]) >>
  `((w2n h * 2) * 2147483648 + (w2n b * 65536 + (w2n f * 2 + r)))
     MOD 2147483648 = w2n b * 65536 + (w2n f * 2 + r)` by
    simp[MOD_TIMES, LESS_MOD] >>
  PURE_ASM_REWRITE_TAC [n2w_w2n] >>
  `r + (65536 * w2n b + 2 * w2n f) = w2n b * 65536 + (w2n f * 2 + r)` by
    decide_tac >>
  PURE_ASM_REWRITE_TAC [n2w_w2n] >> simp[]
QED

(* Lean: ConLeche.Expr.bvarBRaw_lt  Kernel_Expr.lean:548 *)
Theorem CL_Expr_bvarBRaw_lt:
  !e. CL_Expr_bvarBRaw e < 32768
Proof
  simp[CL_Expr_bvarBRaw_def, CL_bvarOfData_lt]
QED

(* Lean: ConLeche.Expr.toNat_satSucc  Kernel_Expr.lean:552 *)
Theorem CL_Expr_toNat_satSucc:
  !n. w2n (CL_satSucc n) = MIN (n + 1) CL_satRange
Proof
  simp[CL_satSucc_def, CL_satRange_def, MIN_DEF] >>
  rw[] >> simp[LESS_MOD]
QED

(* Lean: ConLeche.Expr.toNat_satPred  Kernel_Expr.lean:557 *)
Theorem CL_Expr_toNat_satPred:
  !x. w2n x < 32768 ==> w2n (CL_satPred x) =
    (if w2n x = CL_satRange then CL_satRange else w2n x - 1)
Proof
  rpt strip_tac >>
  `(w2n x = 32767) <=> x = 32767w` by
    ACCEPT_TAC (REWRITE_RULE [EVAL ``w2n (32767w:word64)``]
                (ISPECL [``x:word64``, ``32767w:word64``] w2n_11)) >>
  rw[CL_satPred_def, CL_satRange_def] >>
  simp[SIMP_RULE (srw_ss()) [] CL_toNat_sub_one]
QED

(* Lean: ConLeche.Expr.bvarBRaw_bvar  Kernel_Expr.lean:571 *)
Theorem CL_Expr_bvarBRaw_bvar:
  !i. CL_Expr_bvarBRaw (CL_Expr_bvar i) = MIN (i + 1) CL_satRange
Proof
  simp[CL_Expr_bvarBRaw_def, CL_Expr_data_def, CL_bvarOfData_pack,
       CL_satSucc_lt, CL_Expr_toNat_satSucc]
QED

(* Lean: ConLeche.Expr.bvarBRaw_fvar  Kernel_Expr.lean:576 *)
Theorem CL_Expr_bvarBRaw_fvar:
  !idx ty. CL_Expr_bvarBRaw (CL_Expr_fvar idx ty) = 0
Proof
  simp[CL_Expr_bvarBRaw_def, CL_Expr_data_def, CL_bvarOfData_pack,
       CL_satSucc_lt]
QED
