Theory CL3_Kernel_Expr_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Expr CLT_Kernel_Expr CLT_Kernel_Name
  CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple CL_Kernel_Expr_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality pack_as_n2w:
  !h b f lp. CL_packData h b f lp =
    n2w (w2n h * 4294967296 + w2n b * 65536 + w2n f * 2 + (if lp then 1 else 0))
Proof
  rpt gen_tac >> Cases_on `lp` >> simp[CL_packData_def, word_mul_def, word_add_n2w]
QED

Triviality fvar_n2w:
  !n. CL_fvarOfData (n2w n) = n2w ((n MOD 65536) DIV 2)
Proof
  gen_tac >>
  `(n MOD 18446744073709551616) DIV 2 < 18446744073709551616` by
    (irule LESS_EQ_LESS_TRANS >> qexists_tac `n MOD 18446744073709551616` >>
     simp[DIV_LESS_EQ, MOD_LESS]) >>
  simp[CL_fvarOfData_def, word_mod_def, word_div_def, dimword_def, LESS_MOD] >>
  simp[DIV_MOD_MOD_DIV,
       SIMP_RULE (srw_ss()) [] (Q.SPECL [`281474976710656`, `65536`] MOD_MULT_MOD)]
QED

(* Lean: ConLeche.fvarOfData_pack  Kernel_Expr.lean:359 *)
Theorem CL_fvarOfData_pack:
  !(h:word64) (b:word64) (f:word64) (lp:bool).
    w2n b < 32768 ==> w2n f < 32768 ==> CL_fvarOfData (CL_packData h b f lp) = f
Proof
  rpt strip_tac >>
  REWRITE_TAC [pack_as_n2w, fvar_n2w] >>
  qabbrev_tac `r = if lp then 1:num else 0` >>
  `r < 2` by rw[Abbr`r`] >>
  `w2n h * 4294967296 + w2n b * 65536 + w2n f * 2 + r =
   (w2n h * 65536 + w2n b) * 65536 + (w2n f * 2 + r)` by decide_tac >>
  `w2n f * 2 + r < 65536` by decide_tac >>
  `((w2n f * 2 + r) DIV 2) = w2n f` by (irule DIV_MULT >> simp[]) >>
  ASM_SIMP_TAC (srw_ss()) [MOD_TIMES, LESS_MOD, n2w_w2n]
QED

(* Lean: ConLeche.lpOfData_pack  Kernel_Expr.lean:368 *)
Theorem CL_lpOfData_pack:
  !(h:word64) (b:word64) (f:word64) (lp:bool).
    w2n b < 32768 ==> w2n f < 32768 ==> (CL_lpOfData (CL_packData h b f lp) <=> lp)
Proof
  rpt strip_tac >>
  REWRITE_TAC [CL_lpOfData_def, pack_as_n2w, word_mod_def] >>
  qabbrev_tac `r = if lp then 1:num else 0` >>
  `r < 2` by rw[Abbr`r`] >>
  `w2n h * 4294967296 + w2n b * 65536 + w2n f * 2 + r =
   (w2n h * 2147483648 + w2n b * 32768 + w2n f) * 2 + r` by decide_tac >>
  simp[dimword_def,
       SIMP_RULE (srw_ss()) [] (Q.SPECL [`9223372036854775808`, `2`] MOD_MULT_MOD),
       MOD_TIMES, LESS_MOD, Abbr`r`] >> Cases_on `lp` >> simp[]
QED

(* Lean: ConLeche.Expr.fvarBRaw_lt  Kernel_Expr.lean:550 *)
Theorem CL_Expr_fvarBRaw_lt:
  !(e:CL_Expr). CL_Expr_fvarBRaw e < 32768
Proof
  simp[CL_Expr_fvarBRaw_def, CL_fvarOfData_lt]
QED

(* Lean: ConLeche.Expr.fvarBRaw_bvar  Kernel_Expr.lean:644 *)
Theorem CL_Expr_fvarBRaw_bvar:
  !(i:num). CL_Expr_fvarBRaw (CL_Expr_bvar i) = 0
Proof
  simp[CL_Expr_fvarBRaw_def, CL_Expr_data_def, CL_fvarOfData_pack, CL_satSucc_lt]
QED

(* Lean: ConLeche.Expr.fvarBRaw_fvar  Kernel_Expr.lean:648 *)
Theorem CL_Expr_fvarBRaw_fvar:
  !(idx:num) (ty:CL_Expr). CL_Expr_fvarBRaw (CL_Expr_fvar idx ty) = MIN (idx + 1) CL_satRange
Proof
  simp[CL_Expr_fvarBRaw_def, CL_Expr_data_def, CL_fvarOfData_pack, CL_satSucc_lt, CL_Expr_toNat_satSucc]
QED

(* Lean: ConLeche.Expr.fvarBRaw_sort  Kernel_Expr.lean:653 *)
Theorem CL_Expr_fvarBRaw_sort:
  !(u:CL_Level). CL_Expr_fvarBRaw (CL_Expr_sort u) = 0
Proof
  simp[CL_Expr_fvarBRaw_def, CL_Expr_data_def, CL_fvarOfData_pack]
QED

(* Lean: ConLeche.Expr.fvarBRaw_const  Kernel_Expr.lean:657 *)
Theorem CL_Expr_fvarBRaw_const:
  !(n:CL_Name) (us:CL_Level list). CL_Expr_fvarBRaw (CL_Expr_const n us) = 0
Proof
  simp[CL_Expr_fvarBRaw_def, CL_Expr_data_def, CL_fvarOfData_pack]
QED

(* Lean: ConLeche.Expr.fvarBRaw_lit  Kernel_Expr.lean:662 *)
Theorem CL_Expr_fvarBRaw_lit:
  !(l:CL_Literal). CL_Expr_fvarBRaw (CL_Expr_lit l) = 0
Proof
  simp[CL_Expr_fvarBRaw_def, CL_Expr_data_def, CL_fvarOfData_pack]
QED

(* Lean: ConLeche.Expr.fvarBRaw_app  Kernel_Expr.lean:666 *)
Theorem CL_Expr_fvarBRaw_app:
  !(f:CL_Expr) (a:CL_Expr).
    CL_Expr_fvarBRaw (CL_Expr_app f a) = MAX (CL_Expr_fvarBRaw f) (CL_Expr_fvarBRaw a)
Proof
  simp[CL_Expr_fvarBRaw_def, CL_Expr_data_def, CL_fvarOfData_pack,
       CL_max_lt_32768, CL_satPred_lt, CL_bvarOfData_lt, CL_fvarOfData_lt] >>
  simp[CL_toNat_max]
QED

(* Lean: ConLeche.Expr.fvarBRaw_lam  Kernel_Expr.lean:674 *)
Theorem CL_Expr_fvarBRaw_lam:
  !(ty:CL_Expr) (b:CL_Expr).
    CL_Expr_fvarBRaw (CL_Expr_lam ty b) = MAX (CL_Expr_fvarBRaw ty) (CL_Expr_fvarBRaw b)
Proof
  simp[CL_Expr_fvarBRaw_def, CL_Expr_data_def, CL_fvarOfData_pack,
       CL_max_lt_32768, CL_satPred_lt, CL_bvarOfData_lt, CL_fvarOfData_lt] >>
  simp[CL_toNat_max]
QED

(* Lean: ConLeche.Expr.fvarBRaw_forallE  Kernel_Expr.lean:682 *)
Theorem CL_Expr_fvarBRaw_forallE:
  !(ty:CL_Expr) (b:CL_Expr).
    CL_Expr_fvarBRaw (CL_Expr_forallE ty b) = MAX (CL_Expr_fvarBRaw ty) (CL_Expr_fvarBRaw b)
Proof
  simp[CL_Expr_fvarBRaw_def, CL_Expr_data_def, CL_fvarOfData_pack,
       CL_max_lt_32768, CL_satPred_lt, CL_bvarOfData_lt, CL_fvarOfData_lt] >>
  simp[CL_toNat_max]
QED

(* Lean: ConLeche.Expr.fvarBRaw_letE  Kernel_Expr.lean:690 *)
Theorem CL_Expr_fvarBRaw_letE:
  !(ty:CL_Expr) (v:CL_Expr) (b:CL_Expr).
    CL_Expr_fvarBRaw (CL_Expr_letE ty v b) =
      MAX (MAX (CL_Expr_fvarBRaw ty) (CL_Expr_fvarBRaw v)) (CL_Expr_fvarBRaw b)
Proof
  simp[CL_Expr_fvarBRaw_def, CL_Expr_data_def, CL_fvarOfData_pack,
       CL_max_lt_32768, CL_satPred_lt, CL_bvarOfData_lt, CL_fvarOfData_lt] >>
  simp[CL_toNat_max]
QED

(* Lean: ConLeche.Expr.fvarBRaw_proj  Kernel_Expr.lean:702 *)
Theorem CL_Expr_fvarBRaw_proj:
  !(s:CL_Name) (i:num) (e:CL_Expr). CL_Expr_fvarBRaw (CL_Expr_proj s i e) = CL_Expr_fvarBRaw e
Proof
  simp[CL_Expr_fvarBRaw_def, CL_Expr_data_def, CL_fvarOfData_pack,
       CL_bvarOfData_lt, CL_fvarOfData_lt]
QED

(* Lean: ConLeche.Expr.hasLP_bvar  Kernel_Expr.lean:710 *)
Theorem CL_Expr_hasLP_bvar:
  !(i:num). ~CL_Expr_hasLP (CL_Expr_bvar i)
Proof
  simp[CL_Expr_hasLP_def, CL_Expr_data_def, CL_lpOfData_pack, CL_satSucc_lt]
QED
