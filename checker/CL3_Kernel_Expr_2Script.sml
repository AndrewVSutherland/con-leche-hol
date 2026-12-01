Theory CL3_Kernel_Expr_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Expr CLT_Kernel_Expr CLT_Kernel_Name
  CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple CL_Kernel_Expr_1 CL3_Kernel_Expr_1
Libs intLib wordsLib blastLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* The LP flag is the low bit, independently of the other fields' bounds. *)
Triviality hasLP_pack:
  !h b f lp. CL_lpOfData (CL_packData h b f lp) <=> lp
Proof
  rpt gen_tac >>
  `!w:word64. word_mod w 2w = (0 -- 0) w` by
    simp[SIMP_RULE (srw_ss()) [] (Q.SPECL [`ww`, `0`] WORD_MOD_POW2)] >>
  Cases_on `lp` >> simp[CL_packData_def, CL_lpOfData_def] >> blastLib.BBLAST_TAC
QED

(* Lean: ConLeche.Expr.hasLP_fvar  Kernel_Expr.lean:714 *)
Theorem CL_Expr_hasLP_fvar:
  !(idx:num) (ty:CL_Expr). CL_Expr_hasLP (CL_Expr_fvar idx ty) <=> CL_Expr_hasLP ty
Proof
  simp[CL_Expr_hasLP_def, CL_Expr_data_def, hasLP_pack]
QED

(* Lean: ConLeche.Expr.hasLP_sort  Kernel_Expr.lean:719 *)
Theorem CL_Expr_hasLP_sort:
  !(u:CL_Level). CL_Expr_hasLP (CL_Expr_sort u) <=> CL_levelHasParam u
Proof
  simp[CL_Expr_hasLP_def, CL_Expr_data_def, hasLP_pack]
QED

(* Lean: ConLeche.Expr.hasLP_const  Kernel_Expr.lean:724 *)
Theorem CL_Expr_hasLP_const:
  !(n:CL_Name) (us:CL_Level list). CL_Expr_hasLP (CL_Expr_const n us) <=> CL_levelsHaveParam us
Proof
  simp[CL_Expr_hasLP_def, CL_Expr_data_def, hasLP_pack]
QED

(* Lean: ConLeche.Expr.hasLP_lit  Kernel_Expr.lean:729 *)
Theorem CL_Expr_hasLP_lit:
  !(l:CL_Literal). ~CL_Expr_hasLP (CL_Expr_lit l)
Proof
  simp[CL_Expr_hasLP_def, CL_Expr_data_def, hasLP_pack]
QED

(* Lean: ConLeche.Expr.hasLP_app  Kernel_Expr.lean:733 *)
Theorem CL_Expr_hasLP_app:
  !(f:CL_Expr) (a:CL_Expr). CL_Expr_hasLP (CL_Expr_app f a) <=> CL_Expr_hasLP f \/ CL_Expr_hasLP a
Proof
  simp[CL_Expr_hasLP_def, CL_Expr_data_def, hasLP_pack]
QED

(* Lean: ConLeche.Expr.hasLP_lam  Kernel_Expr.lean:741 *)
Theorem CL_Expr_hasLP_lam:
  !(ty:CL_Expr) (b:CL_Expr). CL_Expr_hasLP (CL_Expr_lam ty b) <=> CL_Expr_hasLP ty \/ CL_Expr_hasLP b
Proof
  simp[CL_Expr_hasLP_def, CL_Expr_data_def, hasLP_pack]
QED

(* Lean: ConLeche.Expr.hasLP_forallE  Kernel_Expr.lean:749 *)
Theorem CL_Expr_hasLP_forallE:
  !(ty:CL_Expr) (b:CL_Expr). CL_Expr_hasLP (CL_Expr_forallE ty b) <=> CL_Expr_hasLP ty \/ CL_Expr_hasLP b
Proof
  simp[CL_Expr_hasLP_def, CL_Expr_data_def, hasLP_pack]
QED

(* Lean: ConLeche.Expr.hasLP_letE  Kernel_Expr.lean:758 *)
Theorem CL_Expr_hasLP_letE:
  !(ty:CL_Expr) (v:CL_Expr) (b:CL_Expr).
    CL_Expr_hasLP (CL_Expr_letE ty v b) <=> (CL_Expr_hasLP ty \/ CL_Expr_hasLP v) \/ CL_Expr_hasLP b
Proof
  simp[CL_Expr_hasLP_def, CL_Expr_data_def, hasLP_pack]
QED

(* Lean: ConLeche.Expr.hasLP_proj  Kernel_Expr.lean:769 *)
Theorem CL_Expr_hasLP_proj:
  !(s:CL_Name) (i:num) (e:CL_Expr). CL_Expr_hasLP (CL_Expr_proj s i e) <=> CL_Expr_hasLP e
Proof
  simp[CL_Expr_hasLP_def, CL_Expr_data_def, hasLP_pack]
QED

(* Lean: ConLeche.Expr.mkBvar_eq  Kernel_Expr.lean:1393 *)
Theorem CL_Expr_mkBvar_eq:
  !(i:num). CL_Expr_mkBvar i = CL_Expr_bvar i
Proof
  rw[CL_Expr_mkBvar_def, CL_Expr_bvarPool_def] >>
  fs[EL_MAP, LENGTH_COUNT_LIST, EL_COUNT_LIST]
QED
