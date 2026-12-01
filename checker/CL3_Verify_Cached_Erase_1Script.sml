Theory CL3_Verify_Cached_Erase_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Expr CLT3_Kernel_ExprOps CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CL_Kernel_ExprOps_1 CL_Kernel_Expr_2 CL3_Kernel_ExprOps_1
  CL3_Kernel_ExprOps_2 CL3_Verify_Shift_1 CL3_Verify_Shift_2
Libs intLib wordsLib blastLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.bvarB_le  Verify_Cached_Erase.lean:53 *)
Theorem CL_Expr_bvarB_le:
  !(e:CL_Expr) (d:num). CL_Expr_bvarB e <= d ==> CL_Expr_looseBVarsBounded d e
Proof
  simp [CL_Expr_looseBVarsBounded_iff, GSYM CL_Expr_bvarB_eq]
QED

(* Lean: ConLeche.Expr.fvarB_le  Verify_Cached_Erase.lean:59 *)
Theorem CL_Expr_fvarB_le:
  !(e:CL_Expr) (d:num). CL_Expr_fvarB e <= d ==> CL_Expr_fvarsBelow d e
Proof
  simp [CL_Expr_fvarsBelow_iff, GSYM CL_Expr_fvarB_eq]
QED

Theorem CL_lpOfData_packData:
  !h b f lp. CL_lpOfData (CL_packData h b f lp) <=> lp
Proof
  let
    val mod2 = SIMP_RULE (srw_ss()) []
      (GEN_ALL (Q.SPEC `0` (Q.ISPEC `(w:word64)` WORD_MOD_POW2)))
  in
    rpt gen_tac >> Cases_on `lp` >>
    simp [CL_lpOfData_def, CL_packData_def, mod2] >> blastLib.BBLAST_TAC
  end
QED

Theorem CL_Expr_hasLP_eq:
  !e. CL_Expr_hasLP e <=> CL_Expr_hasLevelParam e
Proof
  `!u. CL_levelHasParam u <=> CL_Level_hasParam u` by
    (Induct >> simp [CL_levelHasParam_def, CL_Level_hasParam_def]) >>
  `!us. CL_levelsHaveParam us <=> EXISTS CL_Level_hasParam us` by
    (Induct >> simp [CL_levelsHaveParam_def]) >>
  REWRITE_TAC [CL_Expr_hasLP_def] >> Induct >>
  simp [CL_Expr_data_def, CL_lpOfData_packData, CL_Expr_hasLevelParam_def]
QED

(* Lean: ConLeche.Expr.hasLP_false  Verify_Cached_Erase.lean:68 *)
Theorem CL_Expr_hasLP_false:
  !(e:CL_Expr) (ks:CL_Name list) (us:CL_Level list).
    ~CL_Expr_hasLP e ==> CL_Expr_instantiateLevelParams ks us e = e
Proof
  simp [CL_Expr_hasLP_eq, CL_Expr_instantiateLevelParams_eq_self]
QED

(* Lean: ConLeche.Expr.beq_eq  Verify_Cached_Erase.lean:81 *)
Theorem CL_Expr_beq_eq:
  !(a:CL_Expr) (b:CL_Expr). CL_Expr_beq a b ==> a = b
Proof
  simp [CL_Expr_beq_def]
QED

(* Lean: ConLeche.Expr.beq_self  Verify_Cached_Erase.lean:85 *)
Theorem CL_Expr_beq_self:
  !(a:CL_Expr). CL_Expr_beq a a
Proof
  simp [CL_Expr_beq_def]
QED

(* Lean: ConLeche.Expr.beq_sound  Verify_Cached_Erase.lean:89 *)
Theorem CL_Expr_beq_sound:
  !(a:CL_Expr) (b:CL_Expr). a = b ==> a = b
Proof
  simp []
QED
