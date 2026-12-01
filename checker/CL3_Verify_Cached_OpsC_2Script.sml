Theory CL3_Verify_Cached_OpsC_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Verify_Cached_OpsC_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.OptEr  Verify_Cached_OpsC.lean:68 *)
Definition CL_Expr_OptEr_def:
  ((CL_Expr_OptEr : CL_Expr option -> CL_Expr option -> bool) NONE NONE <=> T) /\
  ((CL_Expr_OptEr : CL_Expr option -> CL_Expr option -> bool) (SOME (e:CL_Expr)) (SOME (x:CL_Expr)) <=>
     e = x) /\
  ((CL_Expr_OptEr : CL_Expr option -> CL_Expr option -> bool) _ _ <=> F)
End

(* Lean: ConLeche.Expr.getAppArgsAccC_spec  Verify_Cached_OpsC.lean:77 *)
Theorem CL_Expr_getAppArgsAccC_spec:
  !(e:CL_Expr) (acc:CL_Expr list). CL_Expr_getAppArgsAccC e acc = CL_Expr_getAppArgs e ++ acc
Proof
  Induct >> rpt gen_tac >>
  ONCE_REWRITE_TAC [CL_Expr_getAppArgsAccC_def, CL_Expr_getAppArgs_def] >>
  TRY (ONCE_REWRITE_TAC [GSYM APPEND_ASSOC]) >> simp []
QED

(* Lean: ConLeche.Expr.getAppArgsC_spec  Verify_Cached_OpsC.lean:91 *)
Theorem CL_Expr_getAppArgsC_spec:
  !(e:CL_Expr). CL_Expr_getAppArgsC e = CL_Expr_getAppArgs e
Proof
  simp [CL_Expr_getAppArgsC_def, CL_Expr_getAppArgsAccC_spec]
QED
