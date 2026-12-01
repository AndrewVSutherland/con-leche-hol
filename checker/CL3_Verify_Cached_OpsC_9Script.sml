Theory CL3_Verify_Cached_OpsC_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Verify_InstList_1
  CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4
  CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.instantiateRev_spec  Verify_Cached_OpsC.lean:601 *)
Theorem CL_Expr_instantiateRev_spec:
  !(e:CL_Expr) (vs:CL_Expr list) (d:num).
    CL_Expr_instantiateRev e vs d = CL_Expr_instantiateList e (REVERSE vs) d
Proof
  simp [CL_Expr_instantiateRev_def, CL_Expr_instantiateRevRange_spec]
QED

(* Lean: ConLeche.Expr.instSpineC_spec  Verify_Cached_OpsC.lean:606 *)
Theorem CL_Expr_instSpineC_spec:
  !(args:CL_Expr list) (t:num) (e:CL_Expr). CL_Expr_instSpineC args t e = CL_Expr_instSpine args t e
Proof
  rw [CL_Expr_instSpineC_def, CL_Expr_instantiateRev_spec,
      CL_Expr_instSpine_eq_instantiateList, CL_Expr_instSpineChainC_spec]
QED

(* Lean: ConLeche.Expr.abstract1_eq_self  Verify_Cached_OpsC.lean:622 *)
Theorem CL_Expr_abstract1_eq_self:
  !(e:CL_Expr) (d:num) (k:num). CL_Expr_fvarsBelow d e ==> CL_Expr_abstract1 e d k = e
Proof
  Induct_on `e` >> rw [CL_Expr_fvarsBelow_def, CL_Expr_abstract1_def] >>
  fs [] >> decide_tac
QED
