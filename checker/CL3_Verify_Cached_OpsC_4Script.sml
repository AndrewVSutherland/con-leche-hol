Theory CL3_Verify_Cached_OpsC_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Kernel_ExprOps_1
  CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2 CL3_Verify_Cached_Erase_3 CL3_Kernel_ExprOps_1
  CL3_Kernel_ExprOps_2 CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.instantiate1C_spec  Verify_Cached_OpsC.lean:195 *)
Theorem CL_Expr_instantiate1C_spec:
  !(e:CL_Expr) (v:CL_Expr) (d:num). CL_Expr_instantiate1C e v d = CL_Expr_instantiate1 e v d
Proof
  rw [CL_Expr_instantiate1C_def, CL_Expr_instantiate1P_spec] >>
  metis_tac [CL_Expr_bvarB_le, CL_Expr_instantiate1_eq_self]
QED

(* Lean: ConLeche.Expr.instList_app  Verify_Cached_OpsC.lean:209 *)
Theorem CL_Expr_instList_app:
  !(f:CL_Expr) (a:CL_Expr) (ws:CL_Expr list) (d:num).
    CL_Expr_instantiateList (CL_Expr_app f a) ws d =
      CL_Expr_app (CL_Expr_instantiateList f ws d) (CL_Expr_instantiateList a ws d)
Proof
  simp [Once CL_Expr_instantiateList_def]
QED

(* Lean: ConLeche.Expr.instList_lam  Verify_Cached_OpsC.lean:214 *)
Theorem CL_Expr_instList_lam:
  !(ty:CL_Expr) (b:CL_Expr) (ws:CL_Expr list) (d:num).
    CL_Expr_instantiateList (CL_Expr_lam ty b) ws d =
      CL_Expr_lam (CL_Expr_instantiateList ty ws d) (CL_Expr_instantiateList b ws (d + 1))
Proof
  simp [Once CL_Expr_instantiateList_def]
QED

(* Lean: ConLeche.Expr.instList_forallE  Verify_Cached_OpsC.lean:220 *)
Theorem CL_Expr_instList_forallE:
  !(ty:CL_Expr) (b:CL_Expr) (ws:CL_Expr list) (d:num).
    CL_Expr_instantiateList (CL_Expr_forallE ty b) ws d =
      CL_Expr_forallE (CL_Expr_instantiateList ty ws d) (CL_Expr_instantiateList b ws (d + 1))
Proof
  simp [Once CL_Expr_instantiateList_def]
QED

(* Lean: ConLeche.Expr.instList_letE  Verify_Cached_OpsC.lean:227 *)
Theorem CL_Expr_instList_letE:
  !(ty:CL_Expr) (v:CL_Expr) (b:CL_Expr) (ws:CL_Expr list) (d:num).
    CL_Expr_instantiateList (CL_Expr_letE ty v b) ws d =
      CL_Expr_letE (CL_Expr_instantiateList ty ws d) (CL_Expr_instantiateList v ws d)
        (CL_Expr_instantiateList b ws (d + 1))
Proof
  simp [Once CL_Expr_instantiateList_def]
QED

(* Lean: ConLeche.Expr.instList_proj  Verify_Cached_OpsC.lean:234 *)
Theorem CL_Expr_instList_proj:
  !(s:CL_Name) (i:num) (e:CL_Expr) (ws:CL_Expr list) (d:num).
    CL_Expr_instantiateList (CL_Expr_proj s i e) ws d = CL_Expr_proj s i (CL_Expr_instantiateList e ws d)
Proof
  simp [Once CL_Expr_instantiateList_def]
QED

(* Lean: ConLeche.Expr.instList_leaf  Verify_Cached_OpsC.lean:240 *)
Theorem CL_Expr_instList_leaf:
  !(e:CL_Expr) (ws:CL_Expr list) (d:num).
    CL_Expr_looseBVarsBounded d e ==> e = CL_Expr_instantiateList e ws d
Proof
  metis_tac [CL_Expr_instantiateList_eq_self]
QED
