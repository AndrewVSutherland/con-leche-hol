Theory CL3_Cached_ExprNodes_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprNodes CLT_Kernel_Expr CLT_Kernel_Name
  CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.mkFVar_eq  Cached_ExprNodes.lean:126 *)
Theorem CL_Expr_mkFVar_eq:
  !(idx:num) (ty:CL_Expr). CL_Expr_mkFVar idx ty = CL_Expr_fvar idx ty
Proof
  simp [CL_Expr_mkFVar_def]
QED
(* Lean: ConLeche.Expr.mkApp_eq  Cached_ExprNodes.lean:129 *)
Theorem CL_Expr_mkApp_eq:
  !(f:CL_Expr) (a:CL_Expr). CL_Expr_mkApp f a = CL_Expr_app f a
Proof
  simp [CL_Expr_mkApp_def]
QED
(* Lean: ConLeche.Expr.mkLam_eq  Cached_ExprNodes.lean:131 *)
Theorem CL_Expr_mkLam_eq:
  !(ty:CL_Expr) (b:CL_Expr). CL_Expr_mkLam ty b = CL_Expr_lam ty b
Proof
  simp [CL_Expr_mkLam_def]
QED
(* Lean: ConLeche.Expr.mkForallE_eq  Cached_ExprNodes.lean:134 *)
Theorem CL_Expr_mkForallE_eq:
  !(ty:CL_Expr) (b:CL_Expr). CL_Expr_mkForallE ty b = CL_Expr_forallE ty b
Proof
  simp [CL_Expr_mkForallE_def]
QED
(* Lean: ConLeche.Expr.mkLetE_eq  Cached_ExprNodes.lean:137 *)
Theorem CL_Expr_mkLetE_eq:
  !(ty:CL_Expr) (v:CL_Expr) (b:CL_Expr). CL_Expr_mkLetE ty v b = CL_Expr_letE ty v b
Proof
  simp [CL_Expr_mkLetE_def]
QED
(* Lean: ConLeche.Expr.mkProj_eq  Cached_ExprNodes.lean:140 *)
Theorem CL_Expr_mkProj_eq:
  !(s:CL_Name) (i:num) (e:CL_Expr). CL_Expr_mkProj s i e = CL_Expr_proj s i e
Proof
  simp [CL_Expr_mkProj_def]
QED
