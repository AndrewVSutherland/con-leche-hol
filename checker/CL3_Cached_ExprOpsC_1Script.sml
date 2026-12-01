Theory CL3_Cached_ExprOpsC_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Kernel_Expr CLT3_Kernel_ExprOps
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT3_Cached_ExprNodes CLT_Kernel_Level CLT_Kernel_CoreDefs
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.liftLooseBVarsP_cut  Cached_ExprOpsC.lean:278 *)
Theorem CL_Expr_liftLooseBVarsP_cut:
  !(amount:num) (e:CL_Expr) (c:num). CL_Expr_bvarB e <= c ==> CL_Expr_liftLooseBVarsP amount e c = e
Proof
  rw [Once CL_Expr_liftLooseBVarsP_def]
QED
(* Lean: ConLeche.Expr.liftLooseBVarsC_eqP  Cached_ExprOpsC.lean:331 *)
Theorem CL_Expr_liftLooseBVarsC_eqP:
  !(amount:num) (e:CL_Expr) (c:num). CL_Expr_liftLooseBVarsC amount e c = CL_Expr_liftLooseBVarsP amount e c
Proof
  rw [CL_Expr_liftLooseBVarsC_def] >> simp [CL_Expr_liftLooseBVarsP_cut]
QED
(* Lean: ConLeche.Expr.instantiateLiftP_cut  Cached_ExprOpsC.lean:368 *)
Theorem CL_Expr_instantiateLiftP_cut:
  !(vs:CL_Expr list) (e:CL_Expr) (d:num). CL_Expr_bvarB e <= d ==> CL_Expr_instantiateLiftP vs e d = e
Proof
  rw [Once CL_Expr_instantiateLiftP_def]
QED
(* Lean: ConLeche.Expr.instantiate1P_cut  Cached_ExprOpsC.lean:439 *)
Theorem CL_Expr_instantiate1P_cut:
  !(v:CL_Expr) (e:CL_Expr) (d:num). CL_Expr_bvarB e <= d ==> CL_Expr_instantiate1P v e d = e
Proof
  rw [Once CL_Expr_instantiate1P_def]
QED
(* Lean: ConLeche.Expr.instantiateListP_cut  Cached_ExprOpsC.lean:521 *)
Theorem CL_Expr_instantiateListP_cut:
  !(vs:CL_Expr list) (e:CL_Expr) (k:num) (d:num).
    CL_Expr_bvarB e <= d ==> CL_Expr_instantiateListP vs e k d = e
Proof
  rw [Once CL_Expr_instantiateListP_def]
QED
(* Lean: ConLeche.Expr.instantiateRevP_cut  Cached_ExprOpsC.lean:669 *)
Theorem CL_Expr_instantiateRevP_cut:
  !(vs:CL_Expr list) (n:num) (e:CL_Expr) (k:num) (d:num).
    CL_Expr_bvarB e <= d ==> CL_Expr_instantiateRevP vs n e k d = e
Proof
  rw [Once CL_Expr_instantiateRevP_def]
QED
(* Lean: ConLeche.Expr.abstract1P_cut  Cached_ExprOpsC.lean:813 *)
Theorem CL_Expr_abstract1P_cut:
  !(d:num) (e:CL_Expr) (k:num). CL_Expr_fvarB e <= d ==> CL_Expr_abstract1P d e k = e
Proof
  rw [Once CL_Expr_abstract1P_def]
QED
(* Lean: ConLeche.Expr.abstractRangeP_cut  Cached_ExprOpsC.lean:881 *)
Theorem CL_Expr_abstractRangeP_cut:
  !(d:num) (k:num) (e:CL_Expr) (c:num). CL_Expr_fvarB e <= d ==> CL_Expr_abstractRangeP d k e c = e
Proof
  rw [Once CL_Expr_abstractRangeP_def]
QED
(* Lean: ConLeche.Expr.replaceFVarsP_cut  Cached_ExprOpsC.lean:958 *)
Theorem CL_Expr_replaceFVarsP_cut:
  !(f:num -> CL_Expr option) (e:CL_Expr). CL_Expr_fvarB e = 0 ==> CL_Expr_replaceFVarsP f e = e
Proof
  rw [Once CL_Expr_replaceFVarsP_def]
QED
(* Lean: ConLeche.Expr.instLevelParamsP_cut  Cached_ExprOpsC.lean:1119 *)
Theorem CL_Expr_instLevelParamsP_cut:
  !(ks:CL_Name list) (us:CL_Level list) (e:CL_Expr).
    ~CL_Expr_hasLP e ==> CL_Expr_instLevelParamsP ks us e = e
Proof
  rw [Once CL_Expr_instLevelParamsP_def]
QED
(* Lean: ConLeche.Expr.wscopedBP_cut  Cached_ExprOpsC.lean:1415 *)
Theorem CL_Expr_wscopedBP_cut:
  !(e:CL_Expr) (d:num). CL_Expr_fvarB e = 0 ==> CL_Expr_wscopedBP e d
Proof
  rw [Once CL_Expr_wscopedBP_def]
QED
(* Lean: ConLeche.Expr.hasLooseBVarBP_cut  Cached_ExprOpsC.lean:1504 *)
Theorem CL_Expr_hasLooseBVarBP_cut:
  !(e:CL_Expr) (i:num). CL_Expr_bvarB e <= i ==> ~CL_Expr_hasLooseBVarBP e i
Proof
  rw [CL_Expr_hasLooseBVarBP_def, Once CL_Expr_hasLooseBVarB_def]
QED
(* Lean: ConLeche.Expr.hasLooseBVarInP_cut  Cached_ExprOpsC.lean:1617 *)
Theorem CL_Expr_hasLooseBVarInP_cut:
  !(w:num) (e:CL_Expr) (d:num). CL_Expr_bvarB e <= d ==> ~CL_Expr_hasLooseBVarInP w e d
Proof
  rw [Once CL_Expr_hasLooseBVarInP_def]
QED
(* Lean: ConLeche.Expr.leavesSubP_cut  Cached_ExprOpsC.lean:2038 *)
Theorem CL_Expr_leavesSubP_cut:
  !(bl:(num # CL_Expr) list) (e:CL_Expr). CL_Expr_fvarB e = 0 ==> CL_Expr_leavesSubP bl e
Proof
  rw [Once CL_Expr_leavesSubP_def]
QED
