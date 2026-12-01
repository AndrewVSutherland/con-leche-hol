Theory CL3_Verify_Cached_OpsC_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_ExprOpsC CLT3_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Cached_ExprNodes
  CLT3_Kernel_Expr CL3_Verify_AbstractRange_1 CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2
  CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2 CL3_Verify_Cached_Erase_3 CL3_Cached_ExprNodes_1
  CL3_Kernel_Expr_1 CL3_Kernel_Expr_2 CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2
  CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6
  CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10
  CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.abstractRangeC_spec  Verify_Cached_OpsC.lean:819 *)
Theorem CL_Expr_abstractRangeC_spec:
  !(e:CL_Expr) (d:num) (k:num) (c:num). CL_Expr_abstractRangeC e d k c = CL_Expr_abstractRange e d k c
Proof
  rpt gen_tac >> Cases_on `k` >>
  simp [CL_Expr_abstractRangeC_def, CL_abstractRange_zero,
        CL_Expr_abstractRangeP_spec] >>
  IF_CASES_TAC >> simp [] >>
  CONV_TAC SYM_CONV >> irule CL_abstractRange_eq_self >>
  irule CL_Expr_fvarB_le >> simp []
QED

(* Lean: ConLeche.Expr.instLevelParamsP_spec  Verify_Cached_OpsC.lean:833 *)
Theorem CL_Expr_instLevelParamsP_spec:
  !(ks:CL_Name list) (us:CL_Level list) (e:CL_Expr).
    CL_Expr_instLevelParamsP ks us e = CL_Expr_instantiateLevelParams ks us e
Proof
  ntac 2 gen_tac >> Induct_on `e` >> rpt gen_tac >>
  simp [Once CL_Expr_instLevelParamsP_def] >>
  TRY IF_CASES_TAC >> simp [CL_Expr_hasLP_false] >>
  simp [CL_Expr_instantiateLevelParams_def,
        CL_Expr_mkSort_def, CL_Expr_mkConst_def, CL_Expr_mkFVar_eq,
        CL_Expr_mkApp_eq, CL_Expr_mkLam_eq, CL_Expr_mkForallE_eq,
        CL_Expr_mkLetE_eq, CL_Expr_mkProj_eq]
QED

(* Lean: ConLeche.Expr.instLevelParams_spec  Verify_Cached_OpsC.lean:910 *)
Theorem CL_Expr_instLevelParams_spec:
  !(ks:CL_Name list) (us:CL_Level list) (e:CL_Expr).
    CL_Expr_instLevelParams ks us e = CL_Expr_instantiateLevelParams ks us e
Proof
  rpt gen_tac >> simp [CL_Expr_instLevelParams_def] >>
  IF_CASES_TAC >> simp [CL_Expr_instLevelParamsP_spec] >>
  CONV_TAC SYM_CONV >> irule CL_Expr_hasLP_false >> simp []
QED

(* Lean: ConLeche.ProjEntry.typeAtI_eq  Verify_Cached_OpsC.lean:919 *)
Theorem CL_ProjEntry_typeAtI_eq:
  !(entry:CL_ProjEntry) (us:CL_Level list) (targs:CL_Expr list) (pe:CL_Expr).
    CL_ProjEntry_typeAtI entry us targs pe = CL_ProjEntry_typeAt entry us targs pe
Proof
  simp [CL_ProjEntry_typeAtI_def, CL_ProjEntry_typeAt_def,
        CL_Expr_instantiateRev_spec, CL_Expr_instLevelParams_spec, REVERSE_SNOC]
QED

(* Lean: ConLeche.Expr.wscopedB_bvar  Verify_Cached_OpsC.lean:935 *)
Theorem CL_Expr_wscopedB_bvar:
  !(i:num) (d:num). CL_Expr_wscopedB d (CL_Expr_bvar i)
Proof
  simp [CL_Expr_wscopedB_def]
QED

(* Lean: ConLeche.Expr.wscopedB_sort  Verify_Cached_OpsC.lean:938 *)
Theorem CL_Expr_wscopedB_sort:
  !(u:CL_Level) (d:num). CL_Expr_wscopedB d (CL_Expr_sort u)
Proof
  simp [CL_Expr_wscopedB_def]
QED

(* Lean: ConLeche.Expr.wscopedB_const  Verify_Cached_OpsC.lean:941 *)
Theorem CL_Expr_wscopedB_const:
  !(n:CL_Name) (us:CL_Level list) (d:num). CL_Expr_wscopedB d (CL_Expr_const n us)
Proof
  simp [CL_Expr_wscopedB_def]
QED

(* Lean: ConLeche.Expr.wscopedB_lit  Verify_Cached_OpsC.lean:944 *)
Theorem CL_Expr_wscopedB_lit:
  !(l:CL_Literal) (d:num). CL_Expr_wscopedB d (CL_Expr_lit l)
Proof
  simp [CL_Expr_wscopedB_def]
QED

(* Lean: ConLeche.Expr.wscopedB_fvar  Verify_Cached_OpsC.lean:947 *)
Theorem CL_Expr_wscopedB_fvar:
  !(idx:num) (ty:CL_Expr) (d:num).
    CL_Expr_wscopedB d (CL_Expr_fvar idx ty) <=> idx < d /\ CL_Expr_wscopedB idx ty
Proof
  simp [CL_Expr_wscopedB_def]
QED

(* Lean: ConLeche.Expr.wscopedB_app  Verify_Cached_OpsC.lean:951 *)
Theorem CL_Expr_wscopedB_app:
  !(f:CL_Expr) (a:CL_Expr) (d:num).
    CL_Expr_wscopedB d (CL_Expr_app f a) <=> CL_Expr_wscopedB d f /\ CL_Expr_wscopedB d a
Proof
  simp [CL_Expr_wscopedB_def]
QED

(* Lean: ConLeche.Expr.wscopedB_lam  Verify_Cached_OpsC.lean:955 *)
Theorem CL_Expr_wscopedB_lam:
  !(ty:CL_Expr) (b:CL_Expr) (d:num).
    CL_Expr_wscopedB d (CL_Expr_lam ty b) <=> CL_Expr_wscopedB d ty /\ CL_Expr_wscopedB d b
Proof
  simp [CL_Expr_wscopedB_def]
QED

(* Lean: ConLeche.Expr.wscopedB_forallE  Verify_Cached_OpsC.lean:960 *)
Theorem CL_Expr_wscopedB_forallE:
  !(ty:CL_Expr) (b:CL_Expr) (d:num).
    CL_Expr_wscopedB d (CL_Expr_forallE ty b) <=> CL_Expr_wscopedB d ty /\ CL_Expr_wscopedB d b
Proof
  simp [CL_Expr_wscopedB_def]
QED

(* Lean: ConLeche.Expr.wscopedB_letE  Verify_Cached_OpsC.lean:965 *)
Theorem CL_Expr_wscopedB_letE:
  !(ty:CL_Expr) (v:CL_Expr) (b:CL_Expr) (d:num).
    CL_Expr_wscopedB d (CL_Expr_letE ty v b) <=>
      (CL_Expr_wscopedB d ty /\ CL_Expr_wscopedB d v) /\ CL_Expr_wscopedB d b
Proof
  simp [CL_Expr_wscopedB_def]
QED

(* Lean: ConLeche.Expr.wscopedB_proj  Verify_Cached_OpsC.lean:970 *)
Theorem CL_Expr_wscopedB_proj:
  !(s:CL_Name) (i:num) (e:CL_Expr) (d:num). CL_Expr_wscopedB d (CL_Expr_proj s i e) <=> CL_Expr_wscopedB d e
Proof
  simp [CL_Expr_wscopedB_def]
QED
