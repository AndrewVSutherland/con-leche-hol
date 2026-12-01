Theory CL3_Verify_Cached_GuardsC_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT3_Kernel_Expr CLT_Kernel_Level CLT3_Cached_ExprOpsC CLT_Kernel_ExprOps CLT_Verify_Shift
  CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.lpdP_cut_spec  Verify_Cached_GuardsC.lean:53 *)
Theorem CL_Expr_lpdP_cut_spec:
  !(ps:CL_Name list) (e:CL_Expr). ~CL_Expr_hasLP e ==> (T <=> CL_Expr_allLevelParamsDefined ps e)
Proof
  metis_tac [CL_Expr_Expr_hasLP_eq, CL_Expr_allLevelParamsDefined_of_not_hasLevelParam]
QED

(* Lean: ConLeche.Expr.allLevelParamsDefinedP_spec  Verify_Cached_GuardsC.lean:60 *)
Theorem CL_Expr_allLevelParamsDefinedP_spec:
  !(ps:CL_Name list) (e:CL_Expr). CL_Expr_allLevelParamsDefinedP ps e <=> CL_Expr_allLevelParamsDefined ps e
Proof
  gen_tac >> Induct_on `e` >>
  ONCE_REWRITE_TAC [CL_Expr_allLevelParamsDefinedP_def] >>
  TRY IF_CASES_TAC >> fs [CL_Expr_allLevelParamsDefined_def] >>
  metis_tac [CL_Expr_lpdP_cut_spec, CL_Expr_allLevelParamsDefined_def]
QED

(* Lean: ConLeche.Expr.allLevelParamsDefinedC_spec  Verify_Cached_GuardsC.lean:116 *)
Theorem CL_Expr_allLevelParamsDefinedC_spec:
  !(ps:CL_Name list) (e:CL_Expr). CL_Expr_allLevelParamsDefinedC ps e <=> CL_Expr_allLevelParamsDefined ps e
Proof
  rpt gen_tac >> ONCE_REWRITE_TAC [CL_Expr_allLevelParamsDefinedC_def] >>
  IF_CASES_TAC >> simp [CL_Expr_allLevelParamsDefinedP_spec] >>
  metis_tac [CL_Expr_lpdP_cut_spec]
QED

(* Lean: ConLeche.Expr.fvarLeaves_bvar  Verify_Cached_GuardsC.lean:131 *)
Theorem CL_Expr_fvarLeaves_bvar:
  !(i:num). CL_Expr_fvarLeaves (CL_Expr_bvar i) = []
Proof
  simp [CL_Expr_fvarLeaves_def]
QED

(* Lean: ConLeche.Expr.fvarLeaves_sort  Verify_Cached_GuardsC.lean:134 *)
Theorem CL_Expr_fvarLeaves_sort:
  !(u:CL_Level). CL_Expr_fvarLeaves (CL_Expr_sort u) = []
Proof
  simp [CL_Expr_fvarLeaves_def]
QED

(* Lean: ConLeche.Expr.fvarLeaves_const  Verify_Cached_GuardsC.lean:137 *)
Theorem CL_Expr_fvarLeaves_const:
  !(n:CL_Name) (us:CL_Level list). CL_Expr_fvarLeaves (CL_Expr_const n us) = []
Proof
  simp [CL_Expr_fvarLeaves_def]
QED

(* Lean: ConLeche.Expr.fvarLeaves_lit  Verify_Cached_GuardsC.lean:140 *)
Theorem CL_Expr_fvarLeaves_lit:
  !(l:CL_Literal). CL_Expr_fvarLeaves (CL_Expr_lit l) = []
Proof
  simp [CL_Expr_fvarLeaves_def]
QED

(* Lean: ConLeche.Expr.fvarLeaves_fvar  Verify_Cached_GuardsC.lean:143 *)
Theorem CL_Expr_fvarLeaves_fvar:
  !(idx:num) (ty:CL_Expr). CL_Expr_fvarLeaves (CL_Expr_fvar idx ty) = (idx, ty) :: CL_Expr_fvarLeaves ty
Proof
  simp [CL_Expr_fvarLeaves_def]
QED

(* Lean: ConLeche.Expr.fvarLeaves_app  Verify_Cached_GuardsC.lean:147 *)
Theorem CL_Expr_fvarLeaves_app:
  !(f:CL_Expr) (a:CL_Expr).
    CL_Expr_fvarLeaves (CL_Expr_app f a) = CL_Expr_fvarLeaves f ++ CL_Expr_fvarLeaves a
Proof
  simp [CL_Expr_fvarLeaves_def]
QED

(* Lean: ConLeche.Expr.fvarLeaves_lam  Verify_Cached_GuardsC.lean:151 *)
Theorem CL_Expr_fvarLeaves_lam:
  !(ty:CL_Expr) (b:CL_Expr).
    CL_Expr_fvarLeaves (CL_Expr_lam ty b) = CL_Expr_fvarLeaves ty ++ CL_Expr_fvarLeaves b
Proof
  simp [CL_Expr_fvarLeaves_def]
QED

(* Lean: ConLeche.Expr.fvarLeaves_forallE  Verify_Cached_GuardsC.lean:155 *)
Theorem CL_Expr_fvarLeaves_forallE:
  !(ty:CL_Expr) (b:CL_Expr).
    CL_Expr_fvarLeaves (CL_Expr_forallE ty b) = CL_Expr_fvarLeaves ty ++ CL_Expr_fvarLeaves b
Proof
  simp [CL_Expr_fvarLeaves_def]
QED

(* Lean: ConLeche.Expr.fvarLeaves_letE  Verify_Cached_GuardsC.lean:159 *)
Theorem CL_Expr_fvarLeaves_letE:
  !(ty:CL_Expr) (v:CL_Expr) (b:CL_Expr).
    CL_Expr_fvarLeaves (CL_Expr_letE ty v b) =
      CL_Expr_fvarLeaves ty ++ CL_Expr_fvarLeaves v ++ CL_Expr_fvarLeaves b
Proof
  simp [CL_Expr_fvarLeaves_def]
QED

(* Lean: ConLeche.Expr.fvarLeaves_proj  Verify_Cached_GuardsC.lean:164 *)
Theorem CL_Expr_fvarLeaves_proj:
  !(s:CL_Name) (i:num) (e:CL_Expr). CL_Expr_fvarLeaves (CL_Expr_proj s i e) = CL_Expr_fvarLeaves e
Proof
  simp [CL_Expr_fvarLeaves_def]
QED

(* Lean: ConLeche.Expr.fvarLeaves_nil_of_fvarsBelow_zero  Verify_Cached_GuardsC.lean:167 *)
Theorem CL_Expr_fvarLeaves_nil_of_fvarsBelow_zero:
  !(e:CL_Expr). CL_Expr_fvarsBelow 0 e ==> CL_Expr_fvarLeaves e = []
Proof
  Induct_on `e` >> simp [CL_Expr_fvarsBelow_def, CL_Expr_fvarLeaves_def] >>
  metis_tac []
QED
