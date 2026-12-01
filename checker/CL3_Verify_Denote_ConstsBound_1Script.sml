Theory CL3_Verify_Denote_ConstsBound_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Verify_Denote CLT_Verify_EnvWF CL_T3TeleS CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3Triple
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.ConstsBound  Verify_Denote_ConstsBound.lean:29 *)
Definition CL_Verify_ConstsBound_def:
  ((CL_Verify_ConstsBound : CL_Env -> CL_Expr -> bool) (env0:CL_Env) (CL_Expr_const n _) <=>
     IS_SOME (CL_Env_findQ env0 n)) /\
  ((CL_Verify_ConstsBound : CL_Env -> CL_Expr -> bool) (env0:CL_Env) (CL_Expr_app f a) <=>
     CL_Verify_ConstsBound env0 f /\ CL_Verify_ConstsBound env0 a) /\
  ((CL_Verify_ConstsBound : CL_Env -> CL_Expr -> bool) (env0:CL_Env) (CL_Expr_lam ty b) <=>
     CL_Verify_ConstsBound env0 ty /\ CL_Verify_ConstsBound env0 b) /\
  ((CL_Verify_ConstsBound : CL_Env -> CL_Expr -> bool) (env0:CL_Env) (CL_Expr_forallE ty b) <=>
     CL_Verify_ConstsBound env0 ty /\ CL_Verify_ConstsBound env0 b) /\
  ((CL_Verify_ConstsBound : CL_Env -> CL_Expr -> bool) (env0:CL_Env) (CL_Expr_letE t v b) <=>
     CL_Verify_ConstsBound env0 t /\ CL_Verify_ConstsBound env0 v /\ CL_Verify_ConstsBound env0 b) /\
  ((CL_Verify_ConstsBound : CL_Env -> CL_Expr -> bool) (env0:CL_Env) (CL_Expr_proj _ _ e) <=>
     CL_Verify_ConstsBound env0 e) /\
  ((CL_Verify_ConstsBound : CL_Env -> CL_Expr -> bool) (env0:CL_Env) (CL_Expr_fvar _ ty) <=>
     CL_Verify_ConstsBound env0 ty) /\
  ((CL_Verify_ConstsBound : CL_Env -> CL_Expr -> bool) (env0:CL_Env) _ <=> T)
End
(* Lean: ConLeche.Verify.constsBound_const  Verify_Denote_ConstsBound.lean:50 *)
Theorem CL_Verify_constsBound_const:
  !(env0:CL_Env) (n:CL_Name) (us:CL_Level list).
    CL_Verify_ConstsBound env0 (CL_Expr_const n us) <=> IS_SOME (CL_Env_findQ env0 n)
Proof
  simp [CL_Verify_ConstsBound_def]
QED
(* Lean: ConLeche.Verify.constsBound_app  Verify_Denote_ConstsBound.lean:55 *)
Theorem CL_Verify_constsBound_app:
  !(env0:CL_Env) (f:CL_Expr) (a:CL_Expr).
    CL_Verify_ConstsBound env0 (CL_Expr_app f a) <=>
      CL_Verify_ConstsBound env0 f /\ CL_Verify_ConstsBound env0 a
Proof
  simp [CL_Verify_ConstsBound_def]
QED
(* Lean: ConLeche.Verify.constsBound_lam  Verify_Denote_ConstsBound.lean:60 *)
Theorem CL_Verify_constsBound_lam:
  !(env0:CL_Env) (ty:CL_Expr) (b:CL_Expr).
    CL_Verify_ConstsBound env0 (CL_Expr_lam ty b) <=>
      CL_Verify_ConstsBound env0 ty /\ CL_Verify_ConstsBound env0 b
Proof
  simp [CL_Verify_ConstsBound_def]
QED
(* Lean: ConLeche.Verify.constsBound_forallE  Verify_Denote_ConstsBound.lean:66 *)
Theorem CL_Verify_constsBound_forallE:
  !(env0:CL_Env) (ty:CL_Expr) (b:CL_Expr).
    CL_Verify_ConstsBound env0 (CL_Expr_forallE ty b) <=>
      CL_Verify_ConstsBound env0 ty /\ CL_Verify_ConstsBound env0 b
Proof
  simp [CL_Verify_ConstsBound_def]
QED
(* Lean: ConLeche.Verify.constsBound_letE  Verify_Denote_ConstsBound.lean:72 *)
Theorem CL_Verify_constsBound_letE:
  !(env0:CL_Env) (t:CL_Expr) (v:CL_Expr) (b:CL_Expr).
    CL_Verify_ConstsBound env0 (CL_Expr_letE t v b) <=>
      CL_Verify_ConstsBound env0 t /\ CL_Verify_ConstsBound env0 v /\ CL_Verify_ConstsBound env0 b
Proof
  simp [CL_Verify_ConstsBound_def]
QED
(* Lean: ConLeche.Verify.constsBound_proj  Verify_Denote_ConstsBound.lean:78 *)
Theorem CL_Verify_constsBound_proj:
  !(env0:CL_Env) (s:CL_Name) (i:num) (e:CL_Expr).
    CL_Verify_ConstsBound env0 (CL_Expr_proj s i e) <=> CL_Verify_ConstsBound env0 e
Proof
  simp [CL_Verify_ConstsBound_def]
QED
(* Lean: ConLeche.Verify.constsBound_fvar  Verify_Denote_ConstsBound.lean:83 *)
Theorem CL_Verify_constsBound_fvar:
  !(env0:CL_Env) (idx:num) (ty:CL_Expr).
    CL_Verify_ConstsBound env0 (CL_Expr_fvar idx ty) <=> CL_Verify_ConstsBound env0 ty
Proof
  simp [CL_Verify_ConstsBound_def]
QED
(* Lean: ConLeche.Verify.constsBound_sort  Verify_Denote_ConstsBound.lean:88 *)
Theorem CL_Verify_constsBound_sort:
  !(env0:CL_Env) (u:CL_Level). CL_Verify_ConstsBound env0 (CL_Expr_sort u)
Proof
  simp [CL_Verify_ConstsBound_def]
QED
(* Lean: ConLeche.Verify.constsBound_bvar  Verify_Denote_ConstsBound.lean:91 *)
Theorem CL_Verify_constsBound_bvar:
  !(env0:CL_Env) (i:num). CL_Verify_ConstsBound env0 (CL_Expr_bvar i)
Proof
  simp [CL_Verify_ConstsBound_def]
QED
(* Lean: ConLeche.Verify.constsBound_lit  Verify_Denote_ConstsBound.lean:94 *)
Theorem CL_Verify_constsBound_lit:
  !(env0:CL_Env) (l:CL_Literal). CL_Verify_ConstsBound env0 (CL_Expr_lit l)
Proof
  simp [CL_Verify_ConstsBound_def]
QED
(* Lean: ConLeche.Verify.ConstsBound.of_isSome  Verify_Denote_ConstsBound.lean:99 *)
Theorem CL_Verify_ConstsBound_of_isSome:
  !(env0:CL_Env) (env1:CL_Env).
    (!(n:CL_Name). IS_SOME (CL_Env_findQ env0 n) ==> IS_SOME (CL_Env_findQ env1 n)) ==>
    (!(e:CL_Expr). CL_Verify_ConstsBound env0 e ==> CL_Verify_ConstsBound env1 e)
Proof
  rpt gen_tac >> strip_tac >> Induct_on `e` >>
  simp [CL_Verify_ConstsBound_def] >> metis_tac []
QED
(* Lean: ConLeche.Verify.ConstsBound.instantiate1  Verify_Denote_ConstsBound.lean:115 *)
Theorem CL_Verify_ConstsBound_instantiate1:
  !(env0:CL_Env) (v:CL_Expr).
    CL_Verify_ConstsBound env0 v ==>
    (!(e:CL_Expr) (d:num).
       CL_Verify_ConstsBound env0 e ==> CL_Verify_ConstsBound env0 (CL_Expr_instantiate1 e v d))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `e` >>
  simp [CL_Expr_instantiate1_def, CL_Verify_ConstsBound_def] >>
  TRY (rw [] >> simp [CL_Verify_ConstsBound_def] >> NO_TAC) >>
  metis_tac []
QED
(* Lean: ConLeche.Verify.strLitSupported_listNames  Verify_Denote_ConstsBound.lean:157 *)
Theorem CL_Verify_strLitSupported_listNames:
  !(env0:CL_Env).
    CL_strLitSupported env0 ==>
    IS_SOME (CL_Env_findQ env0 CL_listNilName) /\ IS_SOME (CL_Env_findQ env0 CL_listConsName)
Proof
  gen_tac >> simp [CL_strLitSupported_def] >> strip_tac >> conj_tac
  >- (Cases_on `CL_Env_findQ env0 CL_listNilName` >> gvs [CL_listNilTyOk_def])
  >> Cases_on `CL_Env_findQ env0 CL_listConsName` >> gvs [CL_listConsTyOk_def]
QED
(* Lean: ConLeche.Verify.FindPreserved  Verify_Denote_ConstsBound.lean:175 *)
Definition CL_Verify_FindPreserved_def:
  (CL_Verify_FindPreserved : CL_Env -> CL_Env -> bool) (env0:CL_Env) (env:CL_Env) <=>
    !(n:CL_Name) (ci:CL_ConstantInfo). CL_Env_findQ env0 n = SOME ci ==> CL_Env_findQ env n = SOME ci
End
(* Lean: ConLeche.Verify.LitGuardsAgree  Verify_Denote_ConstsBound.lean:182 *)
Definition CL_Verify_LitGuardsAgree_def:
  (CL_Verify_LitGuardsAgree : CL_Env -> CL_Env -> bool) (env0:CL_Env) (env:CL_Env) <=>
    (CL_natLitSupported env0 <=> CL_natLitSupported env) /\
    (CL_strLitSupported env0 <=> CL_strLitSupported env)
End
(* Lean: ConLeche.Verify.levelParamsAt_congr  Verify_Denote_ConstsBound.lean:186 *)
Theorem CL_Verify_levelParamsAt_congr:
  !(env0:CL_Env) (env:CL_Env).
    CL_Verify_FindPreserved env0 env ==>
    (!(n:CL_Name).
       IS_SOME (CL_Env_findQ env0 n) ==> CL_Verify_levelParamsAt env0 n = CL_Verify_levelParamsAt env n)
Proof
  rw [CL_Verify_FindPreserved_def, CL_Verify_levelParamsAt_def] >>
  Cases_on `CL_Env_findQ env0 n` >> fs [] >>
  `CL_Env_findQ env n = SOME x` by metis_tac [] >> simp []
QED
