Theory CL3_Verify_Inductives_NfMemberFree_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CL_Kernel_Name_1 CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Env CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CL_Verify_StrLitExpr_1 CL3_Kernel_Inductives_Positivity_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.occDeep  Verify_Inductives_NfMemberFree.lean:36 *)
Definition CL_Expr_occDeep_def:
  ((CL_Expr_occDeep : CL_Name list -> CL_Expr -> bool) (names:CL_Name list) (CL_Expr_bvar _) <=> F) /\
  ((CL_Expr_occDeep : CL_Name list -> CL_Expr -> bool) (names:CL_Name list) (CL_Expr_sort _) <=> F) /\
  ((CL_Expr_occDeep : CL_Name list -> CL_Expr -> bool) (names:CL_Name list) (CL_Expr_lit _) <=> F) /\
  ((CL_Expr_occDeep : CL_Name list -> CL_Expr -> bool) (names:CL_Name list) (CL_Expr_fvar _ ty) <=>
     CL_Expr_occDeep names ty) /\
  ((CL_Expr_occDeep : CL_Name list -> CL_Expr -> bool) (names:CL_Name list) (CL_Expr_const n _) <=>
     MEM n names) /\
  ((CL_Expr_occDeep : CL_Name list -> CL_Expr -> bool) (names:CL_Name list) (CL_Expr_app f a) <=>
     CL_Expr_occDeep names f \/ CL_Expr_occDeep names a) /\
  ((CL_Expr_occDeep : CL_Name list -> CL_Expr -> bool) (names:CL_Name list) (CL_Expr_lam ty body) <=>
     CL_Expr_occDeep names ty \/ CL_Expr_occDeep names body) /\
  ((CL_Expr_occDeep : CL_Name list -> CL_Expr -> bool) (names:CL_Name list) (CL_Expr_forallE ty body) <=>
     CL_Expr_occDeep names ty \/ CL_Expr_occDeep names body) /\
  ((CL_Expr_occDeep : CL_Name list -> CL_Expr -> bool) (names:CL_Name list) (CL_Expr_letE ty vall body) <=>
     (CL_Expr_occDeep names ty \/ CL_Expr_occDeep names vall) \/ CL_Expr_occDeep names body) /\
  ((CL_Expr_occDeep : CL_Name list -> CL_Expr -> bool) (names:CL_Name list) (CL_Expr_proj _ _ sub) <=>
     CL_Expr_occDeep names sub)
End

(* Lean: ConLeche.Expr.nestOcc_zero_of_occDeep  Verify_Inductives_NfMemberFree.lean:53 *)
Theorem CL_Expr_nestOcc_zero_of_occDeep:
  !(names:CL_Name list) (e:CL_Expr). ~CL_Expr_occDeep names e ==> ~CL_Expr_nestOcc names 0 0 e
Proof
  gen_tac >> Induct_on `e` >>
  simp [CL_Expr_occDeep_def, CL_Expr_nestOcc_def] >> metis_tac []
QED

(* Lean: ConLeche.Expr.occDeep_instantiate1  Verify_Inductives_NfMemberFree.lean:74 *)
Theorem CL_Expr_occDeep_instantiate1:
  !(names:CL_Name list) (v:CL_Expr).
    ~CL_Expr_occDeep names v ==>
    (!(e:CL_Expr) (k:num). ~CL_Expr_occDeep names e ==> ~CL_Expr_occDeep names (CL_Expr_instantiate1 e v k))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `e` >>
  simp [CL_Expr_instantiate1_def, CL_Expr_occDeep_def] >>
  TRY (rpt gen_tac >> rpt COND_CASES_TAC >> fs [CL_Expr_occDeep_def]) >> metis_tac []
QED

(* Lean: ConLeche.Expr.occDeep_abstract1  Verify_Inductives_NfMemberFree.lean:101 *)
Theorem CL_Expr_occDeep_abstract1:
  !(names:CL_Name list) (d:num) (e:CL_Expr) (k:num).
    ~CL_Expr_occDeep names e ==> ~CL_Expr_occDeep names (CL_Expr_abstract1 e d k)
Proof
  ntac 2 gen_tac >> Induct_on `e` >>
  simp [CL_Expr_abstract1_def, CL_Expr_occDeep_def] >>
  TRY (rpt gen_tac >> COND_CASES_TAC >> fs [CL_Expr_occDeep_def]) >> metis_tac []
QED

(* Lean: ConLeche.Expr.occDeep_instantiateLevelParams  Verify_Inductives_NfMemberFree.lean:127 *)
Theorem CL_Expr_occDeep_instantiateLevelParams:
  !(names:CL_Name list) (ks:CL_Name list) (us:CL_Level list) (e:CL_Expr).
    CL_Expr_occDeep names (CL_Expr_instantiateLevelParams ks us e) <=> CL_Expr_occDeep names e
Proof
  ntac 3 gen_tac >> Induct_on `e` >>
  simp [CL_Expr_instantiateLevelParams_def, CL_Expr_occDeep_def]
QED

(* Lean: ConLeche.Expr.occDeep_lamBody  Verify_Inductives_NfMemberFree.lean:141 *)
Theorem CL_Expr_occDeep_lamBody:
  !(names:CL_Name list) (k:num) (e:CL_Expr).
    ~CL_Expr_occDeep names e ==> ~CL_Expr_occDeep names (CL_Expr_lamBody k e)
Proof
  gen_tac >> Induct_on `k` >> Cases_on `e` >>
  fs [CL_Expr_lamBody_def, CL_Expr_occDeep_def] >> metis_tac []
QED

(* Lean: ConLeche.Expr.occDeep_mkAppN  Verify_Inductives_NfMemberFree.lean:152 *)
Theorem CL_Expr_occDeep_mkAppN:
  !(names:CL_Name list) (xs:CL_Expr list) (f:CL_Expr).
    ~CL_Expr_occDeep names f ==>
    (!(x:CL_Expr). MEM x xs ==> ~CL_Expr_occDeep names x) ==>
    ~CL_Expr_occDeep names (CL_Expr_mkAppN f xs)
Proof
  gen_tac >> Induct_on `xs` >>
  simp [CL_Expr_mkAppN_def, CL_Expr_occDeep_def] >> metis_tac []
QED

(* Lean: ConLeche.Expr.occDeep_getAppArgs  Verify_Inductives_NfMemberFree.lean:161 *)
Theorem CL_Expr_occDeep_getAppArgs:
  !(names:CL_Name list) (e:CL_Expr).
    ~CL_Expr_occDeep names e ==> (!(x:CL_Expr). MEM x (CL_Expr_getAppArgs e) ==> ~CL_Expr_occDeep names x)
Proof
  gen_tac >> Induct_on `e` >>
  simp [CL_Expr_getAppArgs_def, CL_Expr_occDeep_def, MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Expr.occDeep_getAppFn  Verify_Inductives_NfMemberFree.lean:174 *)
Theorem CL_Expr_occDeep_getAppFn:
  !(names:CL_Name list) (e:CL_Expr).
    ~CL_Expr_occDeep names e ==> ~CL_Expr_occDeep names (CL_Expr_getAppFn e)
Proof
  gen_tac >> Induct_on `e` >>
  simp [CL_Expr_getAppFn_def, CL_Expr_occDeep_def] >> metis_tac []
QED

(* Lean: ConLeche.Expr.not_mem_of_getAppFn  Verify_Inductives_NfMemberFree.lean:184 *)
Theorem CL_Expr_not_mem_of_getAppFn:
  !(names:CL_Name list) (e:CL_Expr) (c:CL_Name) (us:CL_Level list).
    ~CL_Expr_occDeep names e ==> CL_Expr_getAppFn e = CL_Expr_const c us ==> ~MEM c names
Proof
  metis_tac [CL_Expr_occDeep_getAppFn, CL_Expr_occDeep_def]
QED

(* Lean: ConLeche.Expr.occDeep_instSpine  Verify_Inductives_NfMemberFree.lean:191 *)
Theorem CL_Expr_occDeep_instSpine:
  !(names:CL_Name list) (args:CL_Expr list) (t:num) (e:CL_Expr).
    ~CL_Expr_occDeep names e ==>
    (!(a:CL_Expr). MEM a args ==> ~CL_Expr_occDeep names a) ==>
    ~CL_Expr_occDeep names (CL_Expr_instSpine args t e)
Proof
  gen_tac >> Induct_on `args` >>
  simp [CL_Expr_instSpine_def] >> metis_tac [CL_Expr_occDeep_instantiate1]
QED

(* Lean: ConLeche.Expr.occDeep_const  Verify_Inductives_NfMemberFree.lean:201 *)
Theorem CL_Expr_occDeep_const:
  !(names:CL_Name list) (n:CL_Name) (us:CL_Level list).
    ~MEM n names ==> ~CL_Expr_occDeep names (CL_Expr_const n us)
Proof
  simp [CL_Expr_occDeep_def]
QED

(* Lean: ConLeche.WhnfNamesFree  Verify_Inductives_NfMemberFree.lean:207 *)
Definition CL_WhnfNamesFree_def:
  (CL_WhnfNamesFree : CL_Env -> CL_Name list -> bool) (env:CL_Env) (names:CL_Name list) <=>
    (!(n:CL_Name) (ci:CL_ConstantInfo).
       CL_Env_findQ env n = SOME ci ==>
       ~MEM n names ==>
       ~CL_Expr_occDeep names (CL_ConstantInfo_toConstantVal ci).type) /\
    (!(n:CL_Name) (cv:CL_ConstantVal) (v:CL_Expr) (hint:CL_ReducibilityHint).
       CL_Env_findQ env n = SOME (CL_ConstantInfo_defnInfo cv v hint) ==>
       ~MEM n names ==>
       ~CL_Expr_occDeep names v) /\
    (!(n:CL_Name) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
       CL_Env_findQ env n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
       ~MEM n names ==>
       (!(r:CL_RecRule). MEM r rules ==> ~CL_Expr_occDeep names r.rhs)) /\
    (!(TT:CL_Name) (i:num) (entry:CL_ProjEntry).
       CL_Env_findProjQ env TT i = SOME entry ==> ~CL_Expr_occDeep names entry.body) /\
    (!(c:CL_Name) (cv:CL_ConstantVal) (nP:num) (nF:num) (iT:CL_Name).
       CL_Env_findQ env c = SOME (CL_ConstantInfo_ctorInfo cv nP nF iT) ==> ~MEM c names) /\
    (CL_natLitStored env ==>
     ~MEM CL_natName names /\ ~MEM CL_natZeroName names /\ ~MEM CL_natSuccName names) /\
    (CL_strLitStored env ==>
     ~MEM CL_stringName names /\
     ~MEM CL_stringOfListName names /\
     ~MEM CL_listNilName names /\
     ~MEM CL_listConsName names /\
     ~MEM CL_charName names /\
     ~MEM CL_charOfNatName names) /\
    ~MEM CL_boolTrueName names /\
    ~MEM CL_boolFalseName names
End

(* Lean: ConLeche.strLitList_occDeep  Verify_Inductives_NfMemberFree.lean:239 *)
Theorem CL_strLitList_occDeep:
  !(names:CL_Name list).
    ~MEM CL_charName names ==>
    ~MEM CL_listNilName names ==>
    ~MEM CL_listConsName names ==>
    ~MEM CL_charOfNatName names ==>
    (!(cs:CL_Char list). ~CL_Expr_occDeep names (CL_strLitList cs))
Proof
  gen_tac >> rpt disch_tac >> Induct_on `cs` >>
  fs [CL_strLitList_def, CL_Expr_occDeep_def]
QED

(* Lean: ConLeche.strLitToConstructor_occDeep  Verify_Inductives_NfMemberFree.lean:246 *)
Theorem CL_strLitToConstructor_occDeep:
  !(env:CL_Env) (names:CL_Name list).
    CL_WhnfNamesFree env names ==>
    CL_strLitStored env ==>
    (!(s:CL_String). ~CL_Expr_occDeep names (CL_strLitToConstructor s))
Proof
  simp [CL_WhnfNamesFree_def, CL_strLitToConstructor_eq, CL_Expr_occDeep_def] >>
  metis_tac [CL_strLitList_occDeep]
QED

(* Lean: ConLeche.litToCtorIfNat_occDeep  Verify_Inductives_NfMemberFree.lean:254 *)
Theorem CL_litToCtorIfNat_occDeep:
  !(env:CL_Env) (names:CL_Name list).
    CL_WhnfNamesFree env names ==>
    (!(e:CL_Expr). ~CL_Expr_occDeep names e ==> ~CL_Expr_occDeep names (CL_litToCtorIfNat env e))
Proof
  rpt gen_tac >> strip_tac >> Cases_on `e` >>
  simp [CL_litToCtorIfNat_def] >>
  rename1 `CL_litToCtorIfNat env (CL_Expr_lit l)` >> Cases_on `l` >>
  simp [CL_litToCtorIfNat_def, CL_Expr_occDeep_def] >>
  rename1 `CL_natLitToConstructor n` >> Cases_on `n` >>
  Cases_on `CL_natLitStored env` >>
  fs [CL_WhnfNamesFree_def, CL_natLitToConstructor_def, CL_Expr_occDeep_def]
QED
