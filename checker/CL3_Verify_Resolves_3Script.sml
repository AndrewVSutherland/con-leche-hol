Theory CL3_Verify_Resolves_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Env CLT_Verify_Denote CLT_Verify_Shift
  CLT3_Kernel_Inductives_IotaRead CLT3_Kernel_Inductives_IotaEq CLT_Kernel_Level CLT3_Kernel_ExprOps
  CLT_Kernel_Basis_Names CLT_Kernel_Inductives_IotaEq CL_Kernel_Expr_2 CL_Kernel_Name_1 CL3_Verify_Close_1
  CL3_Verify_Inductives_IotaRead_1 CL3_Verify_Inductives_IotaRead_2 CL3_Verify_Inductives_IotaRead_3
  CL3_Kernel_Inductives_IotaRead_1 CL3_Verify_Resolves_1 CL3_Verify_Resolves_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.resolves_of_denote_closed.fvarsBelow_zero  Verify_Resolves.lean:252 *)
Theorem CL_resolves_of_denote_closed_fvarsBelow_zero:
  !(e:CL_Expr). ~CL_Expr_hasFvar e ==> CL_Expr_fvarsBelow 0 e
Proof
  Induct >> simp [CL_Expr_hasFvar_def, CL_Expr_fvarsBelow_def]
QED

(* Lean: ConLeche.resolves_of_denote_closed  Verify_Resolves.lean:245 *)
Theorem CL_resolves_of_denote_closed:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (e:CL_Expr) (ta:CL_Term_Term).
    CL_Verify_denote acval env phi 0 e = SOME ta ==>
    ~CL_Expr_hasFvar e ==>
    CL_Expr_looseBVarsBounded 0 e ==>
    CL_Expr_Resolves env e
Proof
  rpt strip_tac >>
  drule CL_resolves_of_denote >>
  simp [CL_resolves_of_denote_closed_fvarsBelow_zero, CL_Expr_closeN_of_hasFvar]
QED

(* Lean: ConLeche.foldr_forallE_app_inj  Verify_Resolves.lean:256 *)
Theorem CL_foldr_forallE_app_inj:
  !(ds:CL_Expr list) (ds':CL_Expr list) (f:CL_Expr) (a:CL_Expr) (f':CL_Expr) (a':CL_Expr).
    FOLDR CL_Expr_forallE (CL_Expr_app f a) ds = FOLDR CL_Expr_forallE (CL_Expr_app f' a') ds' ==>
    ds = ds' /\ f = f' /\ a = a'
Proof
  Induct >> Cases_on `ds'` >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.iotaEqAt_parts  Verify_Resolves.lean:271 *)
Theorem CL_iotaEqAt_parts:
  !(env:CL_Env) (cvj:CL_ConstantVal) (cnP:num) (cv:CL_ConstantVal) (mI:num) (rP:num) (rl:CL_RecRule) (e:CL_Expr).
    CL_Expr_Resolves env cv.type ==>
    CL_Expr_Resolves env cvj.type ==>
    CL_Expr_Resolves env rl.rhs ==>
    (!(lvls:CL_Level list) (pins:CL_Expr list).
       rl.fire = CL_RecRuleFire_nested lvls pins ==> (!(p:CL_Expr). MEM p pins ==> CL_Expr_Resolves env p)) ==>
    (?(ci:CL_ConstantInfo).
       CL_Env_findQ env cv.name = SOME ci /\
       LENGTH cv.levelParams = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams) ==>
    (?(ci:CL_ConstantInfo).
       CL_Env_findQ env rl.ctor = SOME ci /\
       LENGTH (CL_RecRule_ctorLevels rl cvj.levelParams) =
         LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams) ==>
    CL_iotaEqAt cvj cnP cv mI rP rl = SOME e ==>
    (?(ds:CL_Expr list) (u:CL_Level) (ty:CL_Expr) (lhs:CL_Expr) (rhs:CL_Expr).
       e =
         FOLDR CL_Expr_forallE
           (CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_eqName [u]) ty) lhs) rhs)
           ds /\
       (!(d:CL_Expr). MEM d ds ==> CL_Expr_Resolves env d) /\
       CL_Expr_Resolves env ty /\
       CL_Expr_Resolves env lhs /\
       CL_Expr_Resolves env rhs)
Proof
  rpt strip_tac >>
  drule CL_iotaEqAt_inv >> strip_tac >>
  `(!x. MEM x pre ==> CL_Expr_Resolves env x) /\ CL_Expr_Resolves env rest` by
    metis_tac [CL_Expr_resolves_stripPis] >>
  `CL_Expr_Resolves env body` by metis_tac [CL_Expr_resolves_stripPis] >>
  `CL_Expr_Resolves env
     (CL_Expr_instantiateLevelParams cvj.levelParams
       (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type)` by
    simp [CL_Expr_resolves_instantiateLevelParams] >>
  `CL_Expr_Resolves env ctorBody` by metis_tac [CL_Expr_resolves_stripPis] >>
  `!p. MEM p (CL_RecRule_iotaParams rl rP cnP) ==> CL_Expr_Resolves env p` by
    (Cases_on `rl.fire` >> gvs [CL_RecRule_iotaParams_def, MEM_MAP, PULL_EXISTS, CL_Expr_Resolves_def]) >>
  `CL_Expr_Resolves env
     (CL_Expr_instantiateLift ctorBody (REVERSE (CL_RecRule_iotaParams rl rP cnP)) 0)` by
    (irule CL_Expr_resolves_instantiateLift >> simp []) >>
  `(!x. MEM x fd ==> CL_Expr_Resolves env x) /\ CL_Expr_Resolves env concl` by
    metis_tac [CL_Expr_resolves_stripPis] >>
  `!x. MEM x (DROP cnP (CL_Expr_getAppArgs concl)) ==> CL_Expr_Resolves env x` by
    metis_tac [CL_Expr_resolves_getApp, MEM_DROP_IMP] >>
  qabbrev_tac `xs = MAP (\i. CL_Expr_bvar (rP + rl.nfields - 1 - i)) (COUNT_LIST rP)` >>
  qabbrev_tac `fields = MAP (\j. CL_Expr_bvar (rl.nfields - 1 - j)) (COUNT_LIST rl.nfields)` >>
  qabbrev_tac `indices = DROP cnP (CL_Expr_getAppArgs concl)` >>
  qabbrev_tac `major = CL_Expr_mkAppN (CL_Expr_const rl.ctor (CL_RecRule_ctorLevels rl cvj.levelParams))
     (MAP (\x. CL_Expr_liftLooseBVars rl.nfields 0 x) (CL_RecRule_iotaParams rl rP cnP) ++ fields)` >>
  `!x. MEM x xs ==> CL_Expr_Resolves env x` by
    simp [Abbr `xs`, MEM_MAP, PULL_EXISTS, CL_Expr_Resolves_def] >>
  `!x. MEM x fields ==> CL_Expr_Resolves env x` by
    simp [Abbr `fields`, MEM_MAP, PULL_EXISTS, CL_Expr_Resolves_def] >>
  `CL_Expr_Resolves env major` by
    (simp [Abbr `major`, CL_Expr_resolves_mkAppN, CL_Expr_Resolves_def,
           MEM_APPEND, MEM_MAP, PULL_EXISTS, DISJ_IMP_THM, CL_Expr_resolves_liftLooseBVars] >> metis_tac []) >>
  `CL_Expr_Resolves env
     (CL_Expr_instantiateLift (CL_Expr_liftLooseBVars rl.nfields (mI - rP + 1) body)
        (major :: REVERSE indices) 0)` by
    (irule CL_Expr_resolves_instantiateLift >>
     simp [CL_Expr_resolves_liftLooseBVars] >> metis_tac []) >>
  qexistsl_tac [`pre ++ fd`, `u`,
    `CL_Expr_instantiateLift (CL_Expr_liftLooseBVars rl.nfields (mI - rP + 1) body)
       (major :: REVERSE indices) 0`,
    `CL_Expr_mkAppN (CL_Expr_const cv.name (MAP CL_Level_param cv.levelParams))
       (xs ++ indices ++ [major])`,
    `CL_Expr_mkAppN rl.rhs (xs ++ fields)`] >>
  simp [CL_Expr_resolves_mkAppN, CL_Expr_Resolves_def, MEM_APPEND] >>
  rpt conj_tac >-
    simp [CL_iotaEqMk_def, Abbr `major`, Abbr `indices`, Abbr `xs`, Abbr `fields`] >>
  metis_tac []
QED

(* Lean: ConLeche.Expr.resolves_of_lvlEq  Verify_Resolves.lean:336 *)
Theorem CL_Expr_resolves_of_lvlEq:
  !(env:CL_Env) (s:CL_Expr) (c:CL_Expr).
    CL_Expr_lvlEq s c ==> CL_Expr_Resolves env c ==> CL_Expr_Resolves env s
Proof
  gen_tac >> Induct >> simp [CL_Expr_Resolves_def] >>
  Cases_on `c` >>
  simp [Once CL_Expr_lvlEq_def, CL_Expr_Resolves_def] >>
  rpt strip_tac >> gvs [] >>
  metis_tac [CL_isEquivList_length]
QED

(* Lean: ConLeche.Expr.resolves_of_annEq  Verify_Resolves.lean:388 *)
Theorem CL_Expr_resolves_of_annEq:
  !(env:CL_Env) (f:CL_Name -> CL_ConstantInfo option) (s:CL_Expr) (c:CL_Expr).
    CL_annEq f s c ==> CL_Expr_Resolves env c ==> CL_Expr_Resolves env s
Proof
  gen_tac >> ho_match_mp_tac CL_annEq_ind >>
  rpt conj_tac >> rpt gen_tac >>
  simp [Once CL_annEq_def] >> rpt strip_tac >>
  TRY (drule_all CL_Expr_resolves_of_lvlEq >> simp []) >>
  fs [CL_Expr_Resolves_def]
QED
