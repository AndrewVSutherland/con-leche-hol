Theory CL3_Verify_IotaReduct_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CL_Verify_Shift_2 CL_Verify_InstSpine_1 CL_Verify_Shift_1
  CL_Verify_InstLevels_1 CL_Verify_Leaves_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.hasFvar_lamBody  Verify_IotaReduct.lean:83 *)
Theorem CL_Expr_hasFvar_lamBody:
  !(k:num) (e:CL_Expr). ~CL_Expr_hasFvar e ==> ~CL_Expr_hasFvar (CL_Expr_lamBody k e)
Proof
  Induct_on `k` >> Cases_on `e` >>
  simp [CL_Expr_lamBody_def, CL_Expr_hasFvar_def] >> metis_tac []
QED

(* Lean: ConLeche.Expr.looseBVarsBounded_lamBody  Verify_IotaReduct.lean:95 *)
Theorem CL_Expr_looseBVarsBounded_lamBody:
  !(k:num) (e:CL_Expr) (n:num).
    CL_Expr_looseBVarsBounded n e ==> CL_Expr_looseBVarsBounded (n + k) (CL_Expr_lamBody k e)
Proof
  Induct_on `k`
  >- (Cases_on `e` >> simp [CL_Expr_lamBody_def]) >>
  Cases_on `e` >> simp_tac pure_ss [CL_Expr_lamBody_def] >> rpt strip_tac >>
  rename1 `CL_Expr_looseBVarsBounded (bound + SUC kk) _` >>
  FIRST [irule CL_Expr_looseBVarsBounded_mono >> qexists_tac `bound` >>
         simp [] >> NO_TAC,
         `bound + SUC kk = (bound + 1) + kk` by decide_tac >> pop_assum SUBST1_TAC >>
         qpat_x_assum `CL_Expr_looseBVarsBounded _ (CL_Expr_lam _ _)`
           (strip_assume_tac o PURE_REWRITE_RULE [CL_Expr_looseBVarsBounded_def]) >>
         metis_tac []]
QED

(* Lean: ConLeche.Expr.constsResolve_lamBody  Verify_IotaReduct.lean:110 *)
Theorem CL_Expr_constsResolve_lamBody:
  !(env:CL_Env) (k:num) (e:CL_Expr).
    CL_Expr_constsResolve env e ==> CL_Expr_constsResolve env (CL_Expr_lamBody k e)
Proof
  gen_tac >> Induct_on `k` >> Cases_on `e` >>
  simp [CL_Expr_lamBody_def, CL_Expr_constsResolve_def] >> metis_tac []
QED

(* Lean: ConLeche.RecRule.iotaReduct_eq_instSpine  Verify_IotaReduct.lean:129 *)
Theorem CL_RecRule_iotaReduct_eq_instSpine:
  !(rl:CL_RecRule) (lps:CL_Name list) (us:CL_Level list) (rP:num) (vals:CL_Expr list).
    CL_RecRule_iotaReduct rl lps us rP vals =
      CL_Expr_instSpine vals (LENGTH vals - 1)
        (CL_Expr_instantiateLevelParams lps us (CL_Expr_lamBody (rP + rl.nfields) rl.rhs))
Proof
  simp [CL_RecRule_iotaReduct_def, CL_instantiateList_reverse_eq_instSpine]
QED

(* Lean: ConLeche.RecRule.iotaReduct_WScoped  Verify_IotaReduct.lean:136 *)
Theorem CL_RecRule_iotaReduct_WScoped:
  !(d:num) (rl:CL_RecRule) (lps:CL_Name list) (us:CL_Level list) (rP:num) (vals:CL_Expr list).
    ~CL_Expr_hasFvar rl.rhs ==>
    (!(a:CL_Expr). MEM a vals ==> CL_Expr_WScoped d a) ==>
    CL_Expr_WScoped d (CL_RecRule_iotaReduct rl lps us rP vals)
Proof
  rpt strip_tac >> simp [CL_RecRule_iotaReduct_eq_instSpine] >>
  irule CL_instSpine_WScoped >> simp [] >>
  irule CL_Expr_WScoped_of_not_hasFvar >>
  simp [CL_Expr_hasFvar_instantiateLevelParams, CL_Expr_hasFvar_lamBody]
QED

(* Lean: ConLeche.RecRule.iotaReduct_closed  Verify_IotaReduct.lean:144 *)
Theorem CL_RecRule_iotaReduct_closed:
  !(rl:CL_RecRule) (lps:CL_Name list) (us:CL_Level list) (rP:num) (vals:CL_Expr list).
    CL_Expr_looseBVarsBounded 0 rl.rhs ==>
    LENGTH vals = rP + rl.nfields ==>
    (!(a:CL_Expr). MEM a vals ==> CL_Expr_looseBVarsBounded 0 a) ==>
    CL_Expr_looseBVarsBounded 0 (CL_RecRule_iotaReduct rl lps us rP vals)
Proof
  rpt strip_tac >> PURE_REWRITE_TAC [CL_RecRule_iotaReduct_eq_instSpine] >>
  irule CL_instSpine_closed >>
  asm_simp_tac bool_ss [CL_Expr_looseBVarsBounded_instantiateLevelParams] >>
  drule (Q.SPEC `rP + (rl:CL_RecRule).nfields` CL_Expr_looseBVarsBounded_lamBody) >>
  simp []
QED

(* Lean: ConLeche.RecRule.fvarLeaves_iotaReduct  Verify_IotaReduct.lean:155 *)
Theorem CL_RecRule_fvarLeaves_iotaReduct:
  !(rl:CL_RecRule) (lps:CL_Name list) (us:CL_Level list) (rP:num) (vals:CL_Expr list).
    ~CL_Expr_hasFvar rl.rhs ==>
    (!(l:num # CL_Expr).
       MEM l (CL_Expr_fvarLeaves (CL_RecRule_iotaReduct rl lps us rP vals)) ==>
       (?(a:CL_Expr). MEM a vals /\ MEM l (CL_Expr_fvarLeaves a)))
Proof
  rpt strip_tac >>
  qpat_x_assum `MEM _ (CL_Expr_fvarLeaves (CL_RecRule_iotaReduct _ _ _ _ _))`
    (assume_tac o PURE_REWRITE_RULE [CL_RecRule_iotaReduct_eq_instSpine]) >>
  drule CL_fvarLeaves_instSpine >>
  `CL_Expr_fvarLeaves (CL_Expr_instantiateLevelParams lps us
     (CL_Expr_lamBody (rP + rl.nfields) rl.rhs)) = []` by
    (irule CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar >>
     simp [CL_Expr_hasFvar_instantiateLevelParams, CL_Expr_hasFvar_lamBody]) >>
  simp []
QED
