Theory CL3_Verify_Cached_DiscC3_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Env CLT_Kernel_CoreDefs CL_Verify_Shift_1
  CL_Verify_InstSpine_1 CL_Verify_InstLevels_1 CLT_Verify_Shift CLT_Verify_Inductives_NestedRead
  CL_Verify_EnvWF_1 CLT_Verify_EnvWF CL3_Verify_Cached_Grind_1 CL3_Verify_Cached_Grind_2
  CL3_Verify_Cached_Grind_3 CL3_Verify_Cached_Grind_4 CL3_Verify_Cached_Grind_5 CL3_Verify_Cached_Grind_6
  CL3_Verify_Cached_Grind_7 CL3_Verify_Cached_Grind_8 CL3_Verify_Cached_SimCEff_1 CL3_Verify_Cached_SimCEff_2
  CL3_Verify_Cached_SimCEff_4 CL3_Verify_Cached_SimCEff_5 CL3_Verify_Cached_SimCEff_6
  CL3_Verify_Cached_SimCEff_8 CL3_Verify_Cached_SimCEff_9 CL3_Verify_Cached_SimCEff_10
  CL3_Verify_Cached_SimCEff_11 CL3_Verify_Cached_SimCEff_12 CL3_Verify_Cached_SimCEff_13
  CL3_Verify_Cached_SimCEff_14 CL3_Verify_Cached_SimCEff_15 CL3_Verify_Cached_SimCEff_16
  CL3_Verify_Cached_SimCEff_17 CL3_Verify_Cached_SimCEff_18 CL3_Verify_Cached_SimCEff_19
  CL3_Verify_IotaReduct_1 CL3_Verify_Cached_DiscC3_1 CL3_Verify_Cached_DiscC3_2 CL3_Verify_Cached_DiscC3_3
  CL3_Verify_Cached_DiscC3_4 CL3_Verify_Cached_DiscC3_5 CL3_Verify_Cached_DiscC3_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.pinInst  Verify_Cached_DiscC3.lean:712 *)
Definition CL_Cached_pinInst_def:
  (CL_Cached_pinInst : CL_Name list -> CL_Level list -> CL_Expr list -> num -> CL_Expr -> CL_Expr)
    (lps:CL_Name list)
    (us:CL_Level list)
    (args:CL_Expr list)
    (t:num)
    (p:CL_Expr) =
    CL_Expr_instSpine args t (CL_Expr_instantiateLevelParams lps us p)
End

(* Lean: ConLeche.Cached.fireCmp  Verify_Cached_DiscC3.lean:717 *)
Definition CL_Cached_fireCmp_def:
  (CL_Cached_fireCmp : CL_RecRuleFire -> num -> CL_Name list -> CL_Level list -> CL_Name list -> CL_Expr list -> num -> CL_Level list # CL_Expr list)
    (CL_RecRuleFire_nested lvls pins)
    (ctorParams:num)
    (lps:CL_Name list)
    (us:CL_Level list)
    (cvjLps:CL_Name list)
    (args:CL_Expr list)
    (rP:num) =
    (MAP (CL_Level_subst lps us) lvls, MAP (CL_Cached_pinInst lps us (TAKE rP args) (rP - 1)) pins) /\
  (CL_Cached_fireCmp : CL_RecRuleFire -> num -> CL_Name list -> CL_Level list -> CL_Name list -> CL_Expr list -> num -> CL_Level list # CL_Expr list)
    CL_RecRuleFire_plain
    (ctorParams:num)
    (lps:CL_Name list)
    (us:CL_Level list)
    (cvjLps:CL_Name list)
    (args:CL_Expr list)
    (rP:num) =
    (MAP (CL_Level_subst lps us) (MAP CL_Level_param cvjLps), TAKE ctorParams args) /\
  (CL_Cached_fireCmp : CL_RecRuleFire -> num -> CL_Name list -> CL_Level list -> CL_Name list -> CL_Expr list -> num -> CL_Level list # CL_Expr list)
    (CL_RecRuleFire_levels lvls)
    (ctorParams:num)
    (lps:CL_Name list)
    (us:CL_Level list)
    (cvjLps:CL_Name list)
    (args:CL_Expr list)
    (rP:num) =
    (MAP (CL_Level_subst lps us) lvls, TAKE ctorParams args)
End

(* Lean: ConLeche.Cached.recFireComparands_eq  Verify_Cached_DiscC3.lean:727 *)
Theorem CL_Cached_recFireComparands_eq:
  !(rl:CL_RecRule) (cnP:num) (lps:CL_Name list) (us:CL_Level list) (cvjLps:CL_Name list) (args:CL_Expr list) (rP:num).
    CL_recFireComparands rl cnP lps us cvjLps args rP = CL_Cached_fireCmp rl.fire cnP lps us cvjLps args rP
Proof
  rpt gen_tac >> Cases_on `rl.fire` >> simp [CL_recFireComparands_def, CL_Cached_fireCmp_def, CL_Cached_pinInst_def, MAP_MAP_o, combinTheory.o_DEF] >> AP_THM_TAC >> AP_TERM_TAC >> simp [FUN_EQ_THM, CL_Cached_pinInst_def]
QED

(* Lean: ConLeche.Cached.fireCmp_nested  Verify_Cached_DiscC3.lean:734 *)
Theorem CL_Cached_fireCmp_nested:
  !(lvls:CL_Level list) (pins:CL_Expr list) (n:num) (lps:CL_Name list) (us:CL_Level list) (cvjLps:CL_Name list) (args:CL_Expr list) (rP:num).
    CL_Cached_fireCmp (CL_RecRuleFire_nested lvls pins) n lps us cvjLps args rP =
      (MAP (CL_Level_subst lps us) lvls, MAP (CL_Cached_pinInst lps us (TAKE rP args) (rP - 1)) pins)
Proof
  simp [CL_Cached_fireCmp_def]
QED

(* Lean: ConLeche.Cached.fireCmp_plain  Verify_Cached_DiscC3.lean:739 *)
Theorem CL_Cached_fireCmp_plain:
  !(n:num) (lps:CL_Name list) (us:CL_Level list) (cvjLps:CL_Name list) (args:CL_Expr list) (rP:num).
    CL_Cached_fireCmp CL_RecRuleFire_plain n lps us cvjLps args rP =
      (MAP (CL_Level_subst lps us) (MAP CL_Level_param cvjLps), TAKE n args)
Proof
  simp [CL_Cached_fireCmp_def]
QED

(* Lean: ConLeche.Cached.fireCmp_levels  Verify_Cached_DiscC3.lean:744 *)
Theorem CL_Cached_fireCmp_levels:
  !(lvls:CL_Level list) (n:num) (lps:CL_Name list) (us:CL_Level list) (cvjLps:CL_Name list) (args:CL_Expr list) (rP:num).
    CL_Cached_fireCmp (CL_RecRuleFire_levels lvls) n lps us cvjLps args rP =
      (MAP (CL_Level_subst lps us) lvls, TAKE n args)
Proof
  simp [CL_Cached_fireCmp_def]
QED

(* Lean: ConLeche.Cached.fireCmp_fst_length  Verify_Cached_DiscC3.lean:749 *)
Theorem CL_Cached_fireCmp_fst_length:
  !(rl:CL_RecRule) (n:num) (lps:CL_Name list) (us:CL_Level list) (cvjLps:CL_Name list) (args:CL_Expr list) (rP:num).
    LENGTH (FST (CL_Cached_fireCmp rl.fire n lps us cvjLps args rP)) = CL_recFireLevelCount rl cvjLps
Proof
  rpt gen_tac >> Cases_on `rl.fire` >> simp [CL_Cached_fireCmp_def, CL_recFireLevelCount_def]
QED

(* Lean: ConLeche.Cached.AllClosed  Verify_Cached_DiscC3.lean:755 *)
Definition CL_Cached_AllClosed_def:
  (CL_Cached_AllClosed : CL_Expr list -> bool) (xs:CL_Expr list) <=>
    !(x:CL_Expr). MEM x xs ==> ~CL_Expr_hasFvar x
End

(* Lean: ConLeche.Cached.allWS_pinInst  Verify_Cached_DiscC3.lean:758 *)
Theorem CL_Cached_allWS_pinInst:
  !(d:num) (pins:CL_Expr list) (args:CL_Expr list) (lps:CL_Name list) (us:CL_Level list) (t:num).
    CL_Cached_AllClosed pins ==>
    CL_Cached_AllWS d args ==>
    CL_Cached_AllWS d (MAP (CL_Cached_pinInst lps us args t) pins)
Proof
  rw [CL_Cached_AllWS_def, MEM_MAP] >>
  simp [CL_Cached_pinInst_def] >> irule CL_instSpine_WScoped >>
  simp [] >> irule CL_Expr_WScoped_of_not_hasFvar >>
  fs [CL_Expr_hasFvar_instantiateLevelParams, CL_Cached_AllClosed_def]
QED

(* Lean: ConLeche.Cached.FireClosed  Verify_Cached_DiscC3.lean:767 *)
Definition CL_Cached_FireClosed_def:
  ((CL_Cached_FireClosed : CL_RecRuleFire -> bool) CL_RecRuleFire_plain <=> T) /\
  ((CL_Cached_FireClosed : CL_RecRuleFire -> bool) (CL_RecRuleFire_nested _ pins) <=>
     CL_Cached_AllClosed pins) /\
  ((CL_Cached_FireClosed : CL_RecRuleFire -> bool) (CL_RecRuleFire_levels _) <=> T)
End

(* Lean: ConLeche.Cached.FireClosed.nested_eq  Verify_Cached_DiscC3.lean:773 *)
Theorem CL_Cached_FireClosed_nested_eq:
  !(lvls:CL_Level list) (pins:CL_Expr list).
    CL_Cached_FireClosed (CL_RecRuleFire_nested lvls pins) <=> CL_Cached_AllClosed pins
Proof
  simp [CL_Cached_FireClosed_def]
QED

(* Lean: ConLeche.Cached.OptRuleOK  Verify_Cached_DiscC3.lean:776 *)
Definition CL_Cached_OptRuleOK_def:
  ((CL_Cached_OptRuleOK : CL_RecRule option -> bool) NONE <=> T) /\
  ((CL_Cached_OptRuleOK : CL_RecRule option -> bool) (SOME (rl:CL_RecRule)) <=>
     ~CL_Expr_hasFvar rl.rhs /\ CL_Cached_FireClosed rl.fire)
End

(* Lean: ConLeche.Cached.OptRuleOK.some_eq  Verify_Cached_DiscC3.lean:781 *)
Theorem CL_Cached_OptRuleOK_some_eq:
  !(rl:CL_RecRule).
    CL_Cached_OptRuleOK (SOME rl) <=> ~CL_Expr_hasFvar rl.rhs /\ CL_Cached_FireClosed rl.fire
Proof
  simp [CL_Cached_OptRuleOK_def]
QED

(* Lean: ConLeche.Cached.AllRulesOK  Verify_Cached_DiscC3.lean:784 *)
Definition CL_Cached_AllRulesOK_def:
  (CL_Cached_AllRulesOK : CL_RecRule list -> bool) (rules:CL_RecRule list) <=>
    !(rl:CL_RecRule). MEM rl rules ==> CL_Cached_OptRuleOK (SOME rl)
End

Theorem discC3_find_some_mem[local]:
  !xs P x. FIND P xs = SOME x ==> MEM x xs
Proof
  Induct >> simp [FIND_thm] >> rw [] >> fs [] >> metis_tac []
QED

(* Lean: ConLeche.Cached.allRulesOK_find  Verify_Cached_DiscC3.lean:787 *)
Theorem CL_Cached_allRulesOK_find:
  !(rules:CL_RecRule list).
    CL_Cached_AllRulesOK rules ==> (!(cj:CL_Name). CL_Cached_OptRuleOK (CL_Cached_findRule rules cj))
Proof
  rw [CL_Cached_findRule_def, CL_Cached_AllRulesOK_def] >>
  Cases_on `FIND (\r:CL_RecRule. r.ctor = cj) rules`
  >- simp [CL_Cached_OptRuleOK_def]
  >> metis_tac [discC3_find_some_mem]
QED

(* Lean: ConLeche.Cached.EnvWF.ctorTy_closed  Verify_Cached_DiscC3.lean:794 *)
Theorem CL_Cached_EnvWF_ctorTy_closed:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(cj:CL_Name) (cvj:CL_ConstantVal) (nP:num) (nF:num) (TT:CL_Name).
       CL_Env_findQ env cj = SOME (CL_ConstantInfo_ctorInfo cvj nP nF TT) ==> ~CL_Expr_hasFvar cvj.type)
Proof
  rw [] >>
  `CL_ConstWF env (CL_ConstantInfo_ctorInfo cvj nP nF TT)` by
    metis_tac [CL_EnvWF_def, CL_Env_findQ_mem] >>
  fs [CL_ConstWF_def, CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.Cached.EnvWF.rules_ok  Verify_Cached_DiscC3.lean:798 *)
Theorem CL_Cached_EnvWF_rules_ok:
  !(env:CL_Env) (isK:bool).
    CL_EnvWF env ==>
    (!(c:CL_Name) (cv:CL_ConstantVal) (mI:num) (rP:num) (rules:CL_RecRule list).
       CL_Env_findQ env c = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==> CL_Cached_AllRulesOK rules)
Proof
  rw [CL_Cached_AllRulesOK_def, CL_Cached_OptRuleOK_def] >>
  `CL_ConstWF env (CL_ConstantInfo_recInfo cv mI rP isK rules)` by
    metis_tac [CL_EnvWF_def, CL_Env_findQ_mem] >>
  fs [CL_ConstWF_def] >>
  first_x_assum (drule_then strip_assume_tac) >>
  Cases_on `rl.fire` >>
  fs [CL_Cached_FireClosed_def, CL_Cached_AllClosed_def, CL_NestedRead_def]
QED

(* Lean: ConLeche.Cached.wscoped_iotaReduct  Verify_Cached_DiscC3.lean:810 *)
Theorem CL_Cached_wscoped_iotaReduct:
  !(d:num) (rl:CL_RecRule) (lps:CL_Name list) (us:CL_Level list) (rP:num) (vals:CL_Expr list).
    ~CL_Expr_hasFvar rl.rhs ==>
    CL_Cached_AllWS d vals ==>
    CL_Expr_WScoped d (CL_RecRule_iotaReduct rl lps us rP vals)
Proof
  metis_tac [CL_RecRule_iotaReduct_WScoped, CL_Cached_AllWS_def]
QED

(* Lean: ConLeche.Cached.ctorVal?  Verify_Cached_DiscC3.lean:817 *)
Definition CL_Cached_ctorValQ_def:
  (CL_Cached_ctorValQ : CL_Env -> CL_Name -> CL_ConstantVal option) (env:CL_Env) (n:CL_Name) =
    case CL_Env_findQ env n of SOME (CL_ConstantInfo_ctorInfo cv _ _ _) => SOME cv | _ => NONE
End

(* Lean: ConLeche.Cached.ctorVal?_some  Verify_Cached_DiscC3.lean:823 *)
Theorem CL_Cached_ctorValQ_some:
  !(env:CL_Env) (n:CL_Name) (cv:CL_ConstantVal).
    CL_Cached_ctorValQ env n = SOME cv ==>
    (?(nP:num) (nF:num) (TT:CL_Name). CL_Env_findQ env n = SOME (CL_ConstantInfo_ctorInfo cv nP nF TT))
Proof
  rpt gen_tac >> Cases_on `CL_Env_findQ env n` >>
  simp [CL_Cached_ctorValQ_def] >> Cases_on `x` >> simp []
QED

(* Lean: ConLeche.Cached.ctorVal?_of  Verify_Cached_DiscC3.lean:830 *)
Theorem CL_Cached_ctorValQ_of:
  !(env:CL_Env) (n:CL_Name) (cv:CL_ConstantVal) (nP:num) (nF:num) (TT:CL_Name).
    CL_Env_findQ env n = SOME (CL_ConstantInfo_ctorInfo cv nP nF TT) ==> CL_Cached_ctorValQ env n = SOME cv
Proof
  simp [CL_Cached_ctorValQ_def]
QED
