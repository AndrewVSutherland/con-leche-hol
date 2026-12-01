Theory CL3_Verify_InstSpine_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Verify_Shift CL_Kernel_ExprOps_1 CL_Verify_Shift_1
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL_Verify_InstLevels_1
  CL_Verify_InstSpine_1 CL_Verify_Subst_1 CLT_Kernel_PropRead CL3_Verify_Shift_1 CL3_Verify_Shift_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.shiftFrom_instSpine  Verify_InstSpine.lean:32 *)
Theorem CL_shiftFrom_instSpine:
  !(p:num) (args:CL_Expr list) (t:num) (e:CL_Expr).
    CL_Expr_shiftFrom p (CL_Expr_instSpine args t e) =
      CL_Expr_instSpine (MAP (CL_Expr_shiftFrom p) args) t (CL_Expr_shiftFrom p e)
Proof
  gen_tac >> Induct >>
  simp [CL_Expr_instSpine_def, CL_Expr_shiftFrom_instantiate1_gen]
QED

(* Lean: ConLeche.recFireComparands_fst_congr  Verify_InstSpine.lean:97 *)
Theorem CL_recFireComparands_fst_congr:
  !(cnP:num) (rl:CL_RecRule) (lps:CL_Name list) (us:CL_Level list) (cvjLps:CL_Name list) (args:CL_Expr list) (args':CL_Expr list) (mI:num).
    FST (CL_recFireComparands rl cnP lps us cvjLps args mI) =
      FST (CL_recFireComparands rl cnP lps us cvjLps args' mI)
Proof
  rpt gen_tac >> Cases_on `rl.fire` >> simp [CL_recFireComparands_def]
QED

(* Lean: ConLeche.recFireComparands_snd_shift  Verify_InstSpine.lean:106 *)
Theorem CL_recFireComparands_snd_shift:
  !(cnP:num) (p:num) (rl:CL_RecRule) (lps:CL_Name list) (us:CL_Level list) (cvjLps:CL_Name list) (args:CL_Expr list) (mI:num).
    (!(lvls:CL_Level list) (pins:CL_Expr list).
       rl.fire = CL_RecRuleFire_nested lvls pins ==> (!(pin:CL_Expr). MEM pin pins ==> ~CL_Expr_hasFvar pin)) ==>
    SND (CL_recFireComparands rl cnP lps us cvjLps (MAP (CL_Expr_shiftFrom p) args) mI) =
      MAP (CL_Expr_shiftFrom p) (SND (CL_recFireComparands rl cnP lps us cvjLps args mI))
Proof
  rpt gen_tac >> Cases_on `rl.fire` >>
  simp [CL_recFireComparands_def, MAP_TAKE, MAP_MAP_o,
        combinTheory.o_DEF, CL_shiftFrom_instSpine] >>
  strip_tac >> irule MAP_CONG >>
  simp [MAP_TAKE] >> rpt strip_tac >>
  `~CL_Expr_hasFvar x` by metis_tac [] >>
  simp [CL_Expr_shiftFrom_eq_self_of_not_hasFvar,
        CL_Expr_hasFvar_instantiateLevelParams]
QED

(* Lean: ConLeche.recFireComparands_snd_WScoped  Verify_InstSpine.lean:135 *)
Theorem CL_recFireComparands_snd_WScoped:
  !(cnP:num) (d:num) (rl:CL_RecRule) (lps:CL_Name list) (us:CL_Level list) (cvjLps:CL_Name list) (args:CL_Expr list) (mI:num).
    (!(a:CL_Expr). MEM a args ==> CL_Expr_WScoped d a) ==>
    (!(lvls:CL_Level list) (pins:CL_Expr list).
       rl.fire = CL_RecRuleFire_nested lvls pins ==> (!(pin:CL_Expr). MEM pin pins ==> ~CL_Expr_hasFvar pin)) ==>
    (!(x:CL_Expr). MEM x (SND (CL_recFireComparands rl cnP lps us cvjLps args mI)) ==> CL_Expr_WScoped d x)
Proof
  rpt gen_tac >> Cases_on `rl.fire` >>
  simp [CL_recFireComparands_def, MEM_MAP] >> rpt strip_tac >>
  gvs [] >>
  TRY (irule CL_instSpine_WScoped) >>
  metis_tac [MEM_TAKE, CL_Expr_WScoped_of_not_hasFvar,
             CL_Expr_hasFvar_instantiateLevelParams]
QED

(* Lean: ConLeche.instPisAt_isSome_of_stripPis  Verify_InstSpine.lean:165 *)
Theorem CL_instPisAt_isSome_of_stripPis:
  !(args:CL_Expr list) (e:CL_Expr).
    IS_SOME (CL_Expr_stripPis (LENGTH args) e) ==> IS_SOME (CL_Expr_instPisAt args e)
Proof
  Induct_on `args` >- simp [CL_Expr_instPisAt_def] >>
  gen_tac >> Cases >>
  simp [CL_Expr_instPisAt_def, CL_Expr_stripPis_def, IS_SOME_MAP] >>
  metis_tac [CL_Expr_stripPis_instantiate1_isSome]
QED

(* Lean: ConLeche.recFireComparands_plain  Verify_InstSpine.lean:190 *)
Theorem CL_recFireComparands_plain:
  !(cnP:num) (rl:CL_RecRule) (lps:CL_Name list) (us:CL_Level list) (cvjLps:CL_Name list) (args:CL_Expr list) (rP:num).
    rl.fire = CL_RecRuleFire_plain ==>
    FST (CL_recFireComparands rl cnP lps us cvjLps args rP) =
      MAP (\(p:CL_Name). CL_Level_subst lps us (CL_Level_param p)) cvjLps
Proof
  simp [CL_recFireComparands_def]
QED

(* Lean: ConLeche.wscoped_getD  Verify_InstSpine.lean:203 *)
Theorem CL_wscoped_getD:
  !(d:num) (l:CL_Expr list).
    (!(x:CL_Expr). MEM x l ==> CL_Expr_WScoped d x) ==>
    (!(n:num). CL_Expr_WScoped d (CL_List_getD l n (CL_Expr_bvar 0)))
Proof
  rw [CL_List_getD_def, oEL_THM] >>
  Cases_on `n < LENGTH l` >> simp [CL_Option_getD_def, CL_Expr_WScoped_def] >>
  metis_tac [MEM_EL]
QED

(* Lean: ConLeche.wscoped_instLevels_of_not_hasFvar  Verify_InstSpine.lean:218 *)
Theorem CL_wscoped_instLevels_of_not_hasFvar:
  !(e:CL_Expr).
    ~CL_Expr_hasFvar e ==>
    (!(ps:CL_Name list) (us:CL_Level list) (d:num).
       CL_Expr_WScoped d (CL_Expr_instantiateLevelParams ps us e))
Proof
  metis_tac [CL_Expr_WScoped_of_not_hasFvar,
             CL_Expr_hasFvar_instantiateLevelParams]
QED

(* Lean: ConLeche.unitFieldTele_shiftFrom  Verify_InstSpine.lean:261 *)
Theorem CL_unitFieldTele_shiftFrom:
  !(p:num) (cty:CL_Expr).
    ~CL_Expr_hasFvar cty ==>
    (!(n:num) (args:CL_Expr list).
       CL_unitFieldTele cty n (MAP (CL_Expr_shiftFrom p) args) =
         OPTION_MAP (CL_Expr_shiftFrom p) (CL_unitFieldTele cty n args))
Proof
  rpt strip_tac >> Cases_on `CL_Expr_peelPis n cty` >>
  fs [CL_unitFieldTele_eq, CL_shiftFrom_instSpine] >>
  metis_tac [CL_hasFvar_peelPis, CL_Expr_shiftFrom_eq_self_of_not_hasFvar]
QED
