Theory CL3_Model_BasisRename_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT_Model_Env_Laws CLT3_Kernel_TrustAxioms CLT_Kernel_CoreDefs CLT_SetModel_TupleTower CL_Verify_EnvWF_1
  CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax CLT_Verify_Denote CLT_SetTheory_Derive_Pt
  CLT_Verify_EnvPreds CLT_Kernel_Expr CLT_Kernel_Basis CLT_Kernel_Name CLT_Verify_Inductives_NestedRead
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CL_Verify_EnvPreds_1
  CLT_Verify_Denote_Pinned CLT_Semantics_WellDenoted CLT_Kernel_ExprOps CLT_Verify_ProjTele CLT_Kernel_Level
  CL_Verify_InstLevels_1 CLT3_Kernel_CoreDefs CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT3_Kernel_StdAxioms
  CLT_Verify_EnvWF CL_Kernel_Name_1 CLT_Verify_Level CLT_Model_Currency CLT_SetModel_Ops
  CLT_SetTheory_Derive_TypeU CL3_Verify_PinRen_1 CL3_Verify_PinRen_2 CL3_Verify_PinRen_3 CL3_Verify_EnvGuards_1
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_DivMod_1 CL3_Model_DivMod_2 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Env_Laws_1 CL3_Kernel_CoreDefs_1
  CL3_Semantics_DivModEval_1 CL3_Model_BasisRename_1 CL3_Model_BasisRename_2 CL3_Model_BasisRename_3
  CL3_Model_BasisRename_4 CL3_Model_BasisRename_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem rename_base_model:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\ CL_Verify_RenEnv env env' /\
  CL_EnvWF env' /\
  (!n ci. CL_Env_findQ env' n = SOME ci ==> MEM n CL_reservedBasisNames ==>
          CL_Verify_PinLinked env' n ci) ==>
  CL_Model_EnvModel L env' (CL_Model_renAcval m env env')
Proof
  strip_tac >>
  `CL_Verify_BasisPinnedTT env' (CL_Model_renAcval m env env')` by
    metis_tac [CL_Model_basisPinned_ren] >>
  `CL_ProjOkT env'` by metis_tac [CL_Model_projOk_ren] >>
  `CL_RecCtorsStored env'` by metis_tac [CL_Model_recCtors_ren] >>
  `!n ci. CL_Env_findQ env' n = SOME ci ==> !psi1 psi2.
     (!p. MEM p (CL_ConstantInfo_toConstantVal ci).levelParams ==> psi1 p = psi2 p) ==>
     CL_Model_renAcval m env env' n psi1 = CL_Model_renAcval m env env' n psi2` by
    metis_tac [CL_Model_acvalParams_ren] >>
  fs [CL_Model_EnvModel_def] >> simp [CL_Model_renAcval_def]
QED

Theorem rename_const_reads:
  !L env env' m c c'.
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  (!psi d e. CL_Verify_denote (CL_Model_renAcval m env env') env' psi d e =
             CL_Verify_denote m env psi d e) /\
  MEM c env.consts /\
  (c' = c /\ CL_Env_findQ env' (CL_ConstantInfo_name c) = CL_Env_findQ env (CL_ConstantInfo_name c) \/
   CL_Env_findQ env (CL_ConstantInfo_name c) = SOME c /\
   CL_Env_findQ env' (CL_ConstantInfo_name c) = SOME c' /\
   MEM (CL_ConstantInfo_name c) CL_reservedBasisNames /\
   CL_Verify_PinCopy c (CL_pinnedInfo (CL_ConstantInfo_name c)) /\
   CL_Verify_PinCopy c' (CL_pinnedInfo (CL_ConstantInfo_name c))) ==>
  ?tr. (!psi. CL_Verify_denote (CL_Model_renAcval m env env') env' psi 0
                           (CL_ConstantInfo_toConstantVal c').type =
              CL_Verify_denote m env (tr psi) 0 (CL_ConstantInfo_toConstantVal c).type) /\
       (!psi. CL_Model_renAcval m env env' (CL_ConstantInfo_name c') psi =
              m (CL_ConstantInfo_name c) (tr psi))
Proof
  rpt gen_tac >> strip_tac
  >- (qexists_tac `\x. x` >> fs [CL_Model_renAcval_same]) >>
  `CL_Verify_ConstRen c c'` by simp [CL_Verify_ConstRen_def] >>
  `CL_ConstantInfo_name c' = CL_ConstantInfo_name c` by
     metis_tac [CL_Verify_ConstRen_name] >>
  qexists_tac `\psi. CL_Level_substFn psi (CL_ConstantInfo_toConstantVal c).levelParams
                      (MAP CL_Level_param (CL_ConstantInfo_toConstantVal c').levelParams)` >>
  conj_tac
  >- (simp [] >> metis_tac [CL_Model_denote_pair]) >>
  simp [CL_Model_renAcval_def] >> metis_tac [CL_Model_renTr_pair]
QED

Theorem rename_rule_rhs_defined:
  CL_Model_EnvModel L env m /\
  CL_Env_findQ env n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
  MEM rl rules ==>
  CL_Expr_allLevelParamsDefined cv.levelParams rl.rhs
Proof
  rw [CL_Model_EnvModel_def, CL_EnvWF_def] >>
  drule CL_Env_findQ_mem >> strip_tac >>
  qpat_x_assum `!c. MEM c env.consts ==> CL_ConstWF env c` (drule_then mp_tac) >>
  simp [CL_ConstWF_def]
QED

Theorem rename_rec_pair:
  CL_Model_EnvModel L env m /\ CL_Verify_RenEnv env env' /\
  CL_Env_findQ env' n = SOME (CL_ConstantInfo_recInfo cv' mI rP isK rules') ==>
  ?cv rules. CL_Env_findQ env n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
     ((~MEM n CL_reservedBasisNames /\ cv = cv' /\ rules = rules') \/
      (MEM n CL_reservedBasisNames /\
       CL_Verify_PinCopy (CL_ConstantInfo_recInfo cv mI rP isK rules) (CL_pinnedInfo n) /\
       CL_Verify_PinCopy (CL_ConstantInfo_recInfo cv' mI rP isK rules') (CL_pinnedInfo n) /\
       (!rl'. MEM rl' rules' ==>
        ?rl. MEM rl rules /\ rl'.ctor = rl.ctor /\ rl'.nfields = rl.nfields /\
          (rl'.fire = CL_RecRuleFire_plain /\ rl.fire = CL_RecRuleFire_plain \/
           ?ls. rl.fire = CL_RecRuleFire_levels ls /\
                rl'.fire = CL_RecRuleFire_levels
                  (MAP (CL_Level_subst cv.levelParams (MAP CL_Level_param cv'.levelParams)) ls) /\
                (!l. MEM l ls ==> CL_Level_allParamsDefined cv.levelParams l) /\
                LENGTH ls = LENGTH (CL_ConstantInfo_toConstantVal (CL_pinnedInfo rl.ctor)).levelParams) /\
          rl'.rhs = CL_Expr_instantiateLevelParams cv.levelParams
                      (MAP CL_Level_param cv'.levelParams) rl.rhs)))
Proof
  strip_tac >> Cases_on `MEM n CL_reservedBasisNames`
  >- (`?c. CL_Env_findQ env n = SOME c /\
          CL_Verify_ConstRen c (CL_ConstantInfo_recInfo cv' mI rP isK rules')` by
        metis_tac [CL_Verify_RenEnv_find, optionTheory.NOT_NONE_SOME, optionTheory.SOME_11] >>
      `CL_ConstantInfo_name c = n` by metis_tac [CL_Env_findQ_name] >>
      `CL_Verify_PinCopy c (CL_pinnedInfo n)` by
        metis_tac [CL_Model_EnvModel_def,CL_Verify_BasisPinnedTT_def] >>
      `CL_Verify_PinCopy (CL_ConstantInfo_recInfo cv' mI rP isK rules') (CL_pinnedInfo n)` by
        fs [CL_Verify_ConstRen_def] >>
      `CL_Verify_pinShapeOk (CL_pinnedInfo n)` by metis_tac [CL_Verify_pinnedInfo_wf] >>
      `CL_Model_conKind c = CL_Model_conKind (CL_ConstantInfo_recInfo cv' mI rP isK rules')` by
        metis_tac [CL_Verify_PinCopy_kind] >>
      Cases_on `c` >> fs [CL_Model_conKind_def] >>
      rename1 `CL_Env_findQ env n = SOME (CL_ConstantInfo_recInfo cv0 m0 p0 k0 rs0)` >>
      qspecl_then [`CL_pinnedInfo n`,`CL_ConstantInfo_recInfo cv' mI rP isK rules'`,
                   `cv0`,`m0`,`p0`,`k0`,`rs0`] mp_tac CL_Verify_PinCopy_recr >>
      simp [] >> strip_tac >> gvs [] >>
      qexistsl_tac [`cv0`,`rs0`] >> simp []) >>
  qexistsl_tac [`cv'`,`rules'`] >> metis_tac [CL_Verify_RenEnv_find_nonres]
QED

Theorem rename_ctor_shape:
  CL_Verify_ConstRen (CL_ConstantInfo_ctorInfo cv a b iT) (CL_ConstantInfo_ctorInfo cv' a b iT) ==>
  (IS_SOME (CL_Expr_stripPis k cv'.type) <=> IS_SOME (CL_Expr_stripPis k cv.type))
Proof
  simp [CL_Verify_ConstRen_def] >> strip_tac >- simp [] >>
  qmatch_asmsub_abbrev_tac `CL_Verify_PinCopy _ pin` >>
  `CL_Expr_allLevelParamsDefined (CL_ConstantInfo_toConstantVal pin).levelParams
                                (CL_ConstantInfo_toConstantVal pin).type` by
    metis_tac [Abbr `pin`,CL_Verify_pinnedInfo_wf] >>
  `cv'.type = CL_Expr_instantiateLevelParams cv.levelParams
                (MAP CL_Level_param cv'.levelParams) cv.type` by
    (mp_tac (Q.SPECL [`pin`,`CL_ConstantInfo_ctorInfo cv a b iT`,`CL_ConstantInfo_ctorInfo cv' a b iT`] CL_Verify_PinCopy_type_eq) >>
     simp [CL_ConstantInfo_toConstantVal_def]) >>
  `cv.type = CL_Expr_instantiateLevelParams cv'.levelParams
                (MAP CL_Level_param cv.levelParams) cv'.type` by
    (mp_tac (Q.SPECL [`pin`,`CL_ConstantInfo_ctorInfo cv' a b iT`,`CL_ConstantInfo_ctorInfo cv a b iT`] CL_Verify_PinCopy_type_eq) >>
     simp [CL_ConstantInfo_toConstantVal_def]) >>
  metis_tac [CL_Expr_stripPis_instantiateLevelParams_isSome]
QED

Theorem rename_ctor_pos:
  CL_Verify_ConstRen (CL_ConstantInfo_ctorInfo cv a b iT) (CL_ConstantInfo_ctorInfo cv' a b iT) /\
  LENGTH xs = LENGTH cv.levelParams /\ LENGTH ys = LENGTH cv.levelParams ==>
  (CL_Level_substFn phi cv'.levelParams xs = CL_Level_substFn phi cv'.levelParams ys <=>
   CL_Level_substFn phi cv.levelParams xs = CL_Level_substFn phi cv.levelParams ys)
Proof
  simp [CL_Verify_ConstRen_def] >> strip_tac >> simp [] >>
  fs [CL_Verify_PinCopy_def, CL_ConstantInfo_toConstantVal_def] >>
  eq_tac >> strip_tac >> irule CL_Model_substFn_pos >>
  metis_tac []
QED

Theorem rename_ctor_pos2:
  !cv a b iT cv' xs ys phi.
  CL_Verify_ConstRen (CL_ConstantInfo_ctorInfo cv a b iT) (CL_ConstantInfo_ctorInfo cv' a b iT) /\
  LENGTH xs = LENGTH cv.levelParams /\ LENGTH ys = LENGTH cv.levelParams ==>
  (CL_Level_substFn phi cv'.levelParams xs = CL_Level_substFn phi cv'.levelParams ys <=>
   CL_Level_substFn phi cv.levelParams xs = CL_Level_substFn phi cv.levelParams ys)
Proof
  metis_tac [rename_ctor_pos]
QED

Theorem rename_rule_comparands:
  CL_Verify_PinLinked env n (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
  CL_Verify_PinLinked env' n (CL_ConstantInfo_recInfo cv' mI rP isK rules') /\
  MEM rl rules /\ MEM rl' rules' /\ rl'.ctor = rl.ctor /\
  CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) /\
  CL_Env_findQ env' rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj' cnP cnF iT) /\
  ALL_DISTINCT cv'.levelParams /\ LENGTH cv'.levelParams = LENGTH cv.levelParams /\
  LENGTH us = LENGTH cv.levelParams /\
  (rl'.fire = CL_RecRuleFire_plain /\ rl.fire = CL_RecRuleFire_plain \/
   ?ls. rl.fire = CL_RecRuleFire_levels ls /\
        rl'.fire = CL_RecRuleFire_levels
           (MAP (CL_Level_subst cv.levelParams (MAP CL_Level_param cv'.levelParams)) ls) /\
        (!l. MEM l ls ==> CL_Level_allParamsDefined cv.levelParams l)) ==>
  FST (CL_recFireComparands rl' cnP cv'.levelParams us cvj'.levelParams [] rP) =
  FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP)
Proof
  rw [CL_recFireComparands_def]
  >- (fs [CL_Verify_PinLinked_def] >> metis_tac []) >>
  simp [MAP_MAP_o, MAP_EQ_f, combinTheory.o_DEF] >>
  metis_tac [CL_Verify_level_subst_ren]
QED

fun has_c s (w:term) = can (find_term (fn t => is_const t andalso #Name (dest_thy_const t) = s)) w;
fun has_ex (w:term) = can (find_term is_exists) w;
fun on_goal (p: term -> bool) (tac: tactic) : tactic = fn (g as (asl,w)) => if p w then tac g else NO_TAC g;

Theorem rename_pinned:
  !L env m n ci. CL_Model_EnvModel L env m /\ CL_Env_findQ env n = SOME ci /\ MEM n CL_reservedBasisNames ==>
    CL_Verify_PinCopy ci (CL_pinnedInfo n) /\ CL_Verify_PinLinked env n ci
Proof
  rw [CL_Model_EnvModel_def, CL_Verify_BasisPinnedTT_def] >> res_tac >> simp []
QED

Theorem rename_defn_reads:
  (!c'. MEM c' env'.consts ==> ?c. MEM c env.consts /\
     (c' = c /\ CL_Env_findQ env' (CL_ConstantInfo_name c) = CL_Env_findQ env (CL_ConstantInfo_name c) \/
      CL_Env_findQ env (CL_ConstantInfo_name c) = SOME c /\
      CL_Env_findQ env' (CL_ConstantInfo_name c) = SOME c' /\
      MEM (CL_ConstantInfo_name c) CL_reservedBasisNames /\
      CL_Verify_PinCopy c (CL_pinnedInfo (CL_ConstantInfo_name c)) /\
      CL_Verify_PinCopy c' (CL_pinnedInfo (CL_ConstantInfo_name c)))) /\
  (!psi d e. CL_Verify_denote m' env' psi d e = CL_Verify_denote m env psi d e) /\
  (!n. CL_Env_findQ env' n = CL_Env_findQ env n ==> m' n = m n) /\
  CL_Model_AcvalDefnInst L env m ==> CL_Model_AcvalDefnInst L env' m'
Proof
  strip_tac >> simp [CL_Model_AcvalDefnInst_def] >> rpt strip_tac >>
  qpat_x_assum `!c'. MEM c' env'.consts ==> _` (drule_then strip_assume_tac)
  >- (gvs [CL_ConstantInfo_name_def,CL_ConstantInfo_toConstantVal_def] >>
      sg `m' cv.name = m cv.name` >- metis_tac [] >> simp [] >>
      qpat_x_assum `CL_Model_AcvalDefnInst L env m` mp_tac >>
      rewrite_tac [CL_Model_AcvalDefnInst_def] >>
      disch_then (qspecl_then [`psi`,`cv`,`value`] mp_tac) >> simp [] >> metis_tac []) >>
  sg `CL_Verify_pinShapeOk (CL_pinnedInfo (CL_ConstantInfo_name c))` >-
    metis_tac [CL_Verify_pinnedInfo_wf] >>
  metis_tac [CL_Verify_PinCopy_not_defn]
QED

Theorem rename_char_aux:
  !a b. a < 128 /\ b < 128 ==> (CL_Char_ofNatAux a = CL_Char_ofNatAux b <=> a = b)
Proof
  rw [] >> eq_tac >> simp [] >> disch_tac >>
  `CL_Char_toNat (CL_Char_ofNatAux a) = a /\ CL_Char_toNat (CL_Char_ofNatAux b) = b` by
    (conj_tac >> irule (iffLR (BETA_RULE (CONJUNCT2 CL_Char_bij))) >> decide_tac) >>
  metis_tac []
QED

val rename_eval = EVAL_TAC >> simp [rename_char_aux] >> EVAL_TAC;

Theorem rename_nat_pins:
  (CL_ConstantInfo_toConstantVal (CL_pinnedInfo CL_natName)).levelParams = [] /\
  (CL_ConstantInfo_toConstantVal (CL_pinnedInfo CL_natZeroName)).levelParams = [] /\
  (CL_ConstantInfo_toConstantVal (CL_pinnedInfo CL_natSuccName)).levelParams = []
Proof
  rename_eval
QED

Theorem rename_nat_heads:
  CL_Verify_RenEnv env env' /\ m' CL_natName = m CL_natName /\
  m' CL_natZeroName = m CL_natZeroName /\ m' CL_natSuccName = m CL_natSuccName /\
  CL_Model_NatHeads L env m phi ==> CL_Model_NatHeads L env' m' phi
Proof
  strip_tac >> drule_then assume_tac CL_Verify_RenEnv_natLit >>
  fs [CL_Model_NatHeads_def]
QED

Theorem rename_nat_ops:
  CL_Verify_RenEnv env env' /\ m' CL_natName = m CL_natName /\
  (!d e. CL_Verify_denote m' env' phi d e = CL_Verify_denote m env phi d e) /\
  CL_Model_NatOps L env m phi ==> CL_Model_NatOps L env' m' phi
Proof
  simp [CL_Model_NatOps_def] >> strip_tac >> gen_tac >> disch_tac >> gen_tac >> disch_tac >>
  sg `MEM c (CL_natOpNames ++ CL_natDivModNames)` >- simp [] >>
  sg `CL_Env_findQ env' c = CL_Env_findQ env c` >-
    metis_tac [CL_Model_natOpNames_nonres,CL_Verify_RenEnv_find_nonres] >>
  sg `CL_Env_findQ env c = SOME ci` >- metis_tac [] >>
  qpat_x_assum `!c. MEM c CL_natOpNames ==> _`
    (fn h => qpat_assum `MEM c CL_natOpNames` (fn hm =>
      qpat_assum `CL_Env_findQ env c = SOME ci` (fn hf =>
        strip_assume_tac (MP (Q.SPEC `ci` (MP (Q.SPEC `c` h) hm)) hf)))) >>
  sg `CL_natOpGuard env' c` >-
    (drule_then (qspec_then `c` mp_tac) CL_Model_natOpGuard_ren >> simp []) >>
  sg `EVERY (CL_natOpPinnedOk env') (CL_natOpDeps c)` >-
    (drule_then (qspec_then `c` mp_tac) CL_Model_natOpDepsOk_ren >> simp []) >>
  simp []
QED

Theorem rename_divmod:
  CL_SetTheory L /\ CL_Verify_RenEnv env env' /\ m' CL_natName = m CL_natName /\
  (!n. (CL_ConstantInfo_toConstantVal (CL_pinnedInfo n)).levelParams = [] ==> m' n = m n) /\
  CL_Model_DivMod L env m phi ==> CL_Model_DivMod L env' m' phi
Proof
  simp [CL_Model_DivMod_def] >> strip_tac >> gen_tac >> disch_tac >> gen_tac >> disch_tac >>
  sg `MEM c (CL_natOpNames ++ CL_natDivModNames)` >- simp [] >>
  sg `CL_Env_findQ env' c = CL_Env_findQ env c` >-
    metis_tac [CL_Model_natOpNames_nonres,CL_Verify_RenEnv_find_nonres] >>
  sg `CL_Env_findQ env c = SOME ci` >- metis_tac [] >>
  qpat_x_assum `!c. MEM c CL_natDivModNames ==> _`
    (fn h => qpat_assum `MEM c CL_natDivModNames` (fn hm =>
      qpat_assum `CL_Env_findQ env c = SOME ci` (fn hf =>
        strip_assume_tac (MP (Q.SPEC `ci` (MP (Q.SPEC `c` h) hm)) hf)))) >>
  sg `CL_natOpGuard env' c` >-
    (drule_then (qspec_then `c` mp_tac) CL_Model_natOpGuard_ren >> simp []) >>
  sg `EVERY (CL_natOpPinnedOk env') (CL_natOpDeps c)` >-
    (drule_then (qspec_then `c` mp_tac) CL_Model_natOpDepsOk_ren >> simp []) >>
  simp [] >> rpt gen_tac >> rpt disch_tac >>
  sg `!n. MEM n (CL_Model_dmValNames c) ==> m' n = m n` >-
    metis_tac [CL_Model_dmValNames_noLps] >>
  (fn (g as (asl,w)) =>
    let
      val [l,new,c,x,y] = snd (strip_comb w)
      val rho = List.nth (snd (strip_comb (snd (dest_abs new))), 1)
      val old = valOf (List.find (fn t => is_forall t andalso has_c "CL_Semantics_DivModClausesV" t) asl)
      val law = SPECL [rho,x,y] (ASSUME old)
      fun discharge th = MP th (ASSUME (valOf (List.find (aconv (fst (dest_imp (concl th)))) asl)))
      val h = discharge (discharge law)
      val oldval = List.nth (snd (strip_comb (concl h)), 1)
      val ren = BETA_RULE (SPECL [new,oldval,c,x,y]
        (MATCH_MP CL_Model_divModClausesV_congr
          (ASSUME (valOf (List.find (fn t => has_c "CL_SetTheory" t) asl)))))
    in
      (mp_tac (discharge ren) >> simp [h] >> rpt strip_tac >> simp []) g
    end)
QED

Theorem rename_eq_law:
  CL_Model_EnvModel L env m /\ CL_Verify_RenEnv env env' /\ CL_Model_EqLaw L env m ==>
  CL_Model_EqLaw L env' (CL_Model_renAcval m env env')
Proof
  simp [CL_Model_EqLaw_def, CL_Model_renAcval_def] >>
  strip_tac >> rpt gen_tac >> disch_tac >> disch_tac >> gen_tac >>
  rename1 `(CL_ConstantInfo_toConstantVal ci).levelParams = [p']` >>
  sg `?c. CL_Env_findQ env CL_eqName = SOME c` >-
    metis_tac [CL_Verify_RenEnv_find, optionTheory.NOT_NONE_SOME] >>
  sg `MEM CL_eqName CL_reservedBasisNames` >- rename_eval >>
  sg `CL_Verify_PinCopy c (CL_pinnedInfo CL_eqName)` >- metis_tac [rename_pinned] >>
  sg `LENGTH (CL_ConstantInfo_toConstantVal c).levelParams = 1` >-
    (sg `LENGTH (CL_ConstantInfo_toConstantVal (CL_pinnedInfo CL_eqName)).levelParams = 1` >- rename_eval >>
     fs [CL_Verify_PinCopy_def]) >>
  sg `?p. (CL_ConstantInfo_toConstantVal c).levelParams = [p]` >-
    (Cases_on `(CL_ConstantInfo_toConstantVal c).levelParams` >> fs [] >> Cases_on `t` >> fs []) >>
  sg `CL_Model_renTr env env' CL_eqName psi p = psi p'` >-
    (qspecl_then [`env`,`env'`,`CL_eqName`,`c`,`ci`] mp_tac CL_Model_renTr_pair >>
     simp [CL_Level_substFn_def, CL_Level_eval_def]) >>
  qpat_x_assum `!ci p. CL_Env_findQ env CL_eqName = SOME ci ==> _`
    (qspecl_then [`c`,`p`] mp_tac) >>
  simp [] >> disch_then (qspec_then `CL_Model_renTr env env' CL_eqName psi` mp_tac) >> simp []
QED

Theorem rename_reduce_pins:
  !c. MEM c CL_reduceOpNames ==>
    ~MEM c CL_reservedBasisNames /\
    (CL_ConstantInfo_toConstantVal (CL_pinnedInfo (CL_reduceElemName c))).levelParams = []
Proof
  gen_tac >> simp_tac bool_ss [CL_reduceOpNames_def,listTheory.MEM] >>
  disch_then (DISJ_CASES_THEN SUBST_ALL_TAC) >> rename_eval
QED

Theorem rename_reduce_ops:
  CL_Verify_RenEnv env env' /\
  (!n. ~MEM n CL_reservedBasisNames ==> m' n = m n) /\
  (!n. (CL_ConstantInfo_toConstantVal (CL_pinnedInfo n)).levelParams = [] ==> m' n = m n) /\
  CL_Model_ReduceOps L env m ==> CL_Model_ReduceOps L env' m'
Proof
  strip_tac >> simp [CL_Model_ReduceOps_def] >>
  gen_tac >> disch_tac >> gen_tac >> disch_tac >> disch_tac >>
  qpat_assum `MEM c CL_reduceOpNames` (strip_assume_tac o MATCH_MP rename_reduce_pins) >>
  sg `m' c = m c /\ m' (CL_reduceElemName c) = m (CL_reduceElemName c)` >- metis_tac [] >>
  sg `CL_Env_findQ env c = SOME (CL_ConstantInfo_axiomInfo cv)` >-
    metis_tac [CL_Verify_RenEnv_find_nonres] >>
  qpat_x_assum `CL_Model_ReduceOps L env m` (fn old =>
    qpat_assum `MEM c CL_reduceOpNames` (fn hm =>
      qpat_assum `CL_Env_findQ env c = SOME (CL_ConstantInfo_axiomInfo cv)` (fn hf =>
        qpat_assum `CL_ConstantVal_matchesPin cv (CL_reduceOpCvA c)` (fn hp =>
          let val h = REWRITE_RULE [CL_Model_ReduceOps_def] old
          in strip_assume_tac (MP (MP (Q.SPEC `cv` (MP (Q.SPEC `c` h) hm)) hf) hp) end)))) >>
  drule_then (qspec_then `CL_reduceElemName c` assume_tac) CL_Verify_RenEnv_isSome >>
  simp []
QED

Theorem rename_rec_rules:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  CL_Model_EnvModel L env' (CL_Model_renAcval m env env') /\ CL_Verify_RenEnv env env' /\
  (!d e. CL_Verify_denote (CL_Model_renAcval m env env') env' phi d e = CL_Verify_denote m env phi d e) /\
  (!n ci. CL_Env_findQ env' n = SOME ci ==> MEM n CL_reservedBasisNames ==> CL_Verify_PinLinked env' n ci) /\
  (!n cv mI rP isK rules.
      CL_Env_findQ env' n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
      ~MEM n CL_reservedBasisNames \/ ~isK ==>
      !r. MEM r rules ==> CL_Env_findQ env' r.ctor = CL_Env_findQ env r.ctor /\
        !cvj a b iT. CL_Env_findQ env r.ctor = SOME (CL_ConstantInfo_ctorInfo cvj a b iT) ==>
                    CL_Model_ctorTypeFamily (CL_Env_findQ env') cvj = CL_Model_ctorTypeFamily (CL_Env_findQ env) cvj) /\
  CL_Model_RecRules L env m phi ==>
  CL_Model_RecRules L env' (CL_Model_renAcval m env env') phi
Proof
  simp [CL_Model_RecRules_def] >> rpt strip_tac >>
  drule_all_then (qx_choosel_then [`cv0`,`rules0`] strip_assume_tac) rename_rec_pair
  >- (qpat_x_assum `cv0 = cv` SUBST_ALL_TAC >> qpat_x_assum `rules0 = rules` SUBST_ALL_TAC >>
      sg `CL_Model_RecRuleLaw L env m phi n cv mI rP isK rl` >-
        (qpat_x_assum `!n cv mI rP isK rules. CL_Env_findQ env n = SOME _ ==> _` (qspecl_then [`n`,`cv`,`mI`,`rP`,`isK`,`rules`] mp_tac) >> simp []) >>
      drule_then (qspecl_then [`env`,`env'`,`m`] mp_tac) CL_Model_recRuleLaw_ren >>
      disch_then (drule_then (qspec_then `CL_Model_renAcval m env env'` mp_tac)) >>
      disch_then (qspecl_then [`phi`,`n`,`cv`,`cv`,`mI`,`rP`,`isK`,`rl`,`rl`] mp_tac) >>
      simp [CL_Model_RuleRen_def] >> disch_then irule >>
      `CL_Env_findQ env' n = CL_Env_findQ env n` by simp [] >>
      `CL_Env_findQ env' rl.ctor = CL_Env_findQ env rl.ctor /\
       !cvj a b iT. CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj a b iT) ==>
         CL_Model_ctorTypeFamily (CL_Env_findQ env') cvj = CL_Model_ctorTypeFamily (CL_Env_findQ env) cvj` by
        (qpat_x_assum `!n cv mI rP isK rules. CL_Env_findQ env' n = _ ==> _` (qspecl_then [`n`,`cv`,`mI`,`rP`,`isK`,`rules`] mp_tac) >>
         simp [] >> disch_then (qspec_then `rl` mp_tac) >> simp []) >>
      simp [CL_Model_renAcval_same] >> rpt strip_tac >>
      first_x_assum drule >>
      drule_then (qspecl_then [`m`,`CL_Model_renAcval m env env'`,`env`,`env'`,`phi`,`cvj'`,`us`] mp_tac) CL_Model_famNZ_of_ctorFamily >>
      strip_tac >> strip_tac >> metis_tac []) >>
  qpat_x_assum `!rl'. MEM rl' rules ==> ?rl. _` (drule_then (qx_choose_then `rl0` (MAP_EVERY assume_tac o CONJUNCTS))) >>
  sg `CL_Model_RecRuleLaw L env m phi n cv0 mI rP isK rl0` >-
    (qpat_x_assum `!n cv mI rP isK rules. CL_Env_findQ env n = SOME _ ==> _` (qspecl_then [`n`,`cv0`,`mI`,`rP`,`isK`,`rules0`] mp_tac) >> simp []) >>
  drule_then (qspecl_then [`env`,`env'`,`m`] mp_tac) CL_Model_recRuleLaw_ren >>
  disch_then (drule_then (qspec_then `CL_Model_renAcval m env env'` mp_tac)) >>
  disch_then (qspecl_then [`phi`,`n`,`cv0`,`cv`,`mI`,`rP`,`isK`,`rl0`,`rl`] mp_tac) >>
  simp [CL_Model_RuleRen_def] >> disch_then irule >>
  `CL_ConstantInfo_name (CL_ConstantInfo_recInfo cv0 mI rP isK rules0) = n` by
     metis_tac [CL_Env_findQ_name] >>
  `CL_Verify_ConstRen (CL_ConstantInfo_recInfo cv0 mI rP isK rules0)
                     (CL_ConstantInfo_recInfo cv mI rP isK rules)` by
     simp [CL_Verify_ConstRen_def] >>
  `ALL_DISTINCT cv.levelParams` by metis_tac [CL_Verify_PinCopy_def, CL_ConstantInfo_toConstantVal_def] >>
  `LENGTH cv.levelParams = LENGTH cv0.levelParams` by
    (drule CL_Verify_ConstRen_len >> simp [CL_ConstantInfo_toConstantVal_def]) >>
  `!us. LENGTH us = LENGTH cv0.levelParams ==>
        CL_Expr_instantiateLevelParams cv.levelParams us cv.type =
        CL_Expr_instantiateLevelParams cv0.levelParams us cv0.type` by
    (drule CL_Verify_ConstRen_inst >> simp [CL_ConstantInfo_toConstantVal_def]) >>
  `CL_Expr_allLevelParamsDefined cv0.levelParams rl0.rhs` by metis_tac [rename_rule_rhs_defined] >>
  `!n ci. CL_Env_findQ env n = SOME ci ==> !psi1 psi2.
     (!p. MEM p (CL_ConstantInfo_toConstantVal ci).levelParams ==> psi1 p = psi2 p) ==>
     m n psi1 = m n psi2` by fs [CL_Model_EnvModel_def] >>
  `!us. LENGTH us = LENGTH cv0.levelParams ==>
         CL_Model_renAcval m env env' n (CL_Level_substFn phi cv.levelParams us) =
         m n (CL_Level_substFn phi cv0.levelParams us)` by
    (drule CL_Model_renAcval_inst >>
     disch_then (qspecl_then [`env'`,`n`, `CL_ConstantInfo_recInfo cv0 mI rP isK rules0`,
                              `CL_ConstantInfo_recInfo cv mI rP isK rules`] mp_tac) >>
     simp [CL_ConstantInfo_toConstantVal_def,CL_Verify_ConstRen_lpsCopy]) >>
  simp [] >> rpt conj_tac >>
  FIRST [on_goal has_ex ALL_TAC, on_goal (fn w => has_c "CL_RecRuleFire_plain" w orelse has_c "CL_RecRuleFire_nested" w) (qpat_x_assum `_ \/ _` strip_assume_tac >> gvs [CL_RecRuleFire_distinct]), (rpt strip_tac >>
      irule (Q.SPECL [`(cv0:CL_ConstantVal).levelParams`,`(cv:CL_ConstantVal).levelParams`,`us`] CL_Verify_inst_ren) >>
      rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, DECIDE_TAC])] >>
    rpt strip_tac  >>
  `?cj. CL_Env_findQ env rl0.ctor = SOME cj /\
        CL_Verify_ConstRen cj (CL_ConstantInfo_ctorInfo cvj' cnP cnF iT)` by
    metis_tac [CL_Verify_RenEnv_find,optionTheory.NOT_NONE_SOME,optionTheory.SOME_11]  >>
  `?cvj. cj = CL_ConstantInfo_ctorInfo cvj cnP cnF iT` by
    metis_tac [CL_Verify_ConstRen_symm,CL_Verify_ConstRen_ctor]  >>
  qpat_x_assum `cj = _` SUBST_ALL_TAC  >>
  qexists_tac `cvj` >> simp []  >>
  `LENGTH cvj'.levelParams = LENGTH cvj.levelParams` by
    (drule CL_Verify_ConstRen_len >> simp [CL_ConstantInfo_toConstantVal_def])  >>
  `!usj. LENGTH usj = LENGTH cvj.levelParams ==>
         CL_Expr_instantiateLevelParams cvj'.levelParams usj cvj'.type =
         CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type` by
    (drule CL_Verify_ConstRen_inst >> simp [CL_ConstantInfo_toConstantVal_def])  >>
  `!usj. LENGTH usj = LENGTH cvj.levelParams ==>
         CL_Model_renAcval m env env' rl0.ctor (CL_Level_substFn phi cvj'.levelParams usj) =
         m rl0.ctor (CL_Level_substFn phi cvj.levelParams usj)` by
    (drule CL_Model_renAcval_inst >>
     disch_then (qspecl_then [`env'`,`rl0.ctor`, `CL_ConstantInfo_ctorInfo cvj cnP cnF iT`,
                              `CL_ConstantInfo_ctorInfo cvj' cnP cnF iT`] mp_tac) >>
     simp [CL_ConstantInfo_toConstantVal_def,CL_Verify_ConstRen_lpsCopy])  >>
  simp [] >>
  conj_tac >- (mp_tac (Q.INST [`cv`|->`cvj`,`cv'`|->`cvj'`,`a`|->`cnP`,`b`|->`cnF`,`k`|->`cnP + (rl0:CL_RecRule).nfields`] rename_ctor_shape) >>
      disch_then (fn th => first_assum (fn h => ACCEPT_TAC (MP th h)))) >>
  conj_tac >- (rpt strip_tac >>
      sg `CL_Verify_PinLinked env n (CL_ConstantInfo_recInfo cv0 mI rP isK rules0)` >-
        (mp_tac (Q.SPECL [`L`,`env`,`m`,`n`,`CL_ConstantInfo_recInfo cv0 mI rP isK rules0`] rename_pinned) >>
         impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac) >>
      sg `CL_Verify_PinLinked env' n (CL_ConstantInfo_recInfo cv mI rP isK rules)` >-
        (first_x_assum (qspecl_then [`n`,`CL_ConstantInfo_recInfo cv mI rP isK rules`]
           (fn th => first_assum (fn h8 => first_assum (fn h11 => ACCEPT_TAC (MP (MP th h8) h11)))))) >>
      qpat_x_assum `_ \/ _` strip_assume_tac >>
      mp_tac (Q.INST [`cv`|->`cv0`,`cv'`|->`cv`,`rules`|->`rules0`,`rules'`|->`rules`,`rl`|->`rl0`,`rl'`|->`rl`] rename_rule_comparands) >>
      disch_then irule >> rpt conj_tac >>
      FIRST [first_assum ACCEPT_TAC, DECIDE_TAC,
             (DISJ1_TAC >> conj_tac >> first_assum ACCEPT_TAC),
             (DISJ2_TAC >> qexists_tac `ls` >> rpt conj_tac >> first_assum ACCEPT_TAC)]) >>
  conj_tac >- (rpt strip_tac >>
      Cases_on `cvj' = cvj` >- simp [] >>
      sg `CL_ConstantInfo_name (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) = rl0.ctor` >-
        (mp_tac (Q.SPECL [`env`,`(rl0:CL_RecRule).ctor`,`CL_ConstantInfo_ctorInfo cvj cnP cnF iT`] CL_Env_findQ_name) >>
         disch_then (fn th => first_assum (fn h => ACCEPT_TAC (MP th h)))) >>
      sg `CL_Verify_PinCopy (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) (CL_pinnedInfo rl0.ctor)` >-
        (fs [CL_Verify_ConstRen_def] >> gvs []) >>
      sg `LENGTH (FST (CL_recFireComparands rl0 cnP cv0.levelParams us cvj.levelParams [] rP)) =
          LENGTH cvj.levelParams` >-
        (qpat_x_assum `_ \/ _` strip_assume_tac >>
         fs [CL_recFireComparands_def] >>
         fs [CL_Verify_PinCopy_def,CL_ConstantInfo_toConstantVal_def]) >>
      qspecl_then [`cvj`,`cnP`,`cnF`,`iT`,`cvj'`,`a`,`FST (CL_recFireComparands rl0 cnP cv0.levelParams us cvj.levelParams [] rP)`,`phi`] mp_tac rename_ctor_pos2 >>
      disch_then irule >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  strip_tac >> gen_tac >>
      sg `CL_Env_findQ env' rl.ctor = CL_Env_findQ env rl.ctor /\
          (!cvj a b iT. CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj a b iT) ==>
             CL_Model_ctorTypeFamily (CL_Env_findQ env') cvj = CL_Model_ctorTypeFamily (CL_Env_findQ env) cvj)` >-
        (qpat_x_assum `!n cv mI rP isK rules. CL_Env_findQ env' n = _ ==> _`
           (qspecl_then [`n`,`cv`,`mI`,`rP`,`isK`,`rules`] mp_tac) >>
         simp [] >> disch_then (qspec_then `rl` mp_tac) >> simp []) >>
      pop_assum strip_assume_tac >>
      sg `cvj' = cvj` >- (fs [] >> gvs []) >>
      pop_assum SUBST_ALL_TAC >>
      sg `CL_Model_ctorTypeFamily (CL_Env_findQ env') cvj = CL_Model_ctorTypeFamily (CL_Env_findQ env) cvj` >-
        (qpat_x_assum `!cvj a b iT. CL_Env_findQ env rl.ctor = _ ==> _`
          (qspecl_then [`cvj`,`cnP`,`cnF`,`iT`] mp_tac) >> simp []) >>
      qpat_assum `CL_SetTheory L` (fn h =>
        qspecl_then [`m`,`CL_Model_renAcval m env env'`,`env`,`env'`,`phi`,`cvj`,`us`]
          mp_tac (MATCH_MP CL_Model_famNZ_of_ctorFamily h)) >>
      simp []
QED

Theorem rename_tower:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  CL_Model_EnvModel L env' m' /\ CL_Verify_RenEnv env env' /\
  (!n. ~MEM n CL_reservedBasisNames ==> m' n = m n) /\
  (!d e. CL_Verify_denote m' env' phi d e = CL_Verify_denote m env phi d e) /\
  CL_Model_TowerOk L env m phi ==>
  CL_Model_TowerOk L env' m' phi
Proof
  simp [CL_Model_TowerOk_def] >> strip_tac >> conj_tac
  >- (rpt strip_tac >>
      sg `CL_Env_findTableQ env TT = SOME tbl` >- metis_tac [CL_Verify_RenEnv_findTable] >>
      sg `CL_TableHead env tbl` >- metis_tac [CL_Model_EnvModel_def,CL_ProjOkT_def] >>
      sg `~MEM TT CL_reservedBasisNames /\ ~MEM tbl.ctor CL_reservedBasisNames` >-
        metis_tac [CL_Env_findTableQ_mem,CL_TableHead_def] >>
      sg `CL_Env_findQ env' TT = CL_Env_findQ env TT /\
       CL_Env_findQ env' tbl.ctor = CL_Env_findQ env tbl.ctor` >-
        metis_tac [CL_Verify_RenEnv_find_nonres] >>
      sg `m' TT = m TT /\ m' tbl.ctor = m tbl.ctor` >- metis_tac [] >>
      qpat_x_assum `!TT tbl. CL_Env_findTableQ env TT = SOME tbl ==> _`
        (drule_then mp_tac) >>
      simp [CL_Model_TowerTableLaw_def,CL_Model_TowerEtaLaw_def] >>
      strip_tac >> simp [] >> rpt strip_tac >>
      (fn (g as (_,w)) => if has_c "CL_Model_EtaCoherent" w then
        (irule CL_Model_EtaCoherent_transport >> simp [] >>
         qexistsl_tac [`env`,`\rho ts x. ts ++ MAP (\j. CL_SetTheory_Tower_projS L (j + 1) x) (COUNT_LIST tbl.numFields)`,`m`] >>
         simp [] >> metis_tac []) g else metis_tac [] g)) >>
  rpt strip_tac >>
  sg `CL_Env_findProjQ env TT i = SOME entry` >- metis_tac [CL_Verify_RenEnv_findProj] >>
  sg `CL_TowerHead env entry` >- metis_tac [CL_Model_EnvModel_def,CL_ProjOkT_towerHead] >>
  sg `~MEM entry.structName CL_reservedBasisNames /\ ~MEM entry.ctor CL_reservedBasisNames` >-
    fs [CL_TowerHead_def] >>
  sg `CL_Env_findQ env' entry.structName = CL_Env_findQ env entry.structName /\
   CL_Env_findQ env' entry.ctor = CL_Env_findQ env entry.ctor` >-
    metis_tac [CL_Verify_RenEnv_find_nonres] >>
  qpat_x_assum `!TT i entry. CL_Env_findProjQ env TT i = SOME entry ==> _`
    (drule_then mp_tac) >>
  simp [CL_Model_TowerEntryLaw_def] >> strip_tac >>
  sg `CL_Env_findQ env' TT = CL_Env_findQ env TT /\ m' TT = m TT /\ m' entry.ctor = m entry.ctor` >-
    metis_tac [] >>
  simp [] >> gen_tac >> disch_tac >>
  qpat_x_assum `!us. LENGTH us = LENGTH entry.levelParams ==> _` (drule_then strip_assume_tac) >>
  qexists_tac `Ta` >> simp [] >> rpt gen_tac >> rpt disch_tac >>
  sg `CL_Model_TowerGuardAt L env' m' phi entry us cvC ==>
       CL_Model_TowerGuardAt L env m phi entry us cvC` >-
    (qpat_assum `CL_SetTheory L` (fn hs =>
       qpat_assum `CL_Model_EnvModel L env m` (fn h =>
         qpat_assum `CL_Model_EnvModel L env' m'` (fn h' =>
           let val a = Q.SPECL [`env`,`env'`,`m`] (MATCH_MP CL_Model_TowerGuardAt_mono hs)
           in qspecl_then [`phi`,`entry`,`us`,`cvC`] mp_tac
                (MP (Q.SPEC `m'` (MP a h)) h') end))) >> simp []) >>
  metis_tac []
QED

(* Lean: ConLeche.Model.EnvModelM.renameCore  Model_BasisRename.lean:764 *)
Theorem CL_Model_EnvModelM_renameCore:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env':CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_Verify_RenEnv env env' ==>
       CL_EnvWF env' ==>
       (!(c':CL_ConstantInfo).
          MEM c' env'.consts ==>
          (?(c:CL_ConstantInfo).
             MEM c env.consts /\
             (c' = c /\
              CL_Env_findQ env' (CL_ConstantInfo_name c) = CL_Env_findQ env (CL_ConstantInfo_name c) \/
              CL_Env_findQ env (CL_ConstantInfo_name c) = SOME c /\
              CL_Env_findQ env' (CL_ConstantInfo_name c) = SOME c' /\
              MEM (CL_ConstantInfo_name c) CL_reservedBasisNames /\
              CL_Verify_PinCopy c (CL_pinnedInfo (CL_ConstantInfo_name c)) /\
              CL_Verify_PinCopy c' (CL_pinnedInfo (CL_ConstantInfo_name c))))) ==>
       (!(n:CL_Name) (ci:CL_ConstantInfo).
          CL_Env_findQ env' n = SOME ci ==> MEM n CL_reservedBasisNames ==> CL_Verify_PinLinked env' n ci) ==>
       (!(n:CL_Name) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
          CL_Env_findQ env' n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
          ~MEM n CL_reservedBasisNames \/ ~isK ==>
          (!(r:CL_RecRule).
             MEM r rules ==>
             CL_Env_findQ env' r.ctor = CL_Env_findQ env r.ctor /\
             (!(cvj:CL_ConstantVal) (a:num) (b:num) (iT:CL_Name).
                CL_Env_findQ env r.ctor = SOME (CL_ConstantInfo_ctorInfo cvj a b iT) ==>
                CL_Model_ctorTypeFamily (CL_Env_findQ env') cvj =
                  CL_Model_ctorTypeFamily (CL_Env_findQ env) cvj))) ==>
       (!(blocks:'V CL_Model_LfpDatum list).
          (!(D:'V CL_Model_LfpDatum).
             MEM D blocks ==>
             CL_Model_LfpClause L (CL_Model_renAcval (FST mp) env env') D /\
             CL_Model_LfpStored L env' D /\
             CL_Model_LfpReads L (CL_Model_renAcval (FST mp) env env') env' D /\
             CL_Model_LfpCtorReads L (CL_Model_renAcval (FST mp) env env') env' D /\
             CL_Model_LfpCaps L env' D) ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L env' (FST mp') /\ CL_Model_EnvModelM L env' (FST mp') (SND mp')) /\
             FST mp' = CL_Model_renAcval (FST mp) env env' /\
             SND mp' = blocks)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt disch_tac >> gen_tac >> disch_tac >>
  qabbrev_tac `m = FST mp` >> qabbrev_tac `m' = CL_Model_renAcval m env env'` >>
  `CL_Model_EnvModel L env' m'` by
    (unabbrev_all_tac >> irule rename_base_model >> metis_tac []) >>
  qexists_tac `(m',blocks)` >> simp [] >>
  `!phi d e. CL_Verify_denote m' env' phi d e = CL_Verify_denote m env phi d e` by
    (qunabbrev_tac `m'` >> irule CL_Model_denote_ren >>
     simp [CL_Verify_RenEnv_copy] >> fs [CL_Model_EnvModel_def]) >>
  `!n. CL_Env_findQ env' n = CL_Env_findQ env n ==> m' n = m n` by
    simp [Abbr `m'`, CL_Model_renAcval_same] >>
  `!n. ~MEM n CL_reservedBasisNames ==> m' n = m n` by
    metis_tac [CL_Verify_RenEnv_find_nonres] >>
  `!n. (CL_ConstantInfo_toConstantVal (CL_pinnedInfo n)).levelParams = [] ==>
       m' n = m n` by metis_tac [CL_Verify_RenEnv_find_noLps] >>
  `!c'. MEM c' env'.consts ==> ?c tr. MEM c env.consts /\
          (!psi. CL_Verify_denote m' env' psi 0 (CL_ConstantInfo_toConstantVal c').type =
                 CL_Verify_denote m env (tr psi) 0 (CL_ConstantInfo_toConstantVal c).type) /\
          (!psi. m' (CL_ConstantInfo_name c') psi = m (CL_ConstantInfo_name c) (tr psi))` by
    (rpt strip_tac >>
     qpat_x_assum `!c'. MEM c' env'.consts ==> ?c. _`
       (drule_then (qx_choose_then `old` (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
     qexists_tac `old` >> qpat_assum `MEM old env.consts` (fn th => simp_tac bool_ss [th]) >>
     qunabbrev_tac `m'` >>
     qspecl_then [`L`,`env`,`env'`,`m`,`old`,`c'`] mp_tac rename_const_reads >>
     simp []) >>
  qpat_x_assum `CL_Model_EnvModelM L env m _` mp_tac >>
  simp [CL_Model_EnvModelM_def] >> strip_tac >>
  rpt conj_tac
  >- (rpt strip_tac >> qpat_assum `!c'. MEM c' env'.consts ==> ?c tr. _`
        (drule_then strip_assume_tac) >> simp [] >> metis_tac [])
  >- (rpt strip_tac >> qpat_assum `!c'. MEM c' env'.consts ==> ?c tr. _`
        (drule_then strip_assume_tac) >> metis_tac [])
  >- (rpt strip_tac >> qpat_assum `!c'. MEM c' env'.consts ==> ?c tr. _`
        (drule_then strip_assume_tac) >> metis_tac [])
  >- (irule rename_defn_reads >> qexistsl_tac [`env`,`m`] >> simp [])
  >- (gen_tac >> irule rename_nat_heads >> qexistsl_tac [`env`,`m`] >>
      simp [] >> metis_tac [rename_nat_pins])
  >- (gen_tac >> irule rename_nat_ops >> qexistsl_tac [`env`,`m`] >>
      simp [] >> metis_tac [rename_nat_pins])
  >- (gen_tac >> irule rename_divmod >> simp [] >> qexistsl_tac [`env`,`m`] >>
      simp [] >> metis_tac [rename_nat_pins])
  >- (qunabbrev_tac `m'` >> irule rename_eq_law >> simp [])
  >- (gen_tac >> qunabbrev_tac `m'` >> irule rename_rec_rules >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp [] >> rpt strip_tac >> metis_tac [])
  >- (irule rename_reduce_ops >> qexistsl_tac [`env`,`m`] >> simp [])
  >- (gen_tac >> irule rename_tower >> simp [] >> qexistsl_tac [`env`,`m`] >> simp [])
QED
