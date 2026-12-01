Theory CL3_Model_Inductives_ContSubst_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Level
  CLT_Kernel_Name CLT_Kernel_Expr CLT_Verify_Shift CLT_Term_Syntax CL_Verify_Shift_1 CL_Model_Reading_Levels_2
  CLT_Kernel_ExprOps CLT_Semantics_Tower_TowerKit CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_Verify_Level CLT_Verify_Denote CL_Semantics_Interp_1 CLT_SetTheory_Derive_Pt CLT_Semantics_Interp
  CL3_Verify_Inductives_ReplaceApps_1 CL3_Verify_Inductives_ReplaceApps_2 CL3_Verify_Inductives_ReplaceApps_3
  CL3_Verify_Inductives_ReplaceApps_4 CL3_Verify_SubstFvars_1 CL3_Verify_SubstFvars_2 CL3_Verify_SubstFvars_3
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Reading_SubstFvars_1 CL3_Semantics_SubstAV_1
  CL3_Semantics_SubstAV_2 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.map_param_subst  Model_Inductives_ContSubst.lean:47 *)
Theorem CL_Model_map_param_subst:
  !(lps:CL_Name list) (us:CL_Level list).
    ALL_DISTINCT lps ==>
    LENGTH us = LENGTH lps ==>
    MAP (CL_Level_subst lps us) (MAP CL_Level_param lps) = us
Proof
  Induct_on `lps` >> Cases_on `us` >> simp [] >>
  rpt strip_tac >>
  simp [CL_Level_subst_def, CL_Level_subst_go_def] >>
  rename1 `MAP (CL_Level_subst (k :: ks) (v :: vs)) (MAP CL_Level_param ks) = _` >>
  `MAP (CL_Level_subst ks vs) (MAP CL_Level_param ks) = vs` by metis_tac [] >>
  `MAP (CL_Level_subst (k :: ks) (v :: vs)) (MAP CL_Level_param ks) =
   MAP (CL_Level_subst ks vs) (MAP CL_Level_param ks)` suffices_by simp [] >>
  PURE_REWRITE_TAC [MAP_MAP_o, o_DEF] >> irule MAP_CONG >> simp [] >>
  rpt strip_tac >> rename1 `MEM y ks` >> `k <> y` by metis_tac [] >>
  simp [CL_Level_subst_def, CL_Level_subst_go_def]
QED

(* Lean: ConLeche.Model.fvarsBelow_instantiateLevelParams  Model_Inductives_ContSubst.lean:69 *)
Theorem CL_Model_fvarsBelow_instantiateLevelParams:
  !(ks:CL_Name list) (us:CL_Level list) (d:num) (e:CL_Expr).
    CL_Expr_fvarsBelow d e ==> CL_Expr_fvarsBelow d (CL_Expr_instantiateLevelParams ks us e)
Proof
  Induct_on `e` >> simp [CL_Expr_fvarsBelow_def, CL_Expr_instantiateLevelParams_def]
QED

(* Lean: ConLeche.Model.frameCrest_read  Model_Inductives_ContSubst.lean:74 *)
Theorem CL_Model_frameCrest_read:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (names:CL_Name list) (gnames:CL_Name list) (lps:CL_Name list) (n:num) (us:CL_Level list) (ds:CL_Expr list) (holes:CL_Expr list) (D':num) (s:num -> CL_Expr) (x:num -> CL_Term_Term).
          ALL_DISTINCT lps ==>
          LENGTH us = LENGTH lps ==>
          LENGTH ds = n ==>
          (!(c:CL_Name). MEM c gnames <=> MEM c names) ==>
          (!(i:num). i < n ==> s i = CL_List_getD ds i CL_instInhabitedExpr) ==>
          (!(mm:num).
             mm < LENGTH names ==>
             s (n + mm) =
               CL_List_getD holes (CL_List_idxOf (CL_List_getD names mm CL_Name_anonymous) gnames)
                 CL_instInhabitedExpr) ==>
          LENGTH gnames <= LENGTH holes ==>
          (!(i:num).
             i < n + LENGTH names ==>
             CL_Expr_WScoped D' (s i) /\
             CL_Expr_looseBVarsBounded 0 (s i) /\
             CL_Verify_denote m env phi D' (s i) = SOME (x i)) ==>
          (!(e:CL_Expr) (A:CL_Expr).
             ~CL_Expr_hasFvar e ==>
             ~CL_Expr_nestOcc names 0 0 A ==>
             CL_nestCanonCrest names (MAP CL_Level_param lps) n e = SOME A ==>
             (!(ab:CL_Term_Term list) (res:CL_Term_Term).
                CL_Verify_denote m env (CL_Level_substFn phi lps us) (n + LENGTH names) A =
                  SOME (CL_Semantics_mkPisAV ab res) ==>
                (?(crest:CL_Expr).
                   CL_nestCrest gnames us ds holes (CL_Expr_instantiateLevelParams lps us e) = SOME crest /\
                   CL_Verify_denote m env phi D' crest =
                     SOME
                       (CL_Semantics_mkPisAV
                          (CL_Term_Term_substTele (CL_Model_substTau (n + LENGTH names) D' x) 0 ab)
                          (CL_Term_Term_substAV (CL_Model_substTau (n + LENGTH names) D' x) res (LENGTH ab))))))))
Proof
  rpt strip_tac >>
  qexists_tac `CL_Expr_substFvars (n + LENGTH names) D' s
                        (CL_Expr_instantiateLevelParams lps us A)` >>
  conj_tac
  >- (qspecl_then [`names`, `gnames`, `lps`, `n`, `us`, `ds`, `holes`,
                   `n + LENGTH names`, `D'`, `s`] mp_tac CL_Expr_frameCrest_eq >>
      impl_tac >- REFL_TAC >>
      impl_tac >- (irule CL_Model_map_param_subst >> simp []) >>
      rpt (impl_tac >- first_assum ACCEPT_TAC) >>
      disch_then (qspecl_then [`e`, `A`] mp_tac) >>
      asm_rewrite_tac []) >>
  `CL_Expr_WScoped (n + LENGTH names) A` by
    (irule CL_Expr_WScoped_of_leaves >> rpt strip_tac >>
     drule_all CL_fvarLeaves_nestCanonCrest >> strip_tac >>
     simp [CL_Expr_WScoped_def]) >>
  `CL_Expr_fvarsBelow (n + LENGTH names) (CL_Expr_instantiateLevelParams lps us A)` by
    (irule CL_Model_fvarsBelow_instantiateLevelParams >>
     irule CL_Expr_WScoped_fvarsBelow >> simp []) >>
  `CL_Verify_denote m env phi (n + LENGTH names) (CL_Expr_instantiateLevelParams lps us A) =
   SOME (CL_Semantics_mkPisAV ab res)` by
    (qspecl_then [`L`, `env`, `m`, `phi`, `lps`, `us`, `n + LENGTH names`, `A`]
       mp_tac CL_Model_denotePInstLevels >> asm_rewrite_tac []) >>
  qspec_then `L` mp_tac CL_Model_denote_substFvars >> simp [] >>
  disch_then (qspecl_then [`env`, `phi`, `m`] mp_tac) >> simp [] >>
  disch_then (qspecl_then [`n + LENGTH names`, `D'`, `s`, `x`] mp_tac) >> simp [] >>
  disch_then (qspecl_then [`CL_Expr_instantiateLevelParams lps us A`, `0`] mp_tac) >>
  simp [CL_Term_Term_substAV_mkPisAV]
QED

(* Lean: ConLeche.Model.substE_substTau  Model_Inductives_ContSubst.lean:112 *)
Theorem CL_Model_substE_substTau:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(nP:num) (k:num) (D':num) (x:num -> CL_Term_Term) (sigma:num -> 'V).
       CL_Semantics_substE L (CL_Model_substTau (nP + k) D' x) 0 sigma =
         CL_Semantics_consList (MAP (\(mm:num). CL_Semantics_interp L sigma (x (nP + mm))) (COUNT_LIST k))
           (\(q:num). if q < nP then CL_Semantics_interp L sigma (x (nP - 1 - q)) else sigma (q - nP + D')))
Proof
  rpt strip_tac >> CONV_TAC FUN_EQ_CONV >> gen_tac >>
  PURE_REWRITE_TAC [CL_Semantics_substE_def, CL_Semantics_shiftE_zero_zero, prim_recTheory.NOT_LESS_0, SUB_0, COND_CLAUSES] >>
  rename1 `CL_Semantics_interp L sigma (CL_Model_substTau (nP + k) D' x i) = _` >>
  qabbrev_tac `f = \mm. CL_Semantics_interp L sigma (x (nP + mm))` >>
  qabbrev_tac `ys = MAP f (COUNT_LIST k)` >>
  `LENGTH ys = k` by simp [Abbr `ys`, LENGTH_COUNT_LIST] >>
  Cases_on `i < k`
  >- (`i < LENGTH ys` by simp [] >>
      `CL_Semantics_consList ys
         (\q. if q < nP then CL_Semantics_interp L sigma (x (nP - 1 - q))
                        else sigma (q - nP + D')) i =
       CL_List_getD ys (LENGTH ys - 1 - i) (CL_SetTheory_pt L)` by
         metis_tac [CL_Semantics_consList_getD_of_lt] >>
      asm_rewrite_tac [] >>
      `i < nP + k /\ k - 1 - i < k /\ nP + k - 1 - i = nP + (k - 1 - i)` by decide_tac >>
      simp [CL_Model_substTau_def, CL_List_getD_def, CL_Option_getD_def, Abbr `ys`,
            oEL_THM, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST, Abbr `f`]) >>
  `i = (i - k) + LENGTH ys` by (simp [] >> decide_tac) >>
  pop_assum (fn th => CONV_TAC (RAND_CONV (RAND_CONV (REWR_CONV th)))) >>
  simp [CL_Semantics_consList_apply_add, CL_Model_substTau_def] >>
  Cases_on `i - k < nP`
  >- (`i < nP + k /\ nP + k - 1 - i = nP - 1 - (i - k)` by decide_tac >> simp []) >>
  `~(i < nP + k) /\ i - (nP + k) = i - k - nP` by decide_tac >>
  simp [CL_Semantics_interp_bvar]
QED
