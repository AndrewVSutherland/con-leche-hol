Theory CL_Model_Rules_UnitSound_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Kernel_Basis CLT_Kernel_Basis_And CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Empty CLT_Kernel_Basis_Eq
  CLT_Kernel_Basis_False CLT_Kernel_Basis_Names CLT_Kernel_Basis_Nat CLT_Kernel_Basis_Quot CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Inductives_IotaEq CLT_Kernel_Level
  CLT_Kernel_MixHash CLT_Kernel_Name CLT_Kernel_NatHash CLT_Kernel_PropRead CLT_Kernel_PropWhen
  CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Model_Rules_IORel CLT_Model_Rules_Inputs
  CLT_Model_Rules_Motive CLT_Prelude CLT_Rules_Rel CLT_Semantics_Interp CLT_Semantics_Sat
  CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted CLT_SetModel_Ops CLT_SetModel_Tower
  CLT_SetModel_TupleTower CLT_SetModel_Value CLT_SetTheory_Basic CLT_SetTheory_Core CLT_SetTheory_Derive_Choice
  CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpFam
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Natrec CLT_SetTheory_Derive_Omega
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Quot CLT_SetTheory_Derive_Sep
  CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Tg CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Univ
  CLT_Term_Const CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Denote_Lemmas
  CLT_Verify_Denote_OpenVars CLT_Verify_Denote_Pinned CLT_Verify_Denote_VClosed CLT_Verify_EnvPreds
  CLT_Verify_EnvWF CLT_Verify_Inductives_NestedRead CLT_Verify_InferLeaves CLT_Verify_Level CLT_Verify_ProjTele
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_SetTheory_Core_1 CL_Term_Syntax_1 CL_Kernel_Expr_1
  CL_Kernel_Expr_2 CL_Kernel_PropWhen_1 CL_Semantics_Tower_TowerKit_1 CL_SetTheory_Derive_Empty_1
  CL_SetTheory_Derive_Pair_1 CL_Term_Subst_1 CL_Term_Subst_2 CL_Kernel_ExprOps_1 CL_SetTheory_Derive_Sep_1
  CL_Verify_Denote_VClosed_1 CL_SetTheory_Derive_Universe_1 CL_Verify_InstLevels_1 CL_Verify_InstList_1
  CL_Verify_Level_1 CL_Verify_Level_2 CL_Verify_Shift_1 CL_Verify_Shift_2 CL_Kernel_CoreDefs_1
  CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CL_Verify_Abstract_1 CL_Verify_Leaves_1 CL_Verify_Subst_1
  CL_Verify_Subst_2 CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1
  CL_Verify_Denote_1 CL_Verify_Denote_OpenVars_1 CL_Verify_Denote_StrLit_1 CL_Verify_EnvWF_1
  CL_Verify_InstSpine_1 CL_Verify_StrLitExpr_1 CL_Rules_Rigid_1 CL_SetTheory_Derive_Sigma_1
  CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1 CL_Verify_Denote_Depth_2
  CL_Verify_Denote_Depth_3 CL_Verify_Denote_ErasedEq_1 CL_Verify_Denote_Lemmas_1 CL_Verify_Denote_Lemmas_2
  CL_Verify_Denote_OpenRevDenote_1 CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2 CL_Verify_Denote_Shift_3
  CL_Verify_EnvPreds_1 CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2 CL_SetModel_TupleTower_1
  CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1 CL_Verify_Denote_Inst_2
  CL_Verify_Denote_Inst_3 CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1 CL_Verify_InferLeaves_2
  CL_Verify_ProjTele_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1
  CL_Semantics_Interp_1 CL_Semantics_BasisOk_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1
  CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Model_Reading_Levels_1 CL_Model_Reading_Levels_2
  CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1 CL_Model_CtxOkKit_1 CL_Model_CtxOkKit_2
  CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1 CL_Model_Rules_IotaSoundKit_1
  CL_Model_Rules_IotaSoundKit_2 CL_Model_Rules_IotaSoundKit_3 CL_Model_Rules_RedSoundKit_1
  CL_Model_Rules_RedSoundKit_2 CL_Model_Rules_RedSoundKit_3 CL_Model_Rules_RedSoundKit_4
  CL_Model_Rules_DefEqSoundKit_1 CL_Model_Rules_DefEqSoundKit_2 CL_Model_Rules_UnitSound_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.unitFieldTele_nil  Model_Rules_UnitSound.lean:292 *)
Theorem CL_Model_Rules_unitFieldTele_nil:
  CL_unitFieldTele cty 0 [] = SOME tele ==> tele = cty
Proof
  simp[CL_unitFieldTele_eq, CL_Expr_peelPis_def, CL_Expr_instSpine_def]
QED

(* Lean: ConLeche.Model.Rules.looseBVarsBounded_peelPis  Model_Rules_UnitSound.lean:299 *)
Theorem CL_Model_Rules_looseBVarsBounded_peelPis:
  !k e r j. CL_Expr_looseBVarsBounded j e ==>
  CL_Expr_peelPis k e = SOME r ==>
  CL_Expr_looseBVarsBounded (j + k) r
Proof
  Induct_on `k` >- simp[CL_Expr_peelPis_def] >>
  gen_tac >> Cases_on `e` >> simp[CL_Expr_peelPis_def, CL_Expr_looseBVarsBounded_def] >>
  rpt strip_tac >>
  `j + SUC k = (j + 1) + k` by decide_tac >>
  metis_tac[]
QED

(* Lean: ConLeche.Model.Rules.unitFieldTele_frame  Model_Rules_UnitSound.lean:314 *)
Theorem CL_Model_Rules_unitFieldTele_frame:
  ~CL_Expr_hasFvar cty ==>
  CL_Expr_looseBVarsBounded 0 cty ==>
  (!a. MEM a args ==> CL_Expr_looseBVarsBounded 0 a) ==>
  CL_unitFieldTele cty (LENGTH args) args = SOME tele ==>
  CL_Expr_looseBVarsBounded 0 tele /\
  (!l. MEM l (CL_Expr_fvarLeaves tele) ==> ?a. MEM a args /\ MEM l (CL_Expr_fvarLeaves a))
Proof
  rpt disch_tac >> fs[CL_unitFieldTele_eq] >>
  Cases_on `CL_Expr_peelPis (LENGTH args) cty` >> gvs[] >>
  `CL_Expr_looseBVarsBounded (LENGTH args) x` by
    metis_tac[CL_Model_Rules_looseBVarsBounded_peelPis, ADD_CLAUSES] >>
  `CL_Expr_fvarLeaves x = []` by
    metis_tac[CL_hasFvar_peelPis, CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
  conj_tac >- metis_tac[CL_instSpine_closed] >>
  rpt strip_tac >> drule CL_fvarLeaves_instSpine >> simp[]
QED

Theorem unitTele_cons_ctor:
  !cty a ass tele.
    CL_unitFieldTele cty (SUC (LENGTH ass)) (a::ass) = SOME tele ==>
    ?A B. cty = CL_Expr_forallE A B /\
      CL_unitFieldTele (CL_Expr_instantiate1 B a 0) (LENGTH ass) ass = SOME tele
Proof
  rpt gen_tac >> disch_tac >>
  `?A B. cty = CL_Expr_forallE A B` by
    (Cases_on `cty` >> fs[CL_unitFieldTele_eq, CL_Expr_peelPis_def]) >>
  gvs[] >> metis_tac[CL_Model_Rules_unitFieldTele_cons, ADD1]
QED

(* Lean: ConLeche.Model.Rules.unitTele_fit  Model_Rules_UnitSound.lean:338 *)
Theorem CL_Model_Rules_unitTele_fit:
  CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
  !d targs cty Ca tsa tele.
    CL_unitFieldTele cty (LENGTH targs) targs = SOME tele ==>
    CL_Verify_denote m env phi d cty = SOME Ca ==>
    CL_Expr_fvarsBelow d cty ==>
    (!a. MEM a targs ==> CL_Expr_WScoped d a /\ CL_Expr_looseBVarsBounded 0 a) ==>
    CL_Verify_DenoteSpine m env phi d targs tsa ==>
    ?telea. CL_Verify_denote m env phi d tele = SOME telea /\
      !rho vs r. CL_Semantics_WellDenoted L rho Ca ==>
        (!x. MEM x tsa ==> CL_Semantics_WellDenoted L rho x) ==>
        CL_Model_TeleFit L rho Ca (MAP (CL_Semantics_interp L rho) tsa ++ vs) r ==>
        CL_Semantics_WellDenoted L rho telea /\ CL_Model_TeleFit L rho telea vs r
Proof
  disch_tac >> disch_tac >> gen_tac >> Induct_on `targs`
  >- (rpt gen_tac >> rpt disch_tac >>
      fs[LENGTH, Once CL_Verify_DenoteSpine_cases] >>
      drule CL_Model_Rules_unitFieldTele_nil >> strip_tac >>
      qexists_tac `Ca` >> simp[]) >>
  rpt gen_tac >> rpt disch_tac >>
  rename1 `CL_unitFieldTele _ _ (a::ass) = SOME _` >>
  qpat_x_assum `CL_Verify_DenoteSpine _ _ _ _ (_::_) _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [Once CL_Verify_DenoteSpine_cases]) >>
  fs[LENGTH] >> drule unitTele_cons_ctor >> strip_tac >> gvs[] >>
  rename1 `CL_Verify_denote m env phi d (CL_Expr_forallE A B) = SOME Ca` >>
  drule_then strip_assume_tac CL_Verify_denote_forallE_inv >> gvs[] >>
  rename1 `CL_Verify_denote m env phi d a = SOME xa` >>
  rename1 `CL_Verify_denote m env phi (d + 1)
             (CL_Expr_instantiate1 B (CL_Expr_fvar d A) 0) = SOME Ba` >>
  rename1 `CL_Verify_DenoteSpine m env phi d ass xs` >>
  fs[CL_Expr_fvarsBelow_def, MEM, DISJ_IMP_THM, FORALL_AND_THM] >>
  `CL_Verify_denote m env phi d (CL_Expr_instantiate1 B a 0) =
     SOME (CL_Term_Term_inst Ba xa 0)` by
    (mp_tac (Q.SPECL [`env`, `phi`, `m`] CL_Verify_denote_beta) >>
     impl_tac >- metis_tac[CL_Model_EnvModel_acval_closed] >>
     impl_tac >- metis_tac[CL_Model_acval_inst_self] >>
     disch_then (qspecl_then [`d`, `A`, `B`, `a`, `xa`] mp_tac) >> simp[]) >>
  `CL_Expr_fvarsBelow d (CL_Expr_instantiate1 B a 0)` by
    metis_tac[CL_Expr_fvarsBelow_instantiate1_gen, CL_Expr_WScoped_fvarsBelow] >>
  qpat_x_assum `!cty Ca tsa tele. CL_unitFieldTele cty _ _ = SOME tele ==> _` (qspecl_then
    [`CL_Expr_instantiate1 B a 0`, `CL_Term_Term_inst Ba xa 0`, `xs`, `tele`] mp_tac) >>
  simp[] >> strip_tac >> qexists_tac `telea` >> simp[] >>
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Model_TeleFit _ _ (CL_Term_Term_pi _ _) _ _` mp_tac >>
  simp[Once CL_Model_TeleFit_cases] >> strip_tac >>
  rename1 `CL_Model_TeleFit L (CL_Semantics_cons (CL_Semantics_interp L rho xa) rho)
             Ba (MAP (CL_Semantics_interp L rho) xs ++ vs) r` >>
  `CL_Semantics_WellDenoted L rho xa` by fs[] >>
  `CL_Semantics_WellDenoted L (CL_Semantics_cons (CL_Semantics_interp L rho xa) rho) Ba`
    by metis_tac[CL_Semantics_WellDenoted_pi] >>
  `CL_Semantics_WellDenoted L rho (CL_Term_Term_inst Ba xa 0)` by
    (mp_tac (Q.SPECL [`L`, `Ba`, `xa`, `0`, `rho`] CL_Semantics_WellDenoted_inst) >>
     simp[CL_Semantics_shiftE_zero_zero, CL_Semantics_instE_zero]) >>
  `CL_Model_TeleFit L rho (CL_Term_Term_inst Ba xa 0)
       (MAP (CL_Semantics_interp L rho) xs ++ vs) r` by
    metis_tac[CL_Model_Rules_teleFit_inst0_of, CL_Model_Rules_piChain_of_teleFit] >>
  metis_tac[]
QED

(* Lean: ConLeche.Model.Rules.red_ty_at  Model_Rules_UnitSound.lean:387 *)
Theorem CL_Model_Rules_red_ty_at:
  CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
  CL_Model_Rules_RedSem L env m phi d TT w ==>
  !Deltaa Ta. CL_Model_Rules_Frame d TT ==>
    CL_Model_CtxOkS L env m phi d Deltaa TT ==>
    CL_Verify_denote m env phi d TT = SOME Ta ==>
    !rho. CL_Semantics_Sat L Deltaa rho ==>
      CL_Model_LeavesGr L env m phi d TT rho ==>
      CL_Model_WellDenotedTy L rho Ta ==>
      CL_Model_Rules_Frame d w /\ CL_Model_CtxOkS L env m phi d Deltaa w /\
      CL_Model_LeavesGr L env m phi d w rho /\
      (?wa. CL_Verify_denote m env phi d w = SOME wa /\
            CL_Semantics_WellDenoted L rho wa /\
            CL_Semantics_interp L rho Ta = CL_Semantics_interp L rho wa)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_Model_Rules_RedSem _ _ _ _ _ _ _`
    (mp_tac o REWRITE_RULE [CL_Model_Rules_RedSem_def]) >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`Deltaa`, `Ta`] mp_tac) >>
  impl_tac >- simp[] >> impl_tac >- simp[] >>
  rewrite_tac [CL_Model_Rules_LeavesSub_def] >> strip_tac >>
  `CL_Semantics_interp L rho Ta <> CL_SetTheory_pt L` by
    metis_tac[CL_Model_WellDenotedTy_ne_pt] >>
  `CL_Model_CtxOkS L env m phi d Deltaa w` by metis_tac[CL_Model_CtxOkS_of_subset] >>
  `CL_Model_LeavesGr L env m phi d w rho` by metis_tac[CL_Model_LeavesGr_of_subset] >>
  fs[CL_Model_WellDenotedTy_def] >> metis_tac[]
QED
