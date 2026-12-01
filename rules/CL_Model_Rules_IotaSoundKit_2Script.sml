Theory CL_Model_Rules_IotaSoundKit_2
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
  CL_Verify_Denote_1 CL_Verify_Denote_OpenVars_1 CL_Verify_EnvWF_1 CL_Verify_InstSpine_1 CL_Rules_Rigid_1
  CL_SetTheory_Derive_Sigma_1 CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1
  CL_Verify_Denote_Depth_2 CL_Verify_Denote_Depth_3 CL_Verify_Denote_Lemmas_1 CL_Verify_Denote_Lemmas_2
  CL_Verify_Denote_OpenRevDenote_1 CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2 CL_Verify_Denote_Shift_3
  CL_Verify_EnvPreds_1 CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2 CL_SetModel_TupleTower_1
  CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1 CL_Verify_Denote_Inst_2
  CL_Verify_Denote_Inst_3 CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1 CL_Verify_InferLeaves_2
  CL_Verify_ProjTele_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1
  CL_Semantics_Interp_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1
  CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1
  CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1 CL_Model_Rules_IotaSoundKit_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.piResidual_leavesGrK  Model_Rules_IotaSoundKit.lean:290 *)
Theorem CL_Model_Rules_piResidual_leavesGrK:
  !L. CL_SetTheory L ==>
  !env phi m. CL_Model_EnvModel L env m ==>
  !d rho TT args rest.
    CL_piResidual TT args = SOME rest ==>
    CL_Model_LeavesGr L env m phi d TT rho ==>
    (!x. MEM x args ==> CL_Model_LeavesGr L env m phi d x rho) ==>
    CL_Model_LeavesGr L env m phi d rest rho
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  ntac 2 gen_tac >> qid_spec_tac `TT` >> Induct_on `args`
  >- (gen_tac >> Cases_on `TT` >> simp[CL_piResidual_def]) >>
  gen_tac >> Cases_on `TT` >> simp[CL_piResidual_def] >>
  rpt strip_tac >> qpat_x_assum `!TT rest. _` irule >>
  simp[CL_Model_LeavesGr_def] >>
  fs[CL_Model_LeavesGr_def,CL_Expr_fvarLeaves_def,listTheory.MEM_APPEND] >>
  metis_tac[CL_Expr_fvarLeaves_instantiate1]
QED

(* Lean: ConLeche.Model.Rules.teleFitPA_residualK  Model_Rules_IotaSoundKit.lean:321 *)
Theorem CL_Model_Rules_teleFitPA_residualK:
  !L. CL_SetTheory L ==>
  !env phi acval.
    (!n psi k. CL_Term_Term_liftN 1 (acval n psi) k = acval n psi) ==>
    (!n psi y k. CL_Term_Term_inst (acval n psi) y k = acval n psi) ==>
    !rho d args ty rest Ta restA vs.
      CL_piResidual ty args = SOME rest ==>
      CL_Expr_WScoped d ty ==>
      (!a. MEM a args ==> CL_Expr_WScoped d a /\ CL_Expr_looseBVarsBounded 0 a) ==>
      CL_Verify_denote acval env phi d ty = SOME Ta ==>
      CL_Verify_DenoteSpine acval env phi d args vs ==>
      CL_Model_TeleFitPA L rho Ta vs restA ==>
      CL_Verify_denote acval env phi d rest = SOME restA
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> ntac 2 strip_tac >>
  ntac 2 gen_tac >> Induct_on `args`
  >- (gen_tac >> Cases_on `ty` >> simp[CL_piResidual_def] >> rpt strip_tac >>
      qpat_x_assum `CL_Verify_DenoteSpine _ _ _ _ [] _`
        (strip_assume_tac o SIMP_RULE (srw_ss()) [Once CL_Verify_DenoteSpine_cases]) >>
      gvs[Once CL_Model_TeleFitPA_cases]) >>
  gen_tac >> Cases_on `ty` >> simp[CL_piResidual_def,CL_Expr_WScoped_def] >>
  rpt strip_tac >>
  qpat_x_assum `CL_Verify_DenoteSpine _ _ _ _ (_::_) _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [Once CL_Verify_DenoteSpine_cases]) >>
  drule CL_Verify_denote_forallE_inv >> strip_tac >> gvs[] >>
  qpat_x_assum `CL_Model_TeleFitPA _ _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [Once CL_Model_TeleFitPA_cases]) >>
  gvs[] >>
  rename1 `CL_Verify_denote acval env phi d h = SOME v` >>
  rename1 `CL_Expr_forallE dom body` >>
  rename1 `CL_Model_TeleFitPA L rho (CL_Term_Term_inst ba v 0) vs restA` >>
  `CL_Expr_WScoped d h /\ CL_Expr_looseBVarsBounded 0 h` by metis_tac[] >>
  `CL_Expr_fvarsBelow d body` by metis_tac[CL_Expr_WScoped_fvarsBelow] >>
  `CL_Verify_denote acval env phi d (CL_Expr_instantiate1 body h 0) =
     SOME (CL_Term_Term_inst ba v 0)` by
    (mp_tac (Q.SPECL [`env`,`phi`,`acval`] CL_Verify_denote_beta) >>
     asm_rewrite_tac[] >> disch_then (qspecl_then [`d`,`dom`,`body`,`h`,`v`] mp_tac) >>
     asm_rewrite_tac[] >> disch_then (qspec_then `0` mp_tac) >> simp[]) >>
  qpat_x_assum `!ty rest Ta restA vs. _`
    (qspecl_then [`CL_Expr_instantiate1 body h 0`,`rest`,
                  `CL_Term_Term_inst ba v 0`,`restA`,`vs`] mp_tac) >>
  simp[] >> metis_tac[CL_Expr_WScoped_instantiate1_gen]
QED

(* Lean: ConLeche.Model.Rules.denote_openRev_base  Model_Rules_IotaSoundKit.lean:383 *)
Theorem CL_Model_Rules_denote_openRev_base:
  !env phi acval.
    (!n psi k. CL_Term_Term_liftN 1 (acval n psi) k = acval n psi) ==>
    (!n psi. CL_Term_Term_Closed (acval n psi)) ==>
    !e. ~CL_Expr_hasFvar e ==>
    !n. CL_Expr_looseBVarsBounded n e ==>
    !d. CL_Verify_denote acval env phi (d + n) (CL_Verify_openRev d n e) =
        CL_Verify_denote acval env phi n (CL_Verify_openRev 0 n e)
Proof
  rpt gen_tac >> ntac 2 strip_tac >> gen_tac >> strip_tac >> gen_tac >>
  strip_tac >> Induct_on `d`
  >- simp[] >>
  `CL_Expr_WScoped (d + n) (CL_Verify_openRev d n e)` by
    metis_tac[CL_Expr_WScoped_of_not_hasFvar, CL_Verify_openRev_WScoped] >>
  `CL_Expr_WScoped n (CL_Verify_openRev 0 n e)` by
    (mp_tac (Q.SPECL [`e`,`0`] CL_Verify_openRev_WScoped) >>
     simp[CL_Expr_WScoped_of_not_hasFvar]) >>
  `CL_Expr_looseBVarsBounded 0 (CL_Verify_openRev 0 n e)` by
    (irule CL_Verify_openRev_bounded >> simp[]) >>
  `SUC d + n = (d + n) + 1` by decide_tac >>
  `CL_Verify_openRev (SUC d) n e = CL_Expr_shiftFrom 0 (CL_Verify_openRev d n e)` by
    simp[GSYM arithmeticTheory.ADD1, CL_Verify_openRev_shiftFrom] >>
  asm_rewrite_tac[] >>
  `CL_Verify_denote acval env phi ((d+n)+1) (CL_Expr_shiftFrom 0 (CL_Verify_openRev d n e)) =
   OPTION_MAP (\x. CL_Term_Term_liftN 1 x (d+n))
      (CL_Verify_denote acval env phi (d+n) (CL_Verify_openRev d n e))` by
    (mp_tac (Q.SPECL [`env`,`phi`,`acval`] CL_Verify_denote_shiftFrom) >>
     asm_rewrite_tac[] >> disch_then (qspecl_then [`0`,`CL_Verify_openRev d n e`,`d+n`] mp_tac) >> simp[]) >>
  asm_rewrite_tac[] >>
  Cases_on `CL_Verify_denote acval env phi n (CL_Verify_openRev 0 n e)` >> simp[] >>
  CONV_TAC SYM_CONV >> irule CL_Term_Term_liftN_eq_self >>
  `CL_Term_Term_bvarsBelow n x` by metis_tac[CL_Verify_denote_bvarsBelow] >>
  irule CL_Term_Term_bvarsBelow_mono >> qexists_tac `n` >> simp[]
QED

(* Lean: ConLeche.Model.Rules.denote_openRev  Model_Rules_IotaSoundKit.lean:421 *)
Theorem CL_Model_Rules_denote_openRev:
  !env phi acval.
    (!n psi k. CL_Term_Term_liftN 1 (acval n psi) k = acval n psi) ==>
    (!n psi y k. CL_Term_Term_inst (acval n psi) y k = acval n psi) ==>
    !ass e d.
      (!a. MEM a ass ==> CL_Expr_WScoped d a /\ CL_Expr_looseBVarsBounded 0 a) ==>
      CL_Expr_fvarsBelow d e ==>
      CL_Expr_looseBVarsBounded (LENGTH ass) e ==>
      !vs. CL_Verify_DenoteSpine acval env phi d ass vs ==>
      CL_Verify_denote acval env phi d (CL_Expr_instSeq ass (LENGTH ass - 1) e) =
      OPTION_MAP (CL_Term_Term_instRevChain vs)
        (CL_Verify_denote acval env phi (d + LENGTH ass) (CL_Verify_openRev d (LENGTH ass) e))
Proof
  rpt gen_tac >> ntac 2 strip_tac >> Induct_on `ass`
  >- (simp[CL_Expr_instSeq_def, CL_Verify_openRev_def] >> rpt strip_tac >>
      qpat_x_assum `CL_Verify_DenoteSpine _ _ _ _ [] _`
        (strip_assume_tac o SIMP_RULE (srw_ss()) [Once CL_Verify_DenoteSpine_cases]) >>
      gvs[CL_Term_Term_instRevChain_def] >>
      Cases_on `CL_Verify_denote acval env phi d e` >> simp[CL_Term_Term_instRevChain_def]) >>
  gen_tac >> rename1 `h::args` >>
  simp[CL_Expr_instSeq_def, GSYM arithmeticTheory.ADD1] >> rpt strip_tac >>
  qpat_x_assum `CL_Verify_DenoteSpine _ _ _ _ (_::_) _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [Once CL_Verify_DenoteSpine_cases]) >>
  gvs[] >>
  rename1 `CL_Verify_DenoteSpine acval env phi d args vs` >>
  rename1 `CL_Verify_denote acval env phi d h = SOME v` >>
  `CL_Expr_WScoped d h /\ CL_Expr_looseBVarsBounded 0 h` by metis_tac[] >>
  `CL_Expr_fvarsBelow d (CL_Expr_instantiate1 e h (LENGTH args))` by
    metis_tac[CL_Expr_fvarsBelow_instantiate1_gen, CL_Expr_WScoped_fvarsBelow] >>
  `CL_Expr_looseBVarsBounded (LENGTH args) (CL_Expr_instantiate1 e h (LENGTH args))` by
    (irule CL_Expr_looseBVarsBounded_instantiate1_gen >> simp[GSYM arithmeticTheory.ADD1]) >>
  qpat_x_assum `!e d. _` (qspecl_then [`CL_Expr_instantiate1 e h (LENGTH args)`,`d`] mp_tac) >>
  asm_rewrite_tac[] >> impl_tac >- metis_tac[] >>
  disch_then (qspec_then `vs` mp_tac) >> asm_rewrite_tac[] >> disch_then SUBST1_TAC >>
  simp[CL_Verify_openRev_instantiate1_top] >>
  `CL_Expr_WScoped (d + LENGTH args) h` by
    (irule CL_Expr_WScoped_mono >> qexists_tac `d` >> simp[]) >>
  `CL_Expr_fvarsBelow (d + LENGTH args) (CL_Verify_openRev d (LENGTH args) e)` by
    metis_tac[CL_Verify_openRev_fvarsBelow] >>
  `CL_Verify_denote acval env phi (d + LENGTH args) h =
   SOME (CL_Term_Term_liftN (LENGTH args) v 0)` by
    (mp_tac (Q.SPECL [`env`,`phi`,`acval`] CL_Verify_denote_lift) >>
     asm_rewrite_tac[] >> disch_then (qspecl_then [`d`,`h`] mp_tac) >>
     asm_rewrite_tac[] >> disch_then (qspec_then `d+LENGTH args` mp_tac) >> simp[]) >>
  mp_tac (Q.SPECL [`env`,`phi`,`acval`] CL_Verify_denote_beta) >>
  asm_rewrite_tac[] >>
  disch_then (qspecl_then [`d+LENGTH args`,`CL_Expr_sort CL_Level_zero`,
     `CL_Verify_openRev d (LENGTH args) e`,`h`,`CL_Term_Term_liftN (LENGTH args) v 0`] mp_tac) >>
  asm_rewrite_tac[] >> disch_then (qspec_then `0` SUBST1_TAC) >>
  `d + SUC (LENGTH args) = d + LENGTH args + 1` by decide_tac >>
  `LENGTH args = LENGTH vs` by metis_tac[CL_Verify_DenoteSpine_length] >>
  simp[CL_Verify_openRev_def, CL_Term_Term_instRevChain_def] >>
  Cases_on `CL_Verify_denote acval env phi (d + (LENGTH vs + 1))
    (CL_Expr_instantiate1 (CL_Verify_openRev d (LENGTH vs) e)
       (CL_Expr_fvar (d + LENGTH vs) (CL_Expr_sort CL_Level_zero)) 0)` >>
  simp[CL_Term_Term_instRevChain_def]
QED

(* Lean: ConLeche.Model.Rules.denote_openRevK  Model_Rules_IotaSoundKit.lean:486 *)
Theorem CL_Model_Rules_denote_openRevK:
  !L. CL_SetTheory L ==>
  !env phi m. CL_Model_EnvModel L env m ==>
    (!n psi k. CL_Term_Term_liftN 1 (m n psi) k = m n psi) ==>
    (!n psi y k. CL_Term_Term_inst (m n psi) y k = m n psi) ==>
    !ass e d.
      (!a. MEM a ass ==> CL_Expr_WScoped d a /\ CL_Expr_looseBVarsBounded 0 a) ==>
      CL_Expr_fvarsBelow d e ==>
      CL_Expr_looseBVarsBounded (LENGTH ass) e ==>
      !vs. CL_Verify_DenoteSpine m env phi d ass vs ==>
      CL_Verify_denote m env phi d (CL_Expr_instSeq ass (LENGTH ass - 1) e) =
      OPTION_MAP (CL_Term_Term_instRevChain vs)
        (CL_Verify_denote m env phi (d + LENGTH ass) (CL_Verify_openRev d (LENGTH ass) e))
Proof
  gen_tac >> disch_tac >> ntac 3 gen_tac >> disch_tac >>
  ACCEPT_TAC (Q.SPECL [`env`,`phi`,`m`] CL_Model_Rules_denote_openRev)
QED

(* Lean: ConLeche.Model.Rules.mem_getD_index  Model_Rules_IotaSoundKit.lean:502 *)
Theorem CL_Model_Rules_mem_getD_index:
  !dflt l x. MEM x l ==> ?j. j < LENGTH l /\ CL_List_getD l j dflt = x
Proof
  rw[listTheory.MEM_EL] >> qexists_tac `n` >>
  simp[CL_List_getD_def, CL_Option_getD_def, listTheory.oEL_THM]
QED

(* Lean: ConLeche.Model.Rules.teleFitPA_snoc_congr  Model_Rules_IotaSoundKit.lean:515 *)
Theorem CL_Model_Rules_teleFitPA_snoc_congr:
  !L. CL_SetTheory L ==>
  !rho xs TT rest a b.
    CL_Model_TeleFitPA L rho TT (xs ++ [a]) rest ==>
    CL_Semantics_interp L rho a = CL_Semantics_interp L rho b ==>
    ?rest'. CL_Model_TeleFitPA L rho TT (xs ++ [b]) rest'
Proof
  gen_tac >> strip_tac >> gen_tac >> Induct_on `xs`
  >- (simp[] >> rpt strip_tac >>
      qpat_x_assum `CL_Model_TeleFitPA _ _ _ [_] _`
        (strip_assume_tac o SIMP_RULE (srw_ss()) [Once CL_Model_TeleFitPA_cases]) >>
      gvs[] >>
      metis_tac[CL_Model_TeleFitPA_cons,CL_Model_TeleFitPA_nil]) >>
  simp[] >> rpt strip_tac >>
  qpat_x_assum `CL_Model_TeleFitPA _ _ _ (_::_) _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [Once CL_Model_TeleFitPA_cases]) >>
  gvs[] >> metis_tac[CL_Model_TeleFitPA_cons]
QED
