Theory CL_Model_Rules_ProofFastSound_2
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
  CL_Verify_IotaReduct_1 CL_Verify_Level_1 CL_Verify_Level_2 CL_Verify_PropWhen_1 CL_Verify_Shift_1
  CL_Verify_Shift_2 CL_Kernel_CoreDefs_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CL_Verify_Abstract_1
  CL_Verify_Leaves_1 CL_Verify_PropRead_1 CL_Verify_Subst_1 CL_Verify_Subst_2 CL_SetTheory_Derive_Graphs_1
  CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1 CL_Verify_Denote_1 CL_Verify_Denote_OpenVars_1
  CL_Verify_Denote_StrLit_1 CL_Verify_EnvWF_1 CL_Verify_InstSpine_1 CL_Verify_StrLitExpr_1 CL_Rules_Rigid_1
  CL_SetTheory_Derive_Sigma_1 CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1
  CL_Verify_Denote_Depth_2 CL_Verify_Denote_Depth_3 CL_Verify_Denote_ErasedEq_1 CL_Verify_Denote_Lemmas_1
  CL_Verify_Denote_Lemmas_2 CL_Verify_Denote_OpenRevDenote_1 CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2
  CL_Verify_Denote_Shift_3 CL_Verify_EnvPreds_1 CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2
  CL_Verify_PropReadInst_1 CL_Verify_PropReadInst_2 CL_Verify_PropReadInst_3 CL_SetModel_TupleTower_1
  CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1 CL_Verify_Denote_Inst_2
  CL_Verify_Denote_Inst_3 CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1 CL_Verify_InferLeaves_2
  CL_Verify_ProjTele_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1
  CL_Semantics_Interp_1 CL_Semantics_BasisOk_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1
  CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Semantics_LitStep_1 CL_Model_Reading_Levels_1
  CL_Model_Reading_Levels_2 CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1 CL_Model_CtxOkKit_1
  CL_Model_CtxOkKit_2 CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1
  CL_Model_Rules_IotaSoundKit_1 CL_Model_Rules_IotaSoundKit_2 CL_Model_Rules_IotaSoundKit_3
  CL_Model_Rules_RedSoundKit_1 CL_Model_Rules_RedSoundKit_2 CL_Model_Rules_RedSoundKit_3
  CL_Model_Rules_RedSoundKit_4 CL_Model_Rules_DefEqSoundKit_1 CL_Model_Rules_DefEqSoundKit_2
  CL_Model_Rules_RedSound_1 CL_Model_Rules_RedSound_2 CL_Model_Rules_RedSound_3 CL_Model_Rules_ProofFastSound_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.forallE_inst_facts  Model_Rules_ProofFastSound.lean:246 *)
Theorem CL_Model_Rules_forallE_inst_facts:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d Deltaa A B x Ba xa rho.
    CL_Model_Rules_Frame d (CL_Expr_forallE A B) ==>
    CL_Model_CtxOkS L env m phi d Deltaa (CL_Expr_forallE A B) ==>
    CL_Verify_denote m env phi (d + 1) (CL_Expr_instantiate1 B (CL_Expr_fvar d A) 0) = SOME Ba ==>
    CL_Model_Rules_Frame d x ==>
    CL_Model_CtxOkS L env m phi d Deltaa x ==>
    CL_Verify_denote m env phi d x = SOME xa ==>
    CL_Model_Rules_Frame d (CL_Expr_instantiate1 B x 0) /\
    CL_Model_CtxOkS L env m phi d Deltaa (CL_Expr_instantiate1 B x 0) /\
    CL_Verify_denote m env phi d (CL_Expr_instantiate1 B x 0) = SOME (CL_Term_Term_inst Ba xa 0) /\
    (CL_Model_LeavesGr L env m phi d (CL_Expr_forallE A B) rho ==>
     CL_Model_LeavesGr L env m phi d x rho ==>
     CL_Model_LeavesGr L env m phi d (CL_Expr_instantiate1 B x 0) rho)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  fs[CL_Model_Rules_Frame_def, CL_Expr_WScoped_def,
     CL_Expr_looseBVarsBounded_def, CL_Expr_LeavesBounded_def,
     CL_Model_CtxOkS_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >>
  ‘!l. MEM l (CL_Expr_fvarLeaves (CL_Expr_instantiate1 B x 0)) ==>
       MEM l (CL_Expr_fvarLeaves A) \/ MEM l (CL_Expr_fvarLeaves B) \/
       MEM l (CL_Expr_fvarLeaves x)’ by metis_tac[CL_Expr_fvarLeaves_instantiate1] >>
  rpt conj_tac
  >- metis_tac[CL_Expr_WScoped_instantiate1_gen]
  >- (irule CL_Expr_looseBVarsBounded_instantiate1_gen >> simp[])
  >- metis_tac[]
  >- metis_tac[]
  >- ( ‘!n psi k. CL_Term_Term_liftN 1 (m n psi) k = m n psi’ by
         metis_tac[CL_Model_EnvModel_acval_closed] >>
       ‘!n psi y k. CL_Term_Term_inst (m n psi) y k = m n psi’ by
         metis_tac[CL_Model_acval_inst_self] >>
       ‘CL_Expr_fvarsBelow d B’ by metis_tac[CL_Expr_WScoped_fvarsBelow] >>
       ‘CL_Verify_denote m env phi d (CL_Expr_instantiate1 B x 0) =
        OPTION_MAP (\t. CL_Term_Term_inst t xa 0)
          (CL_Verify_denote m env phi (d + 1) (CL_Expr_instantiate1 B (CL_Expr_fvar d A) 0))’ by
         (irule CL_Verify_denote_beta >> simp[] >> metis_tac[]) >> simp[] )
  >- (simp[CL_Model_LeavesGr_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac[])
QED

Theorem pfs_unwrap_row:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\
  CL_Model_Rules_RulesInputs L env m phi /\
  CL_Model_Rules_Frame d Ty /\ CL_Model_CtxOkS L env m phi d Deltaa Ty /\
  CL_Verify_denote m env phi d Ty = SOME TyA /\
  CL_Semantics_Sat L Deltaa rho /\ CL_Model_LeavesGr L env m phi d Ty rho /\
  CL_Model_WellDenotedTy L rho TyA ==>
  CL_Model_Rules_Frame d (CL_unwrapIdDefs (CL_Env_findQ env) 4 Ty) /\
  CL_Model_Rules_LeavesSub (CL_unwrapIdDefs (CL_Env_findQ env) 4 Ty) Ty /\
  ?ta. CL_Verify_denote m env phi d (CL_unwrapIdDefs (CL_Env_findQ env) 4 Ty) = SOME ta /\
       CL_Semantics_WellDenoted L rho ta /\
       CL_Semantics_interp L rho TyA = CL_Semantics_interp L rho ta
Proof
  strip_tac >>
  ‘CL_Model_Rules_RedSem L env m phi d Ty (CL_unwrapIdDefs (CL_Env_findQ env) 4 Ty)’ by
    metis_tac[CL_Model_Rules_redSem_unwrapIdDefs] >>
  fs[CL_Model_Rules_RedSem_def,CL_Model_WellDenotedTy_def] >>
  metis_tac[CL_Model_WellDenotedTy_ne_pt,CL_Model_WellDenotedTy_def]
QED

(* Lean: ConLeche.Model.Rules.typeFormer_mem_univ  Model_Rules_ProofFastSound.lean:287 *)
Theorem CL_Model_Rules_typeFormer_mem_univ:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi. CL_Model_Rules_RulesInputs L env m phi ==>
  !d Deltaa rho. CL_Semantics_Sat L Deltaa rho ==>
  !args vs Ty TyA Ha u0.
    CL_Model_Rules_Frame d Ty ==>
    CL_Model_CtxOkS L env m phi d Deltaa Ty ==>
    CL_Verify_denote m env phi d Ty = SOME TyA ==>
    CL_Model_LeavesGr L env m phi d Ty rho ==>
    CL_Model_WellDenotedTy L rho TyA ==>
    L.Mem (CL_Semantics_interp L rho Ha) (CL_Semantics_interp L rho TyA) ==>
    (!x. MEM x args ==> CL_Model_Rules_Frame d x /\ CL_Model_CtxOkS L env m phi d Deltaa x) ==>
    (!x. MEM x args ==> CL_Model_LeavesGr L env m phi d x rho) ==>
    CL_Verify_DenoteSpine m env phi d args vs ==>
    CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN Ha vs) ==>
    CL_Semantics_interp L rho (CL_Term_Term_mkAppN Ha vs) <> CL_SetTheory_pt L ==>
    CL_peelPisW (CL_Env_findQ env) (LENGTH args) Ty = SOME (CL_Expr_sort u0) ==>
    L.Mem (CL_Semantics_interp L rho (CL_Term_Term_mkAppN Ha vs)) (CL_SetTheory_univ L (CL_Level_eval phi u0))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  Induct_on ‘args’
  >- (
    rpt strip_tac >>
    qpat_x_assum ‘CL_Verify_DenoteSpine _ _ _ _ [] vs’ mp_tac >>
    simp[Once CL_Verify_DenoteSpine_cases] >> strip_tac >> gvs[CL_Term_Term_mkAppN_def,CL_peelPisW_def] >>
    drule_all pfs_unwrap_row >> simp[CL_Verify_denote_sort] >>
    simp[CL_Semantics_interp_sort] >> strip_tac >> gvs[]
  ) >>
  rpt strip_tac >>
  qpat_x_assum ‘CL_Verify_DenoteSpine _ _ _ _ (_::_) vs’ mp_tac >>
  simp[Once CL_Verify_DenoteSpine_cases] >> strip_tac >>
  gvs[CL_Term_Term_mkAppN_def,CL_peelPisW_succ_eq,ADD1] >>
  rename1 ‘CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN (CL_Term_Term_app Ha xa) _)’ >>
  drule_all pfs_unwrap_row >>
  Cases_on ‘CL_unwrapIdDefs (CL_Env_findQ env) 4 Ty’ >> gvs[] >> strip_tac >>
  rename1 ‘CL_Model_Rules_Frame d (CL_Expr_forallE dom body)’ >>
  drule_then strip_assume_tac CL_Verify_denote_forallE_inv >>
  gvs[] >>
  ‘CL_Semantics_WellDenoted L rho (CL_Term_Term_app Ha xa)’ by
    metis_tac[CL_Model_Rules_mkAppN_head] >>
  ‘CL_Semantics_interp L rho Ha <> CL_SetTheory_pt L’ by (
    strip_tac >>
    ‘CL_Semantics_interp L rho (CL_Term_Term_app Ha xa) = CL_SetTheory_pt L’ by
      simp[CL_Semantics_interp_app,CL_SetTheory_app_pt] >>
    metis_tac[CL_Model_Rules_interp_mkAppN_of_pt]) >>
  rename1 ‘CL_Semantics_WellDenoted L rho (CL_Term_Term_pi Aa Ba)’ >>
  ‘L.Mem (CL_Semantics_interp L rho Ha)
     (CL_SetModel_piV L (CL_Semantics_interp L rho Aa)
       (\y. CL_Semantics_interp L (CL_Semantics_cons y rho) Ba))’ by
    metis_tac[CL_Semantics_interp_pi] >>
  ‘L.Mem (CL_Semantics_interp L rho xa) (CL_Semantics_interp L rho Aa)’ by (
    ‘CL_SetModel_AppliesTo L (CL_Semantics_interp L rho Ha) (CL_Semantics_interp L rho xa)’ by
      metis_tac[CL_Semantics_WellDenoted_app_clause] >>
    ‘L.Mem (CL_Semantics_interp L rho Ha)
      (CL_SetTheory_piSet L (CL_Semantics_interp L rho Aa)
        (\y. CL_Semantics_interp L (CL_Semantics_cons y rho) Ba))’ by
      (irule CL_SetModel_mem_piSet_of_mem_piV >> simp[]) >>
    metis_tac[CL_SetModel_AppliesTo_mem]) >>
  ‘CL_Model_CtxOkS L env m phi d Deltaa (CL_Expr_forallE dom body) /\
    CL_Model_LeavesGr L env m phi d (CL_Expr_forallE dom body) rho’ by
     metis_tac[CL_Model_Rules_LeavesSub_def,CL_Model_CtxOkS_of_subset,CL_Model_LeavesGr_of_subset] >>
  ‘CL_Model_Rules_Frame d h /\ CL_Model_CtxOkS L env m phi d Deltaa h /\ CL_Model_LeavesGr L env m phi d h rho’ by
    fs[] >>
  drule_all CL_Model_Rules_forallE_inst_facts >>
  disch_then (qspec_then ‘rho’ strip_assume_tac) >>
  first_x_assum irule >> simp[] >>
  qexistsl_tac [‘CL_Expr_instantiate1 body h 0’,‘CL_Term_Term_inst Ba xa 0’] >>
  simp[] >> rpt conj_tac
  >- metis_tac[CL_peelPisW_sort_instantiate1]
  >- ( ‘CL_Semantics_WellDenoted L rho xa’ by metis_tac[CL_Semantics_WellDenoted_app_arg] >>
       simp[CL_Model_WellDenotedTy_inst0] >> simp[CL_Model_WellDenotedTy_def] >>
       metis_tac[CL_Semantics_WellDenoted_pi_body,CL_Semantics_WellDenoted_pi_fib])
  >- (simp[CL_Semantics_interp_app,CL_Semantics_interp_inst0] >>
      drule_all CL_SetModel_app_mem_piV >> simp[])
QED

(* Lean: ConLeche.Model.Rules.fvarHead_facts  Model_Rules_ProofFastSound.lean:360 *)
Theorem CL_Model_Rules_fvarHead_facts:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d Deltaa a ty k rho.
    CL_Expr_getAppFn a = CL_Expr_fvar k ty ==>
    CL_Model_Rules_Frame d a ==>
    CL_Model_CtxOkS L env m phi d Deltaa a ==>
    CL_Semantics_Sat L Deltaa rho ==>
    CL_Model_LeavesGr L env m phi d a rho ==>
    CL_Model_Rules_Frame d ty /\
    CL_Model_CtxOkS L env m phi d Deltaa ty /\
    CL_Model_LeavesGr L env m phi d ty rho /\
    (?tya. CL_Verify_denote m env phi d ty = SOME tya /\
           CL_Model_WellDenotedTy L rho tya /\
           L.Mem (CL_Semantics_interp L rho (CL_Term_Term_bvar (d - 1 - k))) (CL_Semantics_interp L rho tya))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  ‘MEM (k,ty) (CL_Expr_fvarLeaves a)’ by
    metis_tac[CL_Model_Rules_mem_fvarLeaves_of_getAppFn] >>
  ‘!l. MEM l (CL_Expr_fvarLeaves ty) ==> MEM l (CL_Expr_fvarLeaves a)’ by
    metis_tac[CL_Model_Rules_mem_fvarLeaves_of_getAppFn',CL_Model_Rules_mem_fvarLeaves_of_ty] >>
  ‘CL_Expr_WScoped d (CL_Expr_fvar k ty)’ by
    metis_tac[CL_Model_Rules_Frame_def,CL_Expr_WScoped_getAppFn] >>
  fs[CL_Expr_WScoped_def, CL_Model_Rules_Frame_def, CL_Model_CtxOkS_def,
     CL_Model_LeavesGr_def, CL_Expr_LeavesBounded_def] >>
  rpt conj_tac
  >- metis_tac[CL_Expr_WScoped_mono,LESS_IMP_LESS_OR_EQ]
  >- metis_tac[pairTheory.SND]
  >- metis_tac[]
  >- (
    qpat_assum ‘!l. MEM l (CL_Expr_fvarLeaves a) ==> FST l < d /\ _’
      (qspec_then ‘(k,ty)’ (fn th =>
        qpat_assum ‘MEM (k,ty) (CL_Expr_fvarLeaves a)’
          (strip_assume_tac o SIMP_RULE (srw_ss()) [] o MATCH_MP th))) >>
    ‘CL_Model_WellDenotedTy L rho tya’ by
      metis_tac[pairTheory.SND] >>
    qpat_assum ‘!r. CL_Semantics_Sat L Deltaa r ==> CL_Semantics_interp L r tya = _’
      (qspec_then ‘rho’ (fn th =>
        qpat_assum ‘CL_Semantics_Sat L Deltaa rho’ (assume_tac o MATCH_MP th))) >>
    qpat_assum ‘CL_Semantics_Sat L Deltaa rho’
      (qspecl_then [‘d - (k + 1)’,‘Aa’] (fn th =>
        qpat_assum ‘oEL (d - (k + 1)) Deltaa = SOME Aa’ (assume_tac o MATCH_MP th))
        o REWRITE_RULE [CL_Semantics_Sat_def]) >>
    qexists_tac ‘tya’ >> asm_simp_tac bool_ss [CL_Semantics_interp_bvar])
QED

(* Lean: ConLeche.Model.Rules.typeSort_head  Model_Rules_ProofFastSound.lean:381 *)
Theorem CL_Model_Rules_typeSort_head:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi. CL_Model_Rules_RulesInputs L env m phi ==>
  !TT d Deltaa TA rho pw.
    (!ty b. TT <> CL_Expr_forallE ty b) ==>
    (!u. TT <> CL_Expr_sort u) ==>
    CL_Model_Rules_Frame d TT ==>
    CL_Model_CtxOkS L env m phi d Deltaa TT ==>
    CL_Verify_denote m env phi d TT = SOME TA ==>
    CL_Semantics_Sat L Deltaa rho ==>
    CL_Model_LeavesGr L env m phi d TT rho ==>
    CL_Model_WellDenotedTy L rho TA ==>
    CL_typeSortPW (CL_Env_findQ env) TT = SOME pw ==>
    CL_PropWhen_holds phi pw ==>
    L.Mem (CL_Semantics_interp L rho TA) (CL_SetTheory_univ L 0)
Proof
  rpt strip_tac >>
  ‘CL_typeSortPWGo (CL_Env_findQ env) TT TT 0 =
     CL_headTypePW (CL_Env_findQ env) TT 0 (CL_Expr_getAppFn TT) (CL_Expr_numArgs TT)’ by
    (irule CL_typeSortPWGo_eq_head >> simp[]) >>
  fs[CL_typeSortPW_def, CL_Expr_numArgs_eq_length] >>
  ‘CL_Verify_denote m env phi d
       (CL_Expr_mkAppN (CL_Expr_getAppFn TT) (CL_Expr_getAppArgs TT)) = SOME TA’ by
    simp[CL_Expr_mkAppN_getApp] >>
  drule_then strip_assume_tac CL_Verify_denote_mkAppN_inv >>
  ‘!x. MEM x (CL_Expr_getAppArgs TT) ==>
       CL_Model_Rules_Frame d x /\ CL_Model_CtxOkS L env m phi d Deltaa x’ by
    metis_tac[CL_Model_Rules_frame_spine] >>
  ‘!x. MEM x (CL_Expr_getAppArgs TT) ==> CL_Model_LeavesGr L env m phi d x rho’ by
    metis_tac[CL_Model_Rules_leavesGr_spine] >>
  ‘CL_Semantics_WellDenoted L rho TA /\ CL_Semantics_interp L rho TA <> CL_SetTheory_pt L’ by
    metis_tac[CL_Model_WellDenotedTy_def,CL_Model_WellDenotedTy_ne_pt] >>
  gvs[] >> Cases_on ‘CL_Expr_getAppFn TT’ >>
  fs[CL_headTypePW_def,CL_Verify_denote_bvar,CL_Verify_denote_fvar]
  >- (
    drule_then strip_assume_tac CL_residualPW_some_inv >>
    drule_all CL_Model_Rules_fvarHead_facts >>
    strip_tac >>
    gvs[CL_PropWhen_zeronessOf_sound] >>
    ‘L.Mem (CL_Semantics_interp L rho
             (CL_Term_Term_mkAppN (CL_Term_Term_bvar (d - (n + 1))) vs))
           (CL_SetTheory_univ L (CL_Level_eval phi u))’ by
      metis_tac[CL_Model_Rules_typeFormer_mem_univ] >>
    gvs[]
  ) >>
  rename1 ‘CL_Expr_getAppFn TT = CL_Expr_const cn us’ >>
  Cases_on ‘CL_Env_findQ env cn’ >> gvs[] >>
  rename1 ‘CL_Env_findQ env cn = SOME ci’ >>
  Cases_on ‘LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams’ >> gvs[] >>
  Cases_on ‘CL_residualPW (CL_peelPisW (CL_Env_findQ env)
              (LENGTH (CL_Expr_getAppArgs TT)) (CL_ConstantInfo_toConstantVal ci).type)’ >> gvs[] >>
  drule_then strip_assume_tac CL_residualPW_some_inv >>
  fs[GSYM CL_Level_zeronessOf_subst,CL_PropWhen_zeronessOf_sound] >>
  ‘CL_Verify_denote m env phi d (CL_Expr_const cn us) = SOME
     (m cn (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal ci).levelParams us))’ by
    metis_tac[CL_Verify_denote_const] >>
  gvs[] >>
  ‘CL_Model_ConstType L env m phi’ by fs[CL_Model_Rules_RulesInputs_def] >>
  drule_all CL_Model_Rules_constTy_pkg >> strip_tac >>
  qpat_assum ‘CL_Model_ConstType L env m phi’
     (qspecl_then [‘d’,‘cn’,‘ci’,‘us’] mp_tac o REWRITE_RULE [CL_Model_ConstType_def]) >>
  simp[] >> strip_tac >> gvs[] >>
  qabbrev_tac ‘ty = CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal ci).levelParams
                     us (CL_ConstantInfo_toConstantVal ci).type’ >>
  ‘CL_Model_Rules_Frame d ty /\ CL_Model_CtxOkS L env m phi d Deltaa ty /\
   CL_Model_LeavesGr L env m phi d ty rho’ by (
     ‘CL_Expr_fvarLeaves ty = []’ by metis_tac[CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar] >>
     fs[CL_Model_CtxOkS_def,CL_Model_LeavesGr_def] >> metis_tac[CL_Model_Rules_Frame_of_not_hasFvar]) >>
  ‘CL_peelPisW (CL_Env_findQ env) (LENGTH (CL_Expr_getAppArgs TT)) ty =
       SOME (CL_Expr_sort (CL_Level_subst (CL_ConstantInfo_toConstantVal ci).levelParams us u))’ by
      simp[Abbr ‘ty’,CL_peelPisW_instantiateLevelParams,CL_Expr_instantiateLevelParams_def] >>
  ‘L.Mem (CL_Semantics_interp L rho
            (CL_Term_Term_mkAppN (m cn (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal ci).levelParams us)) vs))
         (CL_SetTheory_univ L (CL_Level_eval phi (CL_Level_subst (CL_ConstantInfo_toConstantVal ci).levelParams us u)))’ by
     metis_tac[CL_Model_Rules_typeFormer_mem_univ] >>
  gvs[]
QED
