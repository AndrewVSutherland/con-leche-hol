Theory CL_Model_Rules_RedSoundKit_1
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
  CL_Verify_Denote_Depth_3 CL_Verify_Denote_Lemmas_1 CL_Verify_Denote_Lemmas_2 CL_Verify_Denote_OpenRevDenote_1
  CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2 CL_Verify_Denote_Shift_3 CL_Verify_EnvPreds_1
  CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2 CL_SetModel_TupleTower_1 CL_SetTheory_Derive_Univ_1
  CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1 CL_Verify_Denote_Inst_2 CL_Verify_Denote_Inst_3
  CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1 CL_Verify_InferLeaves_2 CL_Verify_ProjTele_1
  CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1 CL_Semantics_Interp_1
  CL_Semantics_BasisOk_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1
  CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Model_Reading_Levels_1 CL_Model_Reading_Levels_2
  CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1 CL_Model_CtxOkKit_1 CL_Model_CtxOkKit_2
  CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.zeta_syntax  Model_Rules_RedSoundKit.lean:65 *)
Theorem CL_Model_Rules_zeta_syntax:
  !L env phi m d ty v body va ba.
    CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
    CL_Model_Rules_Frame d (CL_Expr_letE ty v body) ==>
    CL_Verify_denote m env phi d v = SOME va ==>
    CL_Verify_denote m env phi (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0) = SOME ba ==>
    CL_Model_Rules_Frame d (CL_Expr_instantiate1 body v 0) /\ CL_Model_Rules_LeavesSub (CL_Expr_instantiate1 body v 0) (CL_Expr_letE ty v body) /\
    CL_Verify_denote m env phi d (CL_Expr_instantiate1 body v 0) = SOME (CL_Term_Term_inst ba va 0)
Proof
  rpt gen_tac >> rpt disch_tac >>
  qpat_x_assum `CL_Model_Rules_Frame _ _` mp_tac >>
  simp[CL_Model_Rules_Frame_def, CL_Expr_WScoped_def,
       CL_Expr_looseBVarsBounded_def] >> strip_tac >>
  `CL_Model_Rules_LeavesSub (CL_Expr_instantiate1 body v 0) (CL_Expr_letE ty v body)` by
    (rw[CL_Model_Rules_LeavesSub_def, CL_Expr_fvarLeaves_def] >>
     metis_tac[CL_Expr_fvarLeaves_instantiate1]) >>
  rpt conj_tac
  >- metis_tac[CL_Expr_WScoped_instantiate1_gen]
  >- (qspec_then `v` mp_tac CL_Expr_looseBVarsBounded_instantiate1_gen >>
      simp[] >> disch_then (qspecl_then [`body`,`0`] mp_tac) >> simp[])
  >- metis_tac[CL_Expr_LeavesBounded_def, CL_Model_Rules_LeavesSub_def]
  >- (first_assum ACCEPT_TAC) >>
  `!n psi k. CL_Term_Term_liftN 1 (m n psi) k = m n psi` by
    metis_tac[CL_Model_EnvModel_acval_closed] >>
  `!n psi y k. CL_Term_Term_inst (m n psi) y k = m n psi` by
    metis_tac[CL_Model_acval_inst_self] >>
  `CL_Expr_fvarsBelow d body` by metis_tac[CL_Expr_WScoped_fvarsBelow] >>
  drule_all (Q.SPECL [`env`,`phi`,`m`] CL_Verify_denote_beta) >>
  disch_then (qspecl_then [`ty`,`0`] mp_tac) >> simp[]
QED

(* Lean: ConLeche.Model.Rules.letE_val_frame  Model_Rules_RedSoundKit.lean:89 *)
Theorem CL_Model_Rules_letE_val_frame:
  !d ty v body. CL_Model_Rules_Frame d (CL_Expr_letE ty v body) ==>
    CL_Model_Rules_Frame d v /\ CL_Model_Rules_LeavesSub v (CL_Expr_letE ty v body)
Proof
  rw[CL_Model_Rules_Frame_def, CL_Expr_WScoped_def,
     CL_Expr_looseBVarsBounded_def, CL_Expr_LeavesBounded_def,
     CL_Model_Rules_LeavesSub_def, CL_Expr_fvarLeaves_def] >>
  metis_tac[]
QED

(* Lean: ConLeche.Model.Rules.denoteNatZeroConst  Model_Rules_RedSoundKit.lean:102 *)
Theorem CL_Model_Rules_denoteNatZeroConst:
  !env phi acval. CL_natLitSupported env ==>
    !d. CL_Verify_denote acval env phi d (CL_Expr_const CL_natZeroName []) = SOME (acval CL_natZeroName (CL_Level_substFn phi [] []))
Proof
  rw[CL_natLitSupported_def] >>
  Cases_on `CL_Env_findQ env CL_natZeroName` >> fs[CL_natZeroOk_def] >>
  Cases_on `x` >> fs[CL_natZeroOk_def, CL_ConstantInfo_toConstantVal_def,
                      CL_Verify_denote_def, listTheory.NULL_EQ]
QED

(* Lean: ConLeche.Model.Rules.denoteNatSuccConst  Model_Rules_RedSoundKit.lean:121 *)
Theorem CL_Model_Rules_denoteNatSuccConst:
  !env phi acval. CL_natLitSupported env ==>
    !d. CL_Verify_denote acval env phi d (CL_Expr_const CL_natSuccName []) = SOME (acval CL_natSuccName (CL_Level_substFn phi [] []))
Proof
  rw[CL_natLitSupported_def] >>
  Cases_on `CL_Env_findQ env CL_natSuccName` >> fs[CL_natSuccOk_def] >>
  Cases_on `x` >> fs[CL_natSuccOk_def, CL_ConstantInfo_toConstantVal_def,
                      CL_Verify_denote_def, listTheory.NULL_EQ]
QED

(* Lean: ConLeche.Model.Rules.denote_natLitToConstructor  Model_Rules_RedSoundKit.lean:140 *)
Theorem CL_Model_Rules_denote_natLitToConstructor:
  !env phi acval. CL_natLitSupported env ==>
    !d n. CL_Verify_denote acval env phi d (CL_natLitToConstructor n) =
          CL_Verify_denote acval env phi d (CL_Expr_lit (CL_Literal_natVal n))
Proof
  rpt strip_tac >> Cases_on `n` >>
  simp[CL_natLitToConstructor_def, CL_Verify_denote_app, CL_Verify_denote_natLit,
       CL_Model_Rules_denoteNatZeroConst, CL_Model_Rules_denoteNatSuccConst,
       CL_Verify_natLitT_def]
QED

(* Lean: ConLeche.Model.Rules.denoteConstNolevels  Model_Rules_RedSoundKit.lean:156 *)
Theorem CL_Model_Rules_denoteConstNolevels:
  !env phi acval c ci. CL_Env_findQ env c = SOME ci ==>
    (CL_ConstantInfo_toConstantVal ci).levelParams = [] ==>
    !d. CL_Verify_denote acval env phi d (CL_Expr_const c []) = SOME (acval c (CL_Level_substFn phi [] []))
Proof
  rw[CL_Verify_denote_def]
QED

(* Lean: ConLeche.Model.Rules.denoteNilTerm  Model_Rules_RedSoundKit.lean:164 *)
Theorem CL_Model_Rules_denoteNilTerm:
  !env phi acval. CL_strLitSupported env ==>
    !d. CL_Verify_denote acval env phi d (CL_Expr_app (CL_Expr_const CL_listNilName [CL_Level_zero]) (CL_Expr_const CL_charName [])) =
        SOME (CL_Term_Term_app (acval CL_listNilName (CL_Level_substFn phi (CL_Verify_levelParamsAt env CL_listNilName) [CL_Level_zero])) (acval CL_charName (CL_Level_substFn phi [] [])))
Proof
  rpt strip_tac >>
  drule CL_Verify_listNil_shape >> strip_tac >>
  drule CL_Verify_char_shape >> strip_tac >>
  simp[CL_Verify_denote_app, CL_Verify_denote_def, CL_Verify_levelParamsAt_def]
QED

(* Lean: ConLeche.Model.Rules.denoteConsTerm  Model_Rules_RedSoundKit.lean:182 *)
Theorem CL_Model_Rules_denoteConsTerm:
  !env phi acval. CL_strLitSupported env ==>
    !d. CL_Verify_denote acval env phi d (CL_Expr_app (CL_Expr_const CL_listConsName [CL_Level_zero]) (CL_Expr_const CL_charName [])) =
        SOME (CL_Term_Term_app (acval CL_listConsName (CL_Level_substFn phi (CL_Verify_levelParamsAt env CL_listConsName) [CL_Level_zero])) (acval CL_charName (CL_Level_substFn phi [] [])))
Proof
  rpt strip_tac >>
  drule CL_Verify_listCons_shape >> strip_tac >>
  drule CL_Verify_char_shape >> strip_tac >>
  simp[CL_Verify_denote_app, CL_Verify_denote_def, CL_Verify_levelParamsAt_def]
QED

(* Lean: ConLeche.Model.Rules.denoteStrLitList  Model_Rules_RedSoundKit.lean:200 *)
Theorem CL_Model_Rules_denoteStrLitList:
  !env phi acval. CL_strLitSupported env ==>
    !d cs. CL_Verify_denote acval env phi d (CL_strLitList cs) =
      SOME (CL_Verify_charListT
        (CL_Term_Term_app (acval CL_listNilName (CL_Level_substFn phi (CL_Verify_levelParamsAt env CL_listNilName) [CL_Level_zero])) (acval CL_charName (CL_Level_substFn phi [] [])))
        (CL_Term_Term_app (acval CL_listConsName (CL_Level_substFn phi (CL_Verify_levelParamsAt env CL_listConsName) [CL_Level_zero])) (acval CL_charName (CL_Level_substFn phi [] [])))
        (acval CL_charOfNatName (CL_Level_substFn phi [] [])) (acval CL_natZeroName (CL_Level_substFn phi [] [])) (acval CL_natSuccName (CL_Level_substFn phi [] [])) cs)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  `CL_natLitSupported env` by fs[CL_strLitSupported_def] >>
  drule CL_Verify_charOfNat_shape >> strip_tac >>
  `CL_Verify_denote acval env phi d (CL_Expr_const CL_charOfNatName []) =
     SOME (acval CL_charOfNatName (CL_Level_substFn phi [] []))` by
    metis_tac[CL_Model_Rules_denoteConstNolevels] >>
  Induct_on `cs` >> simp[GSYM CL_strLitList_foldr, CL_Verify_charListT_def] >-
    simp[CL_Model_Rules_denoteNilTerm] >>
  strip_tac >> fs[GSYM CL_strLitList_foldr] >>
  simp[CL_Verify_denote_app, CL_Model_Rules_denoteConsTerm, CL_Verify_denote_natLit]
QED

(* Lean: ConLeche.Model.Rules.denote_strLitToConstructor  Model_Rules_RedSoundKit.lean:232 *)
Theorem CL_Model_Rules_denote_strLitToConstructor:
  !env phi acval. CL_strLitSupported env ==>
    !d s. CL_Verify_denote acval env phi d (CL_strLitToConstructor s) =
          CL_Verify_denote acval env phi d (CL_Expr_lit (CL_Literal_strVal s))
Proof
  rpt strip_tac >>
  drule CL_Verify_stringOfList_shape >> strip_tac >>
  simp[CL_strLitToConstructor_eq, CL_Verify_denote_app,
       CL_Model_Rules_denoteStrLitList, CL_Verify_denote_strLit] >>
  simp[CL_Verify_denote_def]
QED

(* Lean: ConLeche.Model.Rules.frame_atom  Model_Rules_RedSoundKit.lean:246 *)
Theorem CL_Model_Rules_frame_atom:
  !d e. CL_Expr_fvarLeaves e = [] ==> CL_Expr_WScoped d e ==> CL_Expr_looseBVarsBounded 0 e ==>
    CL_Model_Rules_Frame d e /\ (!x. CL_Model_Rules_LeavesSub e x)
Proof
  rw[CL_Model_Rules_Frame_def, CL_Expr_LeavesBounded_def, CL_Model_Rules_LeavesSub_def]
QED

(* Lean: ConLeche.Model.Rules.appCongrV  Model_Rules_RedSoundKit.lean:253 *)
Theorem CL_Model_Rules_appCongrV:
  !L sigma f a f' a'. CL_SetTheory L ==>
    CL_Semantics_interp L sigma f = CL_Semantics_interp L sigma f' ==> CL_Semantics_interp L sigma a = CL_Semantics_interp L sigma a' ==>
    CL_Semantics_WellDenoted L sigma f' ==> CL_Semantics_WellDenoted L sigma a' ==> CL_Semantics_WellDenoted L sigma (CL_Term_Term_app f a) ==>
    CL_Semantics_WellDenoted L sigma (CL_Term_Term_app f' a')
Proof
  rpt gen_tac >> strip_tac >> simp[CL_Semantics_WellDenoted_app] >>
  metis_tac[]
QED

(* Lean: ConLeche.Model.Rules.ProjAV.hoist  Model_Rules_RedSoundKit.lean:270 *)
Theorem CL_Model_Rules_ProjAV_hoist:
  !L i e sigma. CL_SetTheory L ==> CL_Semantics_WellDenoted L sigma (CL_Verify_projNV i e) ==> CL_Semantics_WellDenoted L sigma e
Proof
  gen_tac >> Induct_on `i` >> simp[CL_Verify_projNV_def] >-
    metis_tac[CL_Semantics_WellDenoted_fst] >>
  metis_tac[CL_Semantics_WellDenoted_snd]
QED

(* Lean: ConLeche.Model.Rules.ProjAV.congr  Model_Rules_RedSoundKit.lean:278 *)
Theorem CL_Model_Rules_ProjAV_congr:
  !L i e e' sigma. CL_SetTheory L ==>
    CL_Semantics_interp L sigma e = CL_Semantics_interp L sigma e' ==> CL_Semantics_WellDenoted L sigma e' ==>
    CL_Semantics_WellDenoted L sigma (CL_Verify_projNV i e) ==> CL_Semantics_WellDenoted L sigma (CL_Verify_projNV i e')
Proof
  gen_tac >> Induct_on `i`
  >- (rpt gen_tac >> strip_tac >> simp[CL_Verify_projNV_def, CL_Semantics_WellDenoted_fst] >>
      rpt strip_tac >> simp[]) >>
  rpt gen_tac >> simp[CL_Verify_projNV_def] >> rpt strip_tac >>
  `CL_Semantics_WellDenoted L sigma (CL_Term_Term_snd e)` by
    (qspecl_then [`L`,`i`,`CL_Term_Term_snd e`,`sigma`] mp_tac CL_Model_Rules_ProjAV_hoist >> simp[]) >>
  `CL_Semantics_WellDenoted L sigma (CL_Term_Term_snd e')` by
    (qpat_x_assum `CL_Semantics_WellDenoted _ _ (CL_Term_Term_snd e)` mp_tac >>
     simp[CL_Semantics_WellDenoted_snd]) >>
  first_x_assum (qspecl_then [`CL_Term_Term_snd e`,`CL_Term_Term_snd e'`,`sigma`] mp_tac) >>
  simp[CL_Semantics_interp_def]
QED
