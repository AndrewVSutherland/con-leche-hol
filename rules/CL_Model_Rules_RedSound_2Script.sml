Theory CL_Model_Rules_RedSound_2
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
  CL_Verify_IotaReduct_1 CL_Verify_Level_1 CL_Verify_Level_2 CL_Verify_Shift_1 CL_Verify_Shift_2
  CL_Kernel_CoreDefs_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CL_Verify_Abstract_1
  CL_Verify_Leaves_1 CL_Verify_Subst_1 CL_Verify_Subst_2 CL_SetTheory_Derive_Graphs_1
  CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1 CL_Verify_Denote_1 CL_Verify_Denote_OpenVars_1
  CL_Verify_Denote_StrLit_1 CL_Verify_EnvWF_1 CL_Verify_InstSpine_1 CL_Verify_StrLitExpr_1 CL_Rules_Rigid_1
  CL_SetTheory_Derive_Sigma_1 CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1
  CL_Verify_Denote_Depth_2 CL_Verify_Denote_Depth_3 CL_Verify_Denote_Lemmas_1 CL_Verify_Denote_Lemmas_2
  CL_Verify_Denote_OpenRevDenote_1 CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2 CL_Verify_Denote_Shift_3
  CL_Verify_EnvPreds_1 CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2 CL_SetModel_TupleTower_1
  CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1 CL_Verify_Denote_Inst_2
  CL_Verify_Denote_Inst_3 CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1 CL_Verify_InferLeaves_2
  CL_Verify_ProjTele_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1
  CL_Semantics_Interp_1 CL_Semantics_BasisOk_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1
  CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Semantics_LitStep_1 CL_Model_Reading_Levels_1
  CL_Model_Reading_Levels_2 CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1 CL_Model_CtxOkKit_1
  CL_Model_CtxOkKit_2 CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1
  CL_Model_Rules_RedSoundKit_1 CL_Model_Rules_RedSoundKit_2 CL_Model_Rules_RedSoundKit_3
  CL_Model_Rules_RedSoundKit_4 CL_Model_Rules_RedSound_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.Red.delta_sound  Model_Rules_RedSound.lean:262 *)
Theorem CL_Model_Rules_Red_delta_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi. CL_Model_Rules_RulesInputs L env m phi ==>
  !d e e'.
    CL_unfoldDefinition env e = SOME e' ==>
    CL_Model_Rules_RedSem L env m phi d e e'
Proof
  metis_tac [CL_Model_Rules_Red_delta_soundU, CL_Model_Rules_RedSemU_cond]
QED

(* Lean: ConLeche.Model.Rules.Red.natLit_soundU  Model_Rules_RedSound.lean:266 *)
Theorem CL_Model_Rules_Red_natLit_soundU:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d n.
    CL_natLitSupported env ==>
    CL_Model_Rules_RedSemU L env m phi d (CL_Expr_lit (CL_Literal_natVal n)) (CL_natLitToConstructor n)
Proof
  rw [CL_Model_Rules_RedSemU_def, CL_Model_Rules_Frame_def,
      CL_Model_Rules_LeavesSub_def, CL_Expr_LeavesBounded_def,
      CL_natLitToConstructor_fvarLeaves, CL_natLitToConstructor_WScoped,
      CL_natLitToConstructor_looseBVars, CL_Model_Rules_denote_natLitToConstructor]
QED

(* Lean: ConLeche.Model.Rules.Red.natLit_sound  Model_Rules_RedSound.lean:279 *)
Theorem CL_Model_Rules_Red_natLit_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d n.
    CL_natLitSupported env ==>
    CL_Model_Rules_RedSem L env m phi d (CL_Expr_lit (CL_Literal_natVal n)) (CL_natLitToConstructor n)
Proof
  metis_tac [CL_Model_Rules_Red_natLit_soundU, CL_Model_Rules_RedSemU_cond]
QED

(* Lean: ConLeche.Model.Rules.Red.strLit_soundU  Model_Rules_RedSound.lean:283 *)
Theorem CL_Model_Rules_Red_strLit_soundU:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d s.
    CL_strLitSupported env ==>
    CL_Model_Rules_RedSemU L env m phi d (CL_Expr_lit (CL_Literal_strVal s)) (CL_strLitToConstructor s)
Proof
  rw [CL_Model_Rules_RedSemU_def, CL_Model_Rules_Frame_def,
      CL_Model_Rules_LeavesSub_def, CL_Expr_LeavesBounded_def,
      CL_strLitToConstructor_fvarLeaves, CL_strLitToConstructor_WScoped,
      CL_strLitToConstructor_looseBVars, CL_Model_Rules_denote_strLitToConstructor]
QED

(* Lean: ConLeche.Model.Rules.Red.strLit_sound  Model_Rules_RedSound.lean:297 *)
Theorem CL_Model_Rules_Red_strLit_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi d s.
    CL_strLitSupported env ==>
    CL_Model_Rules_RedSem L env m phi d (CL_Expr_lit (CL_Literal_strVal s)) (CL_strLitToConstructor s)
Proof
  metis_tac [CL_Model_Rules_Red_strLit_soundU, CL_Model_Rules_RedSemU_cond]
QED

Theorem head_ne_local:
  CL_SetTheory L ==>
  CL_Semantics_interp L sigma (CL_Term_Term_app f a) <> CL_SetTheory_pt L ==>
  CL_Semantics_interp L sigma f <> CL_SetTheory_pt L
Proof
  metis_tac [CL_Semantics_interp_app, CL_SetTheory_app_pt]
QED

(* Lean: ConLeche.Model.Rules.arg_mem_of_head  Model_Rules_RedSound.lean:312 *)
Theorem CL_Model_Rules_arg_mem_of_head:
  !L. CL_SetTheory L ==>
  !sigma f a b N Y.
    CL_Semantics_WellDenoted L sigma (CL_Term_Term_app f a) ==>
    CL_Semantics_interp L sigma (CL_Term_Term_app f a) <> CL_SetTheory_pt L ==>
    L.Mem (CL_Semantics_interp L sigma f) (CL_SetModel_piR L b N Y) ==>
    L.Mem (CL_Semantics_interp L sigma a) N
Proof
  rpt strip_tac >>
  `CL_Semantics_interp L sigma f <> CL_SetTheory_pt L` by
    metis_tac [head_ne_local] >>
  `b <> 0` by (strip_tac >> gvs [] >> metis_tac [CL_SetModel_eq_pt_of_mem_piR_zero]) >>
  `CL_SetModel_piR L b N Y = CL_SetTheory_piSet L N Y` by
    (irule CL_SetModel_piR_pos >> simp []) >>
  `CL_SetModel_AppliesTo L (CL_Semantics_interp L sigma f) (CL_Semantics_interp L sigma a)` by
    metis_tac [CL_Semantics_WellDenoted_app] >>
  qspecl_then [`L`, `N`, `CL_Semantics_interp L sigma f`,
               `CL_Semantics_interp L sigma a`, `Y`] mp_tac CL_SetModel_AppliesTo_mem >>
  fs []
QED

Theorem rawNatLit_shape_local:
  !w n. CL_rawNatLitQ w = SOME n ==>
    w = CL_Expr_lit (CL_Literal_natVal n) \/
    (w = CL_Expr_const CL_natZeroName [] /\ n = 0)
Proof
  Cases >> simp [CL_rawNatLitQ_def] >> rpt gen_tac
  >- (rename1 `CL_rawNatLitQ (CL_Expr_const c us) = SOME n ==> _` >>
      Cases_on `us` >> simp [CL_rawNatLitQ_def] >> rw [] >> gvs [])
  >- (rename1 `CL_rawNatLitQ (CL_Expr_lit lit) = SOME n ==> _` >>
      Cases_on `lit` >> simp [CL_rawNatLitQ_def])
QED

(* Lean: ConLeche.Model.Rules.rawNatLit_facts  Model_Rules_RedSound.lean:328 *)
Theorem CL_Model_Rules_rawNatLit_facts:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi. CL_Model_Rules_RulesInputs L env m phi ==>
    CL_natLitSupported env ==>
    !d w n. CL_rawNatLitQ w = SOME n ==>
    !wa. CL_Verify_denote m env phi d w = SOME wa ==>
    !sigma. CL_Semantics_WellDenoted L sigma wa /\
      L.Mem (CL_Semantics_interp L sigma wa)
        (CL_Semantics_interp L sigma (m CL_natName (CL_Level_substFn phi [] [])))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Verify_denote m env phi d (CL_Expr_lit (CL_Literal_natVal n)) = SOME wa` by
    (drule rawNatLit_shape_local >> strip_tac >> gvs [] >>
     metis_tac [CL_Model_Rules_denote_natLitToConstructor, CL_natLitToConstructor_def]) >>
  fs [CL_Verify_denote_def] >>
  fs [CL_Model_Rules_RulesInputs_def, CL_Model_NatHeads_def, CL_Model_EnvModel_def] >>
  metis_tac [CL_Semantics_natLit_factsAV]
QED

Theorem frame_app_local:
  CL_Model_Rules_Frame d (CL_Expr_app f a) <=>
  CL_Model_Rules_Frame d f /\ CL_Model_Rules_Frame d a
Proof
  simp [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def,
        CL_Expr_looseBVarsBounded_def, CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def] >>
  metis_tac []
QED

Theorem frame_atomics_local:
  (CL_Model_Rules_Frame d (CL_Expr_lit lit) /\
   CL_Model_Rules_LeavesSub (CL_Expr_lit lit) e) /\
  (CL_Model_Rules_Frame d (CL_Expr_const c us) /\
   CL_Model_Rules_LeavesSub (CL_Expr_const c us) e)
Proof
  simp [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def,
        CL_Expr_looseBVarsBounded_def, CL_Expr_LeavesBounded_def,
        CL_Model_Rules_LeavesSub_def, CL_Expr_fvarLeaves_def]
QED

Theorem app_interp_congr_local:
  CL_SetTheory L ==>
  CL_Semantics_interp L sigma f = CL_Semantics_interp L sigma f' ==>
  CL_Semantics_interp L sigma a = CL_Semantics_interp L sigma a' ==>
  CL_Semantics_interp L sigma (CL_Term_Term_app f a) =
  CL_Semantics_interp L sigma (CL_Term_Term_app f' a')
Proof
  rw [CL_Semantics_interp_app]
QED

Theorem nat_member_eq_local:
  CL_SetTheory L ==> CL_SetTheory_IsTy L N ==>
  L.Mem a N ==> L.Mem w N ==>
  (a <> CL_SetTheory_pt L ==> a = w) ==> a = w
Proof
  metis_tac [CL_SetTheory_IsTy_eq_of_ne_pt]
QED

Theorem red_sem_use_local:
  CL_Model_Rules_RedSem L env m phi d e w ==>
  CL_Model_Rules_Frame d e ==>
  CL_Model_CtxOkS L env m phi d Deltaa e ==>
  CL_Verify_denote m env phi d e = SOME ea ==>
  ?wa. CL_Verify_denote m env phi d w = SOME wa /\
       !rho. CL_Semantics_Sat L Deltaa rho ==>
             CL_Model_LeavesGr L env m phi d e rho ==>
             CL_Semantics_WellDenoted L rho ea ==>
             CL_Semantics_interp L rho ea <> CL_SetTheory_pt L ==>
             CL_Semantics_interp L rho ea = CL_Semantics_interp L rho wa
Proof
  rw [CL_Model_Rules_RedSem_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.Rules.Red.natSucc_sound  Model_Rules_RedSound.lean:356 *)
Theorem CL_Model_Rules_Red_natSucc_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi. CL_Model_Rules_RulesInputs L env m phi ==>
  !d a w n.
    CL_natLitSupported env ==>
    CL_Model_Rules_RedSem L env m phi d a w ==>
    CL_rawNatLitQ w = SOME n ==>
    CL_Model_Rules_RedSem L env m phi d (CL_Expr_app (CL_Expr_const CL_natSuccName []) a)
      (CL_Expr_lit (CL_Literal_natVal (n + 1)))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  simp [CL_Model_Rules_RedSem_def, frame_app_local, frame_atomics_local] >>
  rpt strip_tac >>
  drule CL_Verify_denote_app_inv >> strip_tac >>
  `CL_Verify_denote m env phi d (CL_Expr_const CL_natSuccName []) =
   SOME (m CL_natSuccName (CL_Level_substFn phi [] []))` by
    metis_tac [CL_Model_Rules_denoteNatSuccConst] >>
  gvs [] >> rename1 `CL_Verify_denote m env phi d a = SOME aa` >>
  `CL_Model_CtxOkS L env m phi d Deltaa a` by metis_tac [CL_Model_CtxOkS_app_arg] >>
  drule_all red_sem_use_local >> strip_tac >>
  rename1 `CL_Verify_denote m env phi d w = SOME wa` >>
  `CL_Verify_denote m env phi d (CL_Expr_app (CL_Expr_const CL_natSuccName []) w) =
   SOME (CL_Term_Term_app (m CL_natSuccName (CL_Level_substFn phi [] [])) wa)` by
    simp [CL_Verify_denote_app] >>
  `CL_Model_Rules_NatSuccRow L env m phi` by fs [CL_Model_Rules_RulesInputs_def] >>
  qpat_x_assum `CL_Model_Rules_NatSuccRow L env m phi`
    (mp_tac o REWRITE_RULE [CL_Model_Rules_NatSuccRow_def]) >>
  disch_then (qspecl_then [`d`, `w`, `n`, `CL_Term_Term_app (m CL_natSuccName (CL_Level_substFn phi [] [])) wa`] mp_tac) >>
  simp [] >> strip_tac >> qexists_tac `ra` >> simp [] >>
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Semantics_WellDenoted L rho wa /\
   L.Mem (CL_Semantics_interp L rho wa)
     (CL_Semantics_interp L rho (m CL_natName (CL_Level_substFn phi [] [])))` by
    metis_tac [CL_Model_Rules_rawNatLit_facts] >>
  `CL_Model_NatHeads L env m phi` by fs [CL_Model_Rules_RulesInputs_def] >>
  qpat_x_assum `CL_Model_NatHeads L env m phi`
    (mp_tac o REWRITE_RULE [CL_Model_NatHeads_def]) >>
  simp [] >> disch_then (qspec_then `rho` strip_assume_tac) >>
  `L.Mem (CL_Semantics_interp L rho aa)
     (CL_Semantics_interp L rho (m CL_natName (CL_Level_substFn phi [] [])))` by
    metis_tac [CL_Model_Rules_arg_mem_of_head] >>
  `CL_Model_LeavesGr L env m phi d a rho` by metis_tac [CL_Model_LeavesGr_app_arg] >>
  `CL_Semantics_WellDenoted L rho aa /\
   CL_Semantics_WellDenoted L rho (m CL_natSuccName (CL_Level_substFn phi [] []))` by
    metis_tac [CL_Semantics_WellDenoted_app] >>
  `CL_Semantics_interp L rho aa = CL_Semantics_interp L rho wa` by
    metis_tac [nat_member_eq_local] >>
  `CL_Semantics_WellDenoted L rho (CL_Term_Term_app (m CL_natSuccName (CL_Level_substFn phi [] [])) wa)` by
    metis_tac [CL_Model_Rules_appCongrV] >>
  metis_tac [app_interp_congr_local]
QED

Theorem denote_const_stored_local:
  CL_Verify_denote m env phi d (CL_Expr_const c []) = SOME ca ==>
  IS_SOME (CL_Env_findQ env c)
Proof
  Cases_on `CL_Env_findQ env c` >> simp [CL_Verify_denote_def]
QED

(* Lean: ConLeche.Model.Rules.Red.natOp_sound  Model_Rules_RedSound.lean:391 *)
Theorem CL_Model_Rules_Red_natOp_sound:
  !L. CL_SetTheory L ==>
  !env m. CL_Model_EnvModel L env m ==>
  !phi. CL_Model_Rules_RulesInputs L env m phi ==>
  !d c a wa b wb r n1 n2.
    MEM c CL_Rules_natBinOpNames ==>
    CL_Model_Rules_RedSem L env m phi d a wa ==>
    CL_rawNatLitQ wa = SOME n1 ==>
    CL_Model_Rules_RedSem L env m phi d b wb ==>
    CL_rawNatLitQ wb = SOME n2 ==>
    CL_natOpResult c n1 n2 = SOME r ==>
    CL_Model_Rules_RedSem L env m phi d (CL_Expr_app (CL_Expr_app (CL_Expr_const c []) a) b) r
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  simp [CL_Model_Rules_RedSem_def, frame_app_local, frame_atomics_local] >>
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `_ /\ _` strip_assume_tac >>
  `CL_Model_Rules_Frame d r /\
   CL_Model_Rules_LeavesSub r (CL_Expr_app (CL_Expr_app (CL_Expr_const c []) a) b)` by
    (drule CL_natOpResult_shape >> strip_tac >> simp [frame_atomics_local]) >>
  simp [] >>
  drule CL_Verify_denote_app_inv >> strip_tac >>
  rename1 `CL_Verify_denote m env phi d b = SOME ba` >>
  qpat_x_assum `CL_Verify_denote m env phi d (CL_Expr_app (CL_Expr_const c []) a) = SOME _`
    (fn th => assume_tac th >> strip_assume_tac (MATCH_MP CL_Verify_denote_app_inv th)) >>
  rename1 `CL_Verify_denote m env phi d a = SOME aa` >>
  rename1 `CL_Verify_denote m env phi d (CL_Expr_const c []) = SOME ca` >>
  `IS_SOME (CL_Env_findQ env c)` by metis_tac [denote_const_stored_local] >>
  `CL_Model_CtxOkS L env m phi d Deltaa (CL_Expr_app (CL_Expr_const c []) a)` by
    metis_tac [CL_Model_CtxOkS_app_fn] >>
  `CL_Model_CtxOkS L env m phi d Deltaa a` by metis_tac [CL_Model_CtxOkS_app_arg] >>
  `CL_Model_CtxOkS L env m phi d Deltaa b` by metis_tac [CL_Model_CtxOkS_app_arg] >>
  qpat_x_assum `CL_Model_Rules_RedSem L env m phi d a wa`
    (drule_all o MATCH_MP red_sem_use_local) >> strip_tac >>
  rename1 `CL_Verify_denote m env phi d wa = SOME waA` >>
  qpat_x_assum `CL_Model_Rules_RedSem L env m phi d b wb`
    (drule_all o MATCH_MP red_sem_use_local) >> strip_tac >>
  rename1 `CL_Verify_denote m env phi d wb = SOME wbA` >>
  `CL_Model_Rules_NatOpHead L env m phi /\ CL_Model_Rules_NatOpRow L env m phi /\
   CL_Model_NatHeads L env m phi` by fs [CL_Model_Rules_RulesInputs_def] >>
  qpat_x_assum `CL_Model_Rules_NatOpHead L env m phi`
    (mp_tac o Q.SPEC `c` o REWRITE_RULE [CL_Model_Rules_NatOpHead_def]) >>
  simp [] >> disch_then strip_assume_tac >>
  `CL_Verify_denote m env phi d (CL_Expr_app (CL_Expr_app (CL_Expr_const c []) wa) wb) =
   SOME (CL_Term_Term_app (CL_Term_Term_app ca waA) wbA)` by
    simp [CL_Verify_denote_app] >>
  qpat_x_assum `CL_Model_Rules_NatOpRow L env m phi`
    (mp_tac o Q.SPECL [`d`, `c`, `wa`, `wb`, `r`, `n1`, `n2`,
                      `CL_Term_Term_app (CL_Term_Term_app ca waA) wbA`] o
     REWRITE_RULE [CL_Model_Rules_NatOpRow_def]) >>
  simp [] >> strip_tac >> qexists_tac `ra` >> simp [] >>
  rpt (gen_tac ORELSE disch_tac) >>
  qabbrev_tac `N = CL_Semantics_interp L rho (m CL_natName (CL_Level_substFn phi [] []))` >>
  `CL_Semantics_WellDenoted L rho waA /\ L.Mem (CL_Semantics_interp L rho waA) N` by
    (qunabbrev_tac `N` >> metis_tac [CL_Model_Rules_rawNatLit_facts]) >>
  `CL_Semantics_WellDenoted L rho wbA /\ L.Mem (CL_Semantics_interp L rho wbA) N` by
    (qunabbrev_tac `N` >> metis_tac [CL_Model_Rules_rawNatLit_facts]) >>
  `CL_SetTheory_IsTy L N` by (qunabbrev_tac `N` >> fs [CL_Model_NatHeads_def]) >>
  `?b1 b2 X. L.Mem (CL_Semantics_interp L rho ca)
     (CL_SetModel_piR L b1 N (\x. CL_SetModel_piR L b2 N (\y. X)))` by
    (qunabbrev_tac `N` >> metis_tac []) >>
  `CL_Semantics_interp L rho (CL_Term_Term_app ca aa) <> CL_SetTheory_pt L` by
    metis_tac [head_ne_local] >>
  `CL_Semantics_interp L rho ca <> CL_SetTheory_pt L` by
    metis_tac [head_ne_local] >>
  `b1 <> 0` by (strip_tac >> gvs [] >> metis_tac [CL_SetModel_eq_pt_of_mem_piR_zero]) >>
  `CL_Semantics_WellDenoted L rho (CL_Term_Term_app ca aa) /\
   CL_Semantics_WellDenoted L rho ca /\ CL_Semantics_WellDenoted L rho aa /\
   CL_Semantics_WellDenoted L rho ba` by metis_tac [CL_Semantics_WellDenoted_app] >>
  `L.Mem (CL_Semantics_interp L rho aa) N` by metis_tac [CL_Model_Rules_arg_mem_of_head] >>
  `L.Mem (CL_Semantics_interp L rho (CL_Term_Term_app ca aa))
     (CL_SetModel_piR L b2 N (\y. X))` by
    (simp [CL_Semantics_interp_app] >>
     drule_all CL_SetModel_app_mem_piR_pos >> simp []) >>
  `L.Mem (CL_Semantics_interp L rho ba) N` by metis_tac [CL_Model_Rules_arg_mem_of_head] >>
  `CL_Model_LeavesGr L env m phi d (CL_Expr_app (CL_Expr_const c []) a) rho` by
    metis_tac [CL_Model_LeavesGr_app_fn] >>
  `CL_Model_LeavesGr L env m phi d a rho` by metis_tac [CL_Model_LeavesGr_app_arg] >>
  `CL_Model_LeavesGr L env m phi d b rho` by metis_tac [CL_Model_LeavesGr_app_arg] >>
  `CL_Semantics_interp L rho aa = CL_Semantics_interp L rho waA` by
    metis_tac [nat_member_eq_local] >>
  `CL_Semantics_interp L rho ba = CL_Semantics_interp L rho wbA` by
    metis_tac [nat_member_eq_local] >>
  `CL_Semantics_interp L rho (CL_Term_Term_app ca aa) =
   CL_Semantics_interp L rho (CL_Term_Term_app ca waA)` by
    metis_tac [app_interp_congr_local] >>
  `CL_Semantics_WellDenoted L rho (CL_Term_Term_app ca waA)` by
    metis_tac [CL_Model_Rules_appCongrV] >>
  `CL_Semantics_WellDenoted L rho (CL_Term_Term_app (CL_Term_Term_app ca waA) wbA)` by
    metis_tac [CL_Model_Rules_appCongrV] >>
  metis_tac [app_interp_congr_local]
QED
