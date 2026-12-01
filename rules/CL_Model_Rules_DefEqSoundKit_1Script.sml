Theory CL_Model_Rules_DefEqSoundKit_1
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
  CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1 CL_Model_Rules_RedSoundKit_1
  CL_Model_Rules_RedSoundKit_2 CL_Model_Rules_RedSoundKit_3 CL_Model_Rules_RedSoundKit_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.Frame.app_fn  Model_Rules_DefEqSoundKit.lean:43 *)
Theorem CL_Model_Rules_Frame_app_fn:
  !d f x. CL_Model_Rules_Frame d (CL_Expr_app f x) ==> CL_Model_Rules_Frame d f
Proof
  simp [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
       CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.Rules.Frame.app_arg  Model_Rules_DefEqSoundKit.lean:50 *)
Theorem CL_Model_Rules_Frame_app_arg:
  !d f x. CL_Model_Rules_Frame d (CL_Expr_app f x) ==> CL_Model_Rules_Frame d x
Proof
  simp [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
       CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.Rules.Frame.proj_arg  Model_Rules_DefEqSoundKit.lean:57 *)
Theorem CL_Model_Rules_Frame_proj_arg:
  !d s i e. CL_Model_Rules_Frame d (CL_Expr_proj s i e) ==> CL_Model_Rules_Frame d e
Proof
  simp [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
       CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def, MEM_APPEND]
QED

(* Lean: ConLeche.Model.Rules.Frame.open_body  Model_Rules_DefEqSoundKit.lean:64 *)
Theorem CL_Model_Rules_Frame_open_body:
  !d ty' bd.
    CL_Model_Rules_Frame d ty' ==>
    CL_Expr_WScoped d bd ==>
    CL_Expr_looseBVarsBounded 1 bd ==>
    CL_Expr_LeavesBounded bd ==>
    CL_Model_Rules_Frame (d + 1) (CL_Expr_instantiate1 bd (CL_Expr_fvar d ty') 0)
Proof
  rpt gen_tac >> simp [CL_Model_Rules_Frame_def, CL_Expr_LeavesBounded_def] >>
  strip_tac >> rpt (disch_tac) >> rpt conj_tac
  >- metis_tac [CL_Expr_WScoped_instantiate1]
  >- (irule CL_looseBVarsBounded_instantiate1 >> simp [])
  >> rpt strip_tac >> drule CL_Expr_fvarLeaves_instantiate1 >>
  simp [CL_Expr_fvarLeaves_def] >> metis_tac [SND]
QED

(* Lean: ConLeche.Model.Rules.Frame.forallE_ty  Model_Rules_DefEqSoundKit.lean:79 *)
Theorem CL_Model_Rules_Frame_forallE_ty:
  !d ty bd. CL_Model_Rules_Frame d (CL_Expr_forallE ty bd) ==> CL_Model_Rules_Frame d ty
Proof
  simp [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
       CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.Rules.Frame.forallE_open  Model_Rules_DefEqSoundKit.lean:86 *)
Theorem CL_Model_Rules_Frame_forallE_open:
  !d ty bd ty'.
    CL_Model_Rules_Frame d (CL_Expr_forallE ty bd) ==>
    CL_Model_Rules_Frame d ty' ==>
    CL_Model_Rules_Frame (d + 1) (CL_Expr_instantiate1 bd (CL_Expr_fvar d ty') 0)
Proof
  rpt strip_tac >> irule CL_Model_Rules_Frame_open_body >>
  fs [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
       CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.Rules.Frame.lam_ty  Model_Rules_DefEqSoundKit.lean:96 *)
Theorem CL_Model_Rules_Frame_lam_ty:
  !d ty bd. CL_Model_Rules_Frame d (CL_Expr_lam ty bd) ==> CL_Model_Rules_Frame d ty
Proof
  simp [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
       CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.Rules.Frame.lam_open  Model_Rules_DefEqSoundKit.lean:103 *)
Theorem CL_Model_Rules_Frame_lam_open:
  !d ty bd ty'.
    CL_Model_Rules_Frame d (CL_Expr_lam ty bd) ==>
    CL_Model_Rules_Frame d ty' ==>
    CL_Model_Rules_Frame (d + 1) (CL_Expr_instantiate1 bd (CL_Expr_fvar d ty') 0)
Proof
  rpt strip_tac >> irule CL_Model_Rules_Frame_open_body >>
  fs [CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
       CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.Rules.Frame.of_not_hasFvar  Model_Rules_DefEqSoundKit.lean:113 *)
Theorem CL_Model_Rules_Frame_of_not_hasFvar:
  !d e. ~CL_Expr_hasFvar e ==> CL_Expr_looseBVarsBounded 0 e ==> CL_Model_Rules_Frame d e
Proof
  simp [CL_Model_Rules_Frame_def] >>
  metis_tac [CL_Expr_LeavesBounded_of_not_hasFvar, CL_Expr_WScoped_of_not_hasFvar]
QED

(* Lean: ConLeche.Model.Rules.denote_open_rename  Model_Rules_DefEqSoundKit.lean:119 *)
Theorem CL_Model_Rules_denote_open_rename:
  !env phi acval d bd ty ty' ba.
    CL_Verify_denote acval env phi (d + 1) (CL_Expr_instantiate1 bd (CL_Expr_fvar d ty) 0) = SOME ba ==>
    CL_Verify_denote acval env phi (d + 1) (CL_Expr_instantiate1 bd (CL_Expr_fvar d ty') 0) = SOME ba
Proof
  rpt strip_tac >>
  `CL_Expr_ErasedEq (CL_Expr_instantiate1 bd (CL_Expr_fvar d ty') 0)
                    (CL_Expr_instantiate1 bd (CL_Expr_fvar d ty) 0)` by
    (irule CL_Expr_ErasedEq_instantiate1 >> simp [CL_Expr_ErasedEq_rfl, CL_Expr_ErasedEq_def]) >>
  metis_tac [CL_Verify_denote_erasedEq]
QED

(* Lean: ConLeche.Model.Rules.acval_const_congr  Model_Rules_DefEqSoundKit.lean:131 *)
Theorem CL_Model_Rules_acval_const_congr:
  !L env phi m d n us us' aa ba.
    CL_SetTheory L ==>
    CL_Model_EnvModel L env m ==>
    CL_Level_isEquivList us us' = SOME T ==>
    CL_Verify_denote m env phi d (CL_Expr_const n us) = SOME aa ==>
    CL_Verify_denote m env phi d (CL_Expr_const n us') = SOME ba ==>
    aa = ba
Proof
  rpt gen_tac >> simp [CL_Verify_denote_def] >>
  Cases_on `CL_Env_findQ env n` >> simp [] >>
  rpt (COND_CASES_TAC >> simp []) >> rpt strip_tac >>
  `CL_Level_EvalEqList phi us us'` by metis_tac [CL_Level_isEquivList_sound] >>
  `CL_Level_substFn phi (CL_ConstantInfo_toConstantVal x).levelParams us =
   CL_Level_substFn phi (CL_ConstantInfo_toConstantVal x).levelParams us'` by
    (rw [FUN_EQ_THM] >> irule CL_Level_substFn_of_evalEqList >> simp []) >>
  gvs []
QED

(* Lean: ConLeche.Model.Rules.holds_of_isProp  Model_Rules_DefEqSoundKit.lean:172 *)
Theorem CL_Model_Rules_holds_of_isProp:
  !pw. CL_PropWhen_isProp pw ==> !phi. CL_PropWhen_holds phi pw
Proof
  Cases >> simp [CL_PropWhen_isProp_def, CL_PropWhen_holds_def] >>
  Cases_on `l` >> simp [CL_PropWhen_isProp_def, CL_PropWhen_holds_def]
QED

(* Lean: ConLeche.Model.Rules.mem_fvarLeaves_mkAppN  Model_Rules_DefEqSoundKit.lean:181 *)
Theorem CL_Model_Rules_mem_fvarLeaves_mkAppN:
  !ass f l. MEM l (CL_Expr_fvarLeaves f) ==> MEM l (CL_Expr_fvarLeaves (CL_Expr_mkAppN f ass))
Proof
  Induct >> simp [CL_Expr_mkAppN_def] >> rpt strip_tac >>
  first_x_assum irule >> simp [CL_Expr_fvarLeaves_def, MEM_APPEND]
QED

(* Lean: ConLeche.Model.Rules.mem_fvarLeaves_of_getAppFn'  Model_Rules_DefEqSoundKit.lean:189 *)
Theorem CL_Model_Rules_mem_fvarLeaves_of_getAppFn':
  !a hd l. CL_Expr_getAppFn a = hd ==> MEM l (CL_Expr_fvarLeaves hd) ==> MEM l (CL_Expr_fvarLeaves a)
Proof
  rpt strip_tac >>
  qspec_then `a` (SUBST1_TAC o SYM) CL_Expr_mkAppN_getApp >>
  irule CL_Model_Rules_mem_fvarLeaves_mkAppN >> simp []
QED
