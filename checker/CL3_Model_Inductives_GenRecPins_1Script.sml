Theory CL3_Model_Inductives_GenRecPins_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Verify_Shift CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_CoreDefs CLT_Kernel_Name CLT_Model_Currency CLT_Model_Env_EnvModel
  CLT_Model_Rules_Motive CLT_Semantics_Sat CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_Term_Syntax
  CLT_Verify_Denote CLT_Verify_Inductives_NestedRead CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT3_Kernel_Error CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2 CL3_Kernel_TypeChecker_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockRecAssembly_1 CL3_Model_Inductives_BlockRecAssembly_2
  CL3_Model_Inductives_BlockRecAssembly_3 CL3_Model_Inductives_BlockRecAssembly_4
  CL3_Model_Inductives_BlockRecAssembly_5 CL3_Model_Inductives_BlockRecAssembly_6
  CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3
  CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10
  CL3_Model_Inductives_BlockRecData_11 CL3_Model_Inductives_BlockRecData_12
  CL3_Model_Inductives_BlockRecData_13 CL3_Model_Inductives_BlockRecData_14
  CL3_Model_Inductives_BlockRecData_15 CL3_Model_Inductives_BlockRecData_16
  CL3_Model_Inductives_BlockRecData_17 CL3_Model_Inductives_BlockRecLaw_1 CL3_Model_Inductives_BlockRecLaw_2
  CL3_Model_Inductives_BlockRecLaw_3 CL3_Model_Inductives_BlockRecLaw_4 CL3_Model_Inductives_BlockRecLaw_5
  CL3_Model_Inductives_BlockRecLaw_6 CL3_Model_Inductives_BlockRecLaw_7 CL3_Model_Inductives_BlockRecLaw_8
  CL3_Model_Inductives_BlockRecLaw_9 CL3_Model_Inductives_BlockRecLaw_10 CL3_Verify_Inductives_BlockWF_1
  CL3_Verify_Inductives_BlockWF_2 CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Verify_Knot_1
  CL3_Verify_Knot_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3
  CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7
  CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11
  CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15
  CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19
  CL3_Verify_InferLemmas_20 CL3_Verify_ExceptBind_1 CL3_Verify_BinderLoop_1 CL3_Verify_BinderLoop_2
  CL3_Verify_BinderLoop_3 CL3_Verify_Mono_1 CL3_Verify_Mono_2 CL3_Verify_Mono_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.inferTypeCore_mkAppN_args  Model_Inductives_GenRecPins.lean:63 *)
Theorem CL_inferTypeCore_mkAppN_args:
  !(mode:CL_CheckMode) (env:CL_Env) (FF:num) (d:num) (ass:CL_Expr list) (f:CL_Expr) (t:CL_Expr).
    CL_inferTypeCore mode F env FF d (CL_Expr_mkAppN f ass) = CL_Except_ok t ==>
    (!(a:CL_Expr). MEM a ass ==> (?(ta:CL_Expr). CL_inferTypeCore mode F env FF d a = CL_Except_ok ta))
Proof
  ntac 4 gen_tac >> Induct_on `ass` >> simp [CL_Expr_mkAppN_def] >>
  rpt strip_tac
  >- (drule CL_Model_inferTypeCore_mkAppN_fn_inv >> strip_tac >>
      drule CL_inferTypeCore_app_inv' >> strip_tac >> metis_tac [])
  >> metis_tac []
QED

(* Lean: ConLeche.inferTypeCore_forallE_dom'  Model_Inductives_GenRecPins.lean:76 *)
Theorem CL_inferTypeCore_forallE_dom':
  !(mode:CL_CheckMode) (env:CL_Env) (FF:num) (d:num) (ty:CL_Expr) (bd:CL_Expr) (s:CL_Expr).
    CL_inferTypeCore mode F env FF d (CL_Expr_forallE ty bd) = CL_Except_ok s ==>
    (?(t:CL_Expr). CL_inferTypeCore mode F env FF d ty = CL_Except_ok t)
Proof
  rpt gen_tac >> Cases_on `FF` >> simp [CL_inferTypeCore_zero] >>
  simp [ADD1, CL_inferTypeCore_forallE_eq, Once CL_Except_bind_ok] >>
  metis_tac [CL_inferTypeCore_mono, LESS_EQ_SUC_REFL, ADD1]
QED

(* Lean: ConLeche.WScoped.of_abstractRange_noFvar  Model_Inductives_GenRecPins.lean:87 *)
Theorem CL_WScoped_of_abstractRange_noFvar:
  !(n:num) (e:CL_Expr) (D:num) (c:num).
    CL_Expr_WScoped D e ==> ~CL_Expr_hasFvar (CL_Expr_abstractRange e 0 n c) ==> CL_Expr_WScoped n e
Proof
  gen_tac >> Induct_on `e` >>
  simp [CL_Expr_WScoped_def, CL_Expr_abstractRange_def, CL_Expr_hasFvar_def, COND_RAND] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.WScoped.mkAppN_head  Model_Inductives_GenRecPins.lean:153 *)
Theorem CL_Model_WScoped_mkAppN_head:
  !(d:num) (ass:CL_Expr list) (f:CL_Expr). CL_Expr_WScoped d (CL_Expr_mkAppN f ass) ==> CL_Expr_WScoped d f
Proof
  gen_tac >> Induct_on `ass` >> simp [CL_Expr_mkAppN_def] >>
  rpt strip_tac >> first_x_assum drule >> simp [CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Model.looseBVarsBounded_mkAppN_head  Model_Inductives_GenRecPins.lean:162 *)
Theorem CL_Model_looseBVarsBounded_mkAppN_head:
  !(k:num) (ass:CL_Expr list) (f:CL_Expr).
    CL_Expr_looseBVarsBounded k (CL_Expr_mkAppN f ass) ==> CL_Expr_looseBVarsBounded k f
Proof
  gen_tac >> Induct_on `ass` >> simp [CL_Expr_mkAppN_def] >>
  rpt strip_tac >> first_x_assum drule >> simp [CL_Expr_looseBVarsBounded_def]
QED

(* Lean: ConLeche.Model.fvarLeaves_mkAppN_head'  Model_Inductives_GenRecPins.lean:172 *)
Theorem CL_Model_fvarLeaves_mkAppN_head':
  !(l:num # CL_Expr) (ass:CL_Expr list) (f:CL_Expr).
    MEM l (CL_Expr_fvarLeaves f) ==> MEM l (CL_Expr_fvarLeaves (CL_Expr_mkAppN f ass))
Proof
  gen_tac >> Induct_on `ass` >> simp [CL_Expr_mkAppN_def] >>
  rpt strip_tac >> first_x_assum irule >> simp [CL_Expr_fvarLeaves_def, MEM_APPEND]
QED
