Theory CL_Model_Rules_Motive_1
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
  CL_Verify_EnvPreds_1 CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2 CL_SetModel_TupleTower_1
  CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Inst_1 CL_Verify_Denote_Inst_2 CL_Verify_Denote_Inst_3
  CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1 CL_Verify_InferLeaves_2 CL_Verify_ProjTele_1
  CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1 CL_Semantics_Interp_1
  CL_Semantics_Kit_1 CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1 CL_Semantics_WellDenoted_2
  CL_Model_Env_EnvModel_1 CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1 CL_Model_Rules_IORel_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.RedSemU  Model_Rules_Motive.lean:114 *)
Definition CL_Model_Rules_RedSemU_def:
  CL_Model_Rules_RedSemU L env m phi d e e' <=>
    CL_Model_Rules_Frame d e ==>
    (!Deltaa ea.
       CL_Model_CtxOkS L env m phi d Deltaa e ==>
       CL_Verify_denote m env phi d e = SOME ea ==>
       CL_Model_Rules_Frame d e' /\
       CL_Model_Rules_LeavesSub e' e /\
       (?ea'.
          CL_Verify_denote m env phi d e' = SOME ea' /\
          (!rho.
             CL_Semantics_Sat L Deltaa rho ==>
             CL_Model_LeavesGr L env m phi d e rho ==>
             CL_Semantics_WellDenoted L rho ea ==>
             CL_Semantics_WellDenoted L rho ea' /\
             CL_Semantics_interp L rho ea = CL_Semantics_interp L rho ea')))
End

(* Lean: ConLeche.Model.Rules.DefEqSemU  Model_Rules_Motive.lean:141 *)
Definition CL_Model_Rules_DefEqSemU_def:
  CL_Model_Rules_DefEqSemU L env m phi d a b <=>
    CL_Model_Rules_Frame d a ==>
    CL_Model_Rules_Frame d b ==>
    (!Deltaa aa ba.
       CL_Model_CtxOkS L env m phi d Deltaa a ==>
       CL_Model_CtxOkS L env m phi d Deltaa b ==>
       CL_Verify_denote m env phi d a = SOME aa ==>
       CL_Verify_denote m env phi d b = SOME ba ==>
       (!rho.
          CL_Semantics_Sat L Deltaa rho ==>
          CL_Model_LeavesGr L env m phi d a rho ==>
          CL_Model_LeavesGr L env m phi d b rho ==>
          CL_Semantics_WellDenoted L rho aa ==>
          CL_Semantics_WellDenoted L rho ba ==>
          CL_Semantics_interp L rho aa = CL_Semantics_interp L rho ba))
End

(* Lean: ConLeche.Model.Rules.TeleAritySem  Model_Rules_Motive.lean:260 *)
Definition CL_Model_Rules_TeleAritySem_def:
  CL_Model_Rules_TeleAritySem L env m phi d ty args <=>
    CL_Model_Rules_Frame d ty ==>
    (!Deltaa Ta fa vs.
       CL_Model_CtxOkS L env m phi d Deltaa ty ==>
       CL_Verify_denote m env phi d ty = SOME Ta ==>
       (!x. MEM x args ==>
            CL_Model_Rules_Frame d x /\ CL_Model_CtxOkS L env m phi d Deltaa x) ==>
       CL_Verify_DenoteSpine m env phi d args vs ==>
       (?resta. !rho.
          CL_Semantics_Sat L Deltaa rho ==>
          CL_Model_LeavesGr L env m phi d ty rho ==>
          (!x. MEM x args ==> CL_Model_LeavesGr L env m phi d x rho) ==>
          CL_Semantics_WellDenoted L rho Ta ==>
          (!x. MEM x vs ==> CL_Semantics_WellDenoted L rho x) ==>
          (CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN fa vs) /\
           L.Mem (CL_Semantics_interp L rho fa) (CL_Semantics_interp L rho Ta) /\
           CL_Semantics_interp L rho (CL_Term_Term_mkAppN fa vs) <> CL_SetTheory_pt L) ==>
          CL_Model_TeleFitPA L rho Ta vs resta /\ CL_Semantics_WellDenoted L rho resta))
End

(* Lean: ConLeche.Model.Rules.RedSemU.cond  Model_Rules_Motive.lean:364 *)
Theorem CL_Model_Rules_RedSemU_cond:
  !L. CL_SetTheory L ==>
  (!env m. CL_Model_EnvModel L env m ==>
   (!phi d e e'. CL_Model_Rules_RedSemU L env m phi d e e' ==>
                 CL_Model_Rules_RedSem L env m phi d e e'))
Proof
  rw [CL_Model_Rules_RedSemU_def, CL_Model_Rules_RedSem_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.Rules.DefEqSemU.cond  Model_Rules_Motive.lean:370 *)
Theorem CL_Model_Rules_DefEqSemU_cond:
  !L. CL_SetTheory L ==>
  (!env m. CL_Model_EnvModel L env m ==>
   (!phi d a b. CL_Model_Rules_DefEqSemU L env m phi d a b ==>
                CL_Model_Rules_DefEqSem L env m phi d a b))
Proof
  rw [CL_Model_Rules_DefEqSemU_def, CL_Model_Rules_DefEqSem_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.Rules.DefEqLamsSem.cond  Model_Rules_Motive.lean:375 *)
Theorem CL_Model_Rules_DefEqLamsSem_cond:
  !L. CL_SetTheory L ==>
  (!env m. CL_Model_EnvModel L env m ==>
   (!phi d a b. CL_Model_Rules_DefEqLamsSem L env m phi d a b ==>
                CL_Model_Rules_DefEqSem L env m phi d a b))
Proof
  rw [CL_Model_Rules_DefEqLamsSem_def, CL_Model_Rules_DefEqSem_def] >> metis_tac []
QED
