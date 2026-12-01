Theory CL3_Model_Inductives_GenClsFrame_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Env CLT_SetTheory_Core CL_Kernel_ExprOps_1
  CLT_Model_Env_EnvModel CLT_Verify_Shift CLT_Model_Currency CLT_Verify_Denote CLT3_Kernel_Error
  CLT_Semantics_Interp CLT3_Kernel_Env CLT_Semantics_WellDenoted CLT_SetTheory_Derive_TypeU
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Kernel_TypeChecker_1
  CL3_Model_Inductives_GenClsFrame_1 CL3_Model_Inductives_GenClsFrame_2 CL3_Model_Inductives_GenClsFrame_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.GradedFrame  Model_Inductives_GenClsFrame.lean:234 *)
Definition CL_Model_GradedFrame_def:
  CL_Model_GradedFrame (L:'V CL_SetTheory_ops) (envC:CL_Env) mpC (psi:CL_Name -> num) (D:num)
    (fr:CL_Expr list)
    (doms:CL_Term_Term list) <=>
    LENGTH doms = D /\
    LENGTH fr = D /\
    (!(i:num) (x:CL_Expr). oEL i fr = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar i ty)) /\
    (!(x:CL_Expr). MEM x fr ==> CL_Expr_WScoped D x) /\
    (!(x:CL_Expr). MEM x fr ==> CL_Expr_looseBVarsBounded 0 (CL_Expr_fvarTypeD x)) /\
    (!(i:num) (x:CL_Expr).
       oEL i fr = SOME x ==>
       CL_Verify_denote mpC envC psi i (CL_Expr_fvarTypeD x) =
         SOME (CL_List_getD doms i CL_Term_instInhabitedTerm)) /\
    (!(l:num).
       l < D ==>
       (!(sigma:num -> 'V) (ys:'V list).
          CL_Semantics_SpineFit L sigma (TAKE l doms) ys ==>
          CL_Model_WellDenotedTy L (CL_Semantics_consList ys sigma)
            (CL_List_getD doms l CL_Term_instInhabitedTerm)))
End

(* Lean: ConLeche.Model.GradedFrame.graded  Model_Inductives_GenClsFrame.lean:249 *)
Theorem CL_Model_GradedFrame_graded:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(psi:CL_Name -> num) (D:num) (fr:CL_Expr list) (doms:CL_Term_Term list).
          CL_Model_GradedFrame L envC (FST mpC) psi D fr doms ==>
          (!(FF:num) (e:CL_Expr) (t:CL_Expr).
             CL_inferTypeCore CL_CheckMode_verified F envC FF D e = CL_Except_ok t ==>
             CL_Expr_WScoped D e ==>
             CL_Expr_looseBVarsBounded 0 e ==>
             (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e) ==> MEM (CL_Expr_fvar (FST l) (SND l)) fr) ==>
             (?(w:CL_Term_Term).
                CL_Verify_denote (FST mpC) envC psi D e = SOME w /\
                (!(sigma:num -> 'V) (ys:'V list).
                   CL_Semantics_SpineFit L sigma doms ys ==>
                   CL_Semantics_WellDenoted L (CL_Semantics_consList ys sigma) w)))))
Proof
  rewrite_tac [CL_Model_GradedFrame_def] >> rpt strip_tac >>
  qspec_then `L` mp_tac CL_Model_graded_of_infer_openers >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`envC`, `mpC`] mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`psi`, `FF`, `D`, `fr`, `doms`] mp_tac) >>
  rpt (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`e`, `t`] mp_tac) >>
  rpt (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `w` strip_assume_tac) >>
  qexists_tac `w` >>
  simp []
QED

(* Lean: ConLeche.Model.GradedFrame.gradedTy  Model_Inductives_GenClsFrame.lean:262 *)
Theorem CL_Model_GradedFrame_gradedTy:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(psi:CL_Name -> num) (D:num) (fr:CL_Expr list) (doms:CL_Term_Term list).
          CL_Model_GradedFrame L envC (FST mpC) psi D fr doms ==>
          (!(FF:num) (e:CL_Expr) (t:CL_Expr) (u:CL_Level).
             CL_inferTypeCore CL_CheckMode_verified F envC FF D e = CL_Except_ok t ==>
             CL_whnf CL_CheckMode_verified F envC FF D t = CL_Except_ok (CL_Expr_sort u) ==>
             CL_Expr_WScoped D e ==>
             CL_Expr_looseBVarsBounded 0 e ==>
             (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e) ==> MEM (CL_Expr_fvar (FST l) (SND l)) fr) ==>
             (?(w:CL_Term_Term).
                CL_Verify_denote (FST mpC) envC psi D e = SOME w /\
                (!(sigma:num -> 'V) (ys:'V list).
                   CL_Semantics_SpineFit L sigma doms ys ==>
                   CL_Model_WellDenotedTy L (CL_Semantics_consList ys sigma) w)))))
Proof
  rewrite_tac [CL_Model_GradedFrame_def] >> rpt strip_tac >>
  qspec_then `L` mp_tac CL_Model_graded_of_infer_openers >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`envC`, `mpC`] mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`psi`, `FF`, `D`, `fr`, `doms`] mp_tac) >>
  rpt (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`e`, `t`] mp_tac) >>
  rpt (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `w` strip_assume_tac) >>
  qexists_tac `w` >>
  simp [CL_Model_WellDenotedTy_def] >> metis_tac []
QED
