Theory CL3_Model_Inductives_TargetRecRead_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Verify_Shift CLT_Model_Rules_Inputs CLT_Term_Syntax CLT_Rules_Rel
  CLT_Semantics_Interp CL_Model_Rules_Sound_1 CLT_Model_Rules_Motive CLT_Term_Subst CLT_Semantics_Sat
  CLT_Kernel_Env CLT_SetTheory_Core CL_Kernel_ExprOps_1 CL_Model_Rules_Sound_2 CLT_Model_Env_EnvModel
  CLT_Model_Currency CLT_Verify_Denote CLT_Verify_InferLeaves CL3_Model_Inductives_BlockRecRule_1
  CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Model_Inductives_TargetRecRead_1
  CL3_Model_Inductives_TargetRecRead_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.wscoped_of_leaves_mem  Model_Inductives_TargetRecRead.lean:219 *)
Theorem CL_Model_wscoped_of_leaves_mem:
  !(D:num) (L:CL_Expr list).
    CL_Model_FvarList D L ==>
    (!(E:CL_Expr).
       (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves E) ==> MEM (CL_Expr_fvar (FST l) (SND l)) L) ==>
       CL_Expr_WScoped D E)
Proof
  rpt gen_tac >> strip_tac >>
  `!i ty. MEM (CL_Expr_fvar i ty) L ==> i < D /\ CL_Expr_WScoped i ty` by
    (fs [CL_Model_FvarList_def] >> metis_tac [CL_Expr_WScoped_def]) >>
  Induct >> simp [FORALL_PROD, CL_Expr_fvarLeaves_def, CL_Expr_WScoped_def, MEM_APPEND] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.WalkCtx.subjOkL  Model_Inductives_TargetRecRead.lean:268 *)
Theorem CL_Model_WalkCtx_subjOkL:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envT:CL_Env) (mT:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envT mT ==>
       (!(phi:CL_Name -> num) (D:num).
          (!(n:CL_Name) (psi:CL_Name -> num) (k:num). CL_Term_Term_liftN 1 (mT n psi) k = mT n psi) ==>
          CL_Model_Rules_RulesInputs L envT mT phi ==>
          (!(rhofull:num -> 'V) (Deltaa:CL_Term_Term list) (L1:CL_Expr list).
             CL_Model_FvarList D L1 ==>
             CL_Model_WalkCtx L envT mT phi D rhofull Deltaa L1 ==>
             (!(E:CL_Expr).
                (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves E) ==> MEM (CL_Expr_fvar (FST l) (SND l)) L1) ==>
                CL_Expr_looseBVarsBounded 0 E ==>
                (!(ea:CL_Term_Term).
                   CL_Verify_denote mT envT phi D E = SOME ea ==>
                   CL_Model_IhTyped envT D E ==>
                   CL_Model_Rules_Frame D E /\
                   CL_Model_CtxOk L envT mT phi D Deltaa E /\
                   CL_Model_Rules_Graded L Deltaa ea)))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Expr_LeavesBounded E` by
    (rw [CL_Expr_LeavesBounded_def] >>
     `MEM (CL_Expr_fvar (FST l) (SND l)) L1` by
       (qpat_x_assum `!u. MEM u (CL_Expr_fvarLeaves E) ==> _` irule >>
        simp []) >>
     fs [CL_Model_WalkCtx_def] >>
     qpat_x_assum `!x. MEM x L1 ==> CL_Expr_looseBVarsBounded _ _`
       (qspec_then `CL_Expr_fvar (FST l) (SND l)` mp_tac) >>
     simp [CL_Expr_fvarTypeD_def]) >>
  `CL_Model_Rules_Frame D E` by
    (simp [CL_Model_Rules_Frame_def] >>
     irule CL_Model_wscoped_of_leaves_mem >> qexists_tac `L1` >> simp []) >>
  `CL_Model_CtxOk L envT mT phi D Deltaa E` by
    (drule_all CL_Model_WalkCtx_ctxOk >> simp []) >>
  qpat_x_assum `CL_Model_IhTyped _ _ _` mp_tac >>
  simp [CL_Model_IhTyped_def] >>
  disch_then (qx_choose_then `t` assume_tac) >>
  `CL_Model_Rules_InferSemFull L envT mT phi D E t` by
    (drule_all CL_Model_Rules_infer_sound >> simp [CL_Model_Rules_InferSem_def]) >>
  drule_all CL_Model_Rules_InferSemFull_global >> strip_tac >> simp []
QED
