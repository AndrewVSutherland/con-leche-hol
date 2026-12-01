Theory CL3_Model_Inductives_GenNodeCalls_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CL_Verify_Subst_1 CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Name CLT3_Kernel_Env
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_ExprOps CLT_Kernel_Env CL3_Verify_Inductives_ClassMatchRun_1
  CL3_Verify_Inductives_ClassMatchRun_2 CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Kernel_Inductives_FieldTele_1 CL3_Kernel_Inductives_FieldTele_2 CL3_Kernel_Inductives_FieldTele_3
  CL3_Kernel_CheckerBase_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.erasedEqs_refl'  Model_Inductives_GenNodeCalls.lean:77 *)
Theorem CL_Model_erasedEqs_refl':
  !(l:CL_Expr list). CL_ErasedEqs l l
Proof
  Induct >> simp [CL_ErasedEqs_def, CL_Expr_ErasedEq_rfl]
QED

(* Lean: ConLeche.Model.GenK53At  Model_Inductives_GenNodeCalls.lean:81 *)
Definition CL_Model_GenK53At_def:
  (CL_Model_GenK53At : num -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_TargetMajor -> CL_Expr list -> CL_Expr -> num -> num -> CL_Expr -> bool)
    (FF:num)
    (envC:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (Mt:CL_TargetMajor)
    (fvsR:CL_Expr list)
    (T0:CL_Expr)
    (i:num)
    (tele:num)
    (TT:CL_Expr) <=>
    ?(ws:CL_Expr list) (teleR:CL_Expr list) (leafR:CL_Expr) (II:CL_Name) (us:CL_Level list) (us':CL_Level list) (Pw:CL_Expr list) (fR:CL_Expr).
      CL_targetPiDomsWith fvsR T0 = SOME ws /\
      CL_Expr_stripPis tele (CL_List_getD ws i CL_instInhabitedExpr) = SOME (teleR, leafR) /\
      CL_Expr_getAppFn leafR = CL_Expr_const II us /\
      II = Mt.ind /\
      oEL i (CL_Option_getD (CL_targetPiDomsWith fvsR TT) []) = SOME fR /\
      CL_Expr_eraseFVarTys fR =
        CL_Expr_eraseFVarTys
          (CL_Expr_mkPisOf teleR
             (CL_Expr_mkAppN (CL_Expr_const II us') (Pw ++ DROP Mt.nPc (CL_Expr_getAppArgs leafR)))) /\
      CL_Expr_nestOcc (CL_BlockShape_memberNames p) 0 0 (CL_Expr_mkAppN (CL_Expr_const II us') Pw) /\
      CL_targetClassMatch_CheckM (CL_fueledOps CL_CheckMode_verified FF) envC p formerTys Mt.pfvs Mt.lvls
        Mt.ds
        us'
        Pw =
        CL_Except_ok T /\
      (!(x:CL_Expr). MEM x Pw ==> CL_Expr_looseBVarsBounded 0 x)
End
