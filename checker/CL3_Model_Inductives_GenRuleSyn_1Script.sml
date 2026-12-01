Theory CL3_Model_Inductives_GenRuleSyn_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_RecCheck CLT_Kernel_CoreDefs CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Term_Syntax CLT_Verify_Denote CL_Verify_Subst_1
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Inductives_TargetRuleData_1
  CL3_Verify_Inductives_ClassGenMinorSyn_1 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.openLamsM  Model_Inductives_GenRuleSyn.lean:43 *)
Definition CL_Model_openLamsM_def:
  (CL_Model_openLamsM : num -> CL_Expr -> num -> (CL_Expr list # CL_Expr) option) 0 (e:CL_Expr) _ =
    SOME ([], e) /\
  (CL_Model_openLamsM : num -> CL_Expr -> num -> (CL_Expr list # CL_Expr) option) (SUC (n:num))
    (CL_Expr_lam dom body)
    (j:num) =
    OPTION_MAP (\(oo:CL_Expr list # CL_Expr). (dom :: FST oo, SND oo))
      (CL_Model_openLamsM n (CL_Expr_instantiate1 body (CL_Expr_fvar j dom) 0) (j + 1)) /\
  (CL_Model_openLamsM : num -> CL_Expr -> num -> (CL_Expr list # CL_Expr) option) (SUC _) _ _ = NONE
End

(* Lean: ConLeche.Model.readLamBs  Model_Inductives_GenRuleSyn.lean:53 *)
Definition CL_Model_readLamBs_def:
  (CL_Model_readLamBs : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> (CL_Name -> num) -> num -> CL_Expr list -> CL_Term_Term list)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (env:CL_Env)
    (psi:CL_Name -> num)
    _
    [] =
    [] /\
  (CL_Model_readLamBs : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> (CL_Name -> num) -> num -> CL_Expr list -> CL_Term_Term list)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (env:CL_Env)
    (psi:CL_Name -> num)
    (j:num)
    ((b:CL_Expr) :: (bs:CL_Expr list)) =
    CL_Option_getD (CL_Verify_denote acval env psi j b) CL_Term_instInhabitedTerm ::
      CL_Model_readLamBs acval env psi (j + 1) bs
End

(* Lean: ConLeche.Model.genRuleArgs  Model_Inductives_GenRuleSyn.lean:61 *)
Definition CL_Model_genRuleArgs_def:
  (CL_Model_genRuleArgs : (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> num -> num -> num -> CL_Expr list)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (D:num)
    (c:num)
    (j:num) =
    CL_Expr_getAppArgs
      (CL_Option_getD
         (OPTION_MAP (\(oo:CL_Expr list # CL_Expr). SND oo)
            (CL_Model_openLamsM D (CL_Model_tgtRhsOf out c j) 0))
         CL_instInhabitedExpr)
End
