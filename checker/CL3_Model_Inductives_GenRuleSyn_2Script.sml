Theory CL3_Model_Inductives_GenRuleSyn_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_RecCheck CLT_Kernel_CoreDefs CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Term_Syntax CLT_Verify_Denote CL_Verify_Subst_1
  CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Inductives_TargetRuleData_1
  CL3_Verify_Inductives_ClassGenMinorSyn_1 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_Inductives_GenRecAssembly_1
  CL3_Model_Inductives_GenRecAssembly_2 CL3_Model_Inductives_ClassRecKit_1 CL3_Model_Inductives_ClassRecKit_2
  CL3_Model_Inductives_ClassRecKit_3 CL3_Model_Inductives_ClassRecKit_4 CL3_Model_Inductives_ClassRecKit_5
  CL3_Model_Inductives_GenRuleSyn_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: List.getLastD (used by genIhdR; no constant exists yet) *)
Definition CL_Model_GenRuleSyn_getLastD_def:
  CL_Model_GenRuleSyn_getLastD (l:'alpha list) (d:'alpha) = if l = [] then d else LAST l
End

(* Lean: ConLeche.Model.genIhdR  Model_Inductives_GenRuleSyn.lean:68 *)
Definition CL_Model_genIhdR_def:
  (CL_Model_genIhdR : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> CL_ClassGen -> CL_ClassRead -> (CL_Name -> num) -> num -> num -> (num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))) list)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (env:CL_Env)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (g:CL_ClassGen)
    (rd:CL_ClassRead)
    (psi:CL_Name -> num)
    (c:num)
    (j:num) =
    let x = CL_Model_genCtorAt g rd c j in
    let rP = LENGTH g.pre in
    let D = rP + x.nF in
    let args = CL_Model_genRuleArgs out D c j in
      MAP (\(l:num).
             let q = CL_List_getD (CL_ClassCtor_recs x) l (0, (0, 0)) in
             let oo = CL_Option_getD (CL_Model_openLamsM (SND (SND q)) (CL_List_getD args (x.nF + l) CL_instInhabitedExpr) D) ([], CL_instInhabitedExpr) in
             let cargs = DROP rP (CL_Expr_getAppArgs (SND oo)) in
             let E = D + LENGTH (FST oo) in
               (CL_Model_genRecIdx rd (FST (SND q)),
                CL_Model_readLamBs acval env psi D (FST oo),
                MAP (\(e:CL_Expr). CL_Option_getD (CL_Verify_denote acval env psi E e) CL_Term_instInhabitedTerm)
                    (CL_List_dropLast cargs),
                CL_Option_getD (CL_Verify_denote acval env psi E (CL_Model_GenRuleSyn_getLastD cargs CL_instInhabitedExpr)) CL_Term_instInhabitedTerm))
          (COUNT_LIST (LENGTH (CL_ClassCtor_recs x)))
End

(* Lean: ConLeche.Model.genIhsR  Model_Inductives_GenRuleSyn.lean:91 *)
Definition CL_Model_genIhsR_def:
  (CL_Model_genIhsR : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> num -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> CL_ClassGen -> CL_ClassRead -> (CL_Name -> num) -> num -> num -> CL_Term_Term list)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (env:CL_Env)
    (K:num)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (g:CL_ClassGen)
    (rd:CL_ClassRead)
    (psi:CL_Name -> num)
    (c:num)
    (j:num) =
    MAP (CL_Model_genIhAV K (LENGTH g.pre) (LENGTH g.pre + (CL_Model_genCtorAt g rd c j).nF))
        (CL_Model_genIhdR acval env out g rd psi c j)
End
