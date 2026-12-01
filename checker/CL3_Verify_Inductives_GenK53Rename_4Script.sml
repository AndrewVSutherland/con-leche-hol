Theory CL3_Verify_Inductives_GenK53Rename_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Name CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env CLT3_Kernel_CheckerBase CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_GenRec CLT_Kernel_ExprOps
  CL_Kernel_ExprOps_1 CL3_Kernel_Inductives_GenRec_1 CL3_Verify_ExceptBind_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Verify_Inductives_GenK53Rename_1 CL3_Verify_Inductives_GenK53Rename_2
  CL3_Verify_Inductives_GenK53Rename_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.gk_option_filterMapM_all  Verify_Inductives_GenK53Rename.lean:454 *)
Theorem CL_gk_option_filterMapM_all:
  !(f:'alpha -> 'beta option option) (l:'alpha list) (ys:'beta list).
    CL_List_filterMapM_opt f l = SOME ys ==> (!(a:'alpha). MEM a l ==> (?(oo:'beta option). f a = SOME oo))
Proof
  gen_tac >> Induct_on `l` >> simp [] >> rpt strip_tac >>
  gvs [CL_List_filterMapM_opt_def, AllCaseEqs()] >> metis_tac []
QED

(* Lean: ConLeche.gk_classNodesAgree_mem  Verify_Inductives_GenK53Rename.lean:477 *)
Theorem CL_gk_classNodesAgree_mem:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (Mc:CL_TargetMajor) (tele:CL_Expr list) (leaf:CL_Expr) (fvs:CL_Expr list) (i:num) (ctor:CL_Name) (es:CL_NestCtorNf list).
    CL_classNodesAgree_CheckM ops env p formerTys Mc tele leaf fvs i ctor es = CL_Except_ok () ==>
    (!(e:CL_NestCtorNf).
       MEM e es ==>
       (?(f:CL_Expr).
          oEL i (CL_Option_getD (CL_targetPiDomsWith fvs e.ty) []) = SOME f /\
          CL_targetK53_CheckM ops env p formerTys Mc tele leaf f = CL_Except_ok T))
Proof
  qx_genl_tac [`ops`, `env`, `p`, `formerTys`, `Mc`, `tele`, `leaf`, `fvs`, `i`, `ctor`] >>
  Induct_on `es` >> simp [] >> rpt strip_tac >>
  gvs [Once CL_classNodesAgree_CheckM_def, CL_Except_bind_ok, AllCaseEqs()] >>
  metis_tac []
QED

(* Lean: ConLeche.classGenRule_ih  Verify_Inductives_GenK53Rename.lean:501 *)
Theorem CL_classGenRule_ih:
  !(g:CL_ClassGen) (recOf:num -> CL_Name option) (rlvls:CL_Level list) (c:num) (x:CL_ClassCtor) (gen:CL_Expr).
    CL_classGenRule g recOf rlvls c x = SOME gen ==>
    (!(i:num) (t:num) (tele:num).
       i < x.nF ==>
       CL_List_getD x.kinds i CL_ClassField_ordinary = CL_ClassField_recursive t tele ==>
       (?(fvs:CL_Expr list) (oo:CL_Expr) (ws:CL_Expr list) (xsO:CL_Expr list) (idx:CL_Expr list) (r:CL_Name).
          CL_openPisAtFvars x.nF x.tyD (LENGTH g.pre) = SOME (fvs, oo) /\
          CL_targetPiDomsWith fvs x.tyN = SOME ws /\
          CL_ClassGen_ihParts g t tele (CL_List_getD ws i CL_instInhabitedExpr) (LENGTH g.pre + x.nF) =
            SOME (xsO, idx) /\
          recOf t = SOME r))
Proof
  rpt gen_tac >> simp [CL_classGenRule_def] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >> rename1 `FIND _ _ = SOME q` >> PairCases_on `q` >> simp [] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >> rename1 `CL_openPisAtFvars _ _ _ = SOME w` >> PairCases_on `w` >> simp [] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >> BasicProvers.TOP_CASE_TAC >> simp [] >>
  rpt strip_tac >>
  qpat_x_assum `CL_List_filterMapM_opt _ _ = SOME _`
    (mp_tac o MATCH_MP CL_gk_option_filterMapM_all) >>
  disch_then (qspec_then `i` mp_tac) >> simp [MEM_COUNT_LIST] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >>
  rename1 `CL_ClassGen_ihParts _ _ _ _ _ = SOME ih` >> PairCases_on `ih` >> simp [] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >>
  metis_tac []
QED

Theorem classFieldsAgree_recursive_ok[local]:
  CL_classFieldsAgree_CheckM ops env p formerTys Ms fvs ctor E j
    (CL_ClassField_recursive t tele :: ks) = CL_Except_ok () ==>
  ?teleB leaf.
    CL_Expr_stripPis tele (CL_Expr_fvarTypeD (CL_List_getD fvs j CL_instInhabitedExpr)) =
      SOME (teleB, leaf) /\
    CL_classLeafAt (CL_List_getD Ms t CL_instInhabitedTargetMajor) leaf /\
    CL_classNodesAgree_CheckM ops env p formerTys
      (CL_List_getD Ms t CL_instInhabitedTargetMajor) teleB leaf fvs j ctor E = CL_Except_ok () /\
    CL_classFieldsAgree_CheckM ops env p formerTys Ms fvs ctor E (j + 1) ks = CL_Except_ok ()
Proof
  simp [Once CL_classFieldsAgree_CheckM_def, CL_Except_bind_ok, EXISTS_PROD, AllCaseEqs()] >>
  Cases_on `CL_Expr_stripPis tele (CL_Expr_fvarTypeD (CL_List_getD fvs j CL_instInhabitedExpr))` >>
  simp [CL_unwrapOr_CheckM_def]
QED

(* Lean: ConLeche.classFieldsAgree_at  Verify_Inductives_GenK53Rename.lean:523 *)
Theorem CL_classFieldsAgree_at:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (Ms:CL_TargetMajor list) (fvs:CL_Expr list) (ctor:CL_Name) (E:CL_NestCtorNf list) (ks:CL_ClassField list) (i0:num).
    CL_classFieldsAgree_CheckM ops env p formerTys Ms fvs ctor E i0 ks = CL_Except_ok () ==>
    (!(i:num) (t:num) (tele:num).
       oEL (i - i0) ks = SOME (CL_ClassField_recursive t tele) ==>
       i0 <= i ==>
       (!(e:CL_NestCtorNf).
          MEM e E ==>
          (?(teleB:CL_Expr list) (leaf:CL_Expr) (f:CL_Expr).
             CL_Expr_stripPis tele (CL_Expr_fvarTypeD (CL_List_getD fvs i CL_instInhabitedExpr)) =
               SOME (teleB, leaf) /\
             CL_classLeafAt (CL_List_getD Ms t CL_instInhabitedTargetMajor) leaf /\
             oEL i (CL_Option_getD (CL_targetPiDomsWith fvs e.ty) []) = SOME f /\
             CL_targetK53_CheckM ops env p formerTys (CL_List_getD Ms t CL_instInhabitedTargetMajor) teleB
               leaf
               f =
               CL_Except_ok T)))
Proof
  qx_genl_tac [`ops`, `env`, `p`, `formerTys`, `Ms`, `fvs`, `ctor`, `E`] >>
  Induct_on `ks` >- simp [oEL_def] >>
  rpt strip_tac >> Cases_on `i = i0`
  >- (gvs [oEL_def] >> drule classFieldsAgree_recursive_ok >>
      strip_tac >> metis_tac [CL_gk_classNodesAgree_mem]) >>
  `i - i0 <> 0 /\ i - i0 - 1 = i - (i0 + 1)` by decide_tac >>
  fs [oEL_def] >>
  (Cases_on `h` >| [gvs [Once CL_classFieldsAgree_CheckM_def],
                      drule classFieldsAgree_recursive_ok >> strip_tac]) >>
  `i0 + 1 <= i` by decide_tac >> metis_tac []
QED
