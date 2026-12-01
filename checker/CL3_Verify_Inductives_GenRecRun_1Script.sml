Theory CL3_Verify_Inductives_GenRecRun_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT3_Kernel_Inductives_RecCheck
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockShape CLT_Kernel_ExprOps
  CLT3_Kernel_CheckerBase CLT_Kernel_Env CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_Level
  CLT3_Kernel_Inductives_FieldTele CLT_Kernel_Basis_Names CLT3_Kernel_Core CLT3_Kernel_ExprOps CL_Kernel_Name_1
  CLT3_Kernel_Inductives_GenRec CLT_Kernel_CoreDefs CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_CheckerBase_1
  CL3_Verify_Inductives_RecCheckRun_1 CL3_Verify_Inductives_RecCheckRun_2 CL3_Verify_ExceptBind_1
  CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_ClassRead_1
  CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.ClassMajorRun  Verify_Inductives_GenRecRun.lean:62 *)
Definition CL_ClassMajorRun_def:
  CL_ClassMajorRun (mode:CL_CheckMode) (FF:num) (fe:CL_FEnv) (p:CL_BlockShape) (pfvs:CL_Expr list)
    (key:CL_ClassKey)
    (M:CL_TargetMajor)
    major <=>
    CL_targetMajorOf_CheckM (CL_fueledOps mode FF) fe p pfvs pfvs
      (CL_Expr_mkAppN (CL_Expr_const key.ind key.lvls) key.ds) =
      CL_Except_ok M
End

(* Lean: ConLeche.classMajors_run  Verify_Inductives_GenRecRun.lean:70 *)
Theorem CL_classMajors_run:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (pfvs:CL_Expr list) (FF:num) (keys:CL_ClassKey list) (Ms:CL_TargetMajor list).
       CL_classMajors_CheckM (CL_fueledOps mode FF) fe p pfvs keys = CL_Except_ok Ms ==>
       LENGTH Ms = LENGTH keys /\
       (!(i:num) (key:CL_ClassKey).
          oEL i keys = SOME key ==>
          (?(M:CL_TargetMajor). oEL i Ms = SOME M /\ (?x. CL_ClassMajorRun mode FF fe p pfvs key M x /\ T))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> qid_spec_tac `Ms` >>
  Induct_on `keys` >>
  simp [CL_classMajors_CheckM_def, CL_Except_bind_ok, listTheory.oEL_THM] >>
  rpt strip_tac >> gvs [] >> res_tac >> gvs [] >>
  Cases_on `i` >> gvs [listTheory.oEL_THM, CL_ClassMajorRun_def] >> metis_tac []
QED

(* Lean: ConLeche.classMajors_pins  Verify_Inductives_GenRecRun.lean:97 *)
Theorem CL_classMajors_pins:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (ops:CL_CheckerOps_CheckM) (pfvs:CL_Expr list) (keys:CL_ClassKey list) (Ms:CL_TargetMajor list).
       CL_classMajors_CheckM ops fe p pfvs keys = CL_Except_ok Ms ==>
       (!(M:CL_TargetMajor). MEM M Ms ==> CL_targetMajorPins_CheckM ops fe p.nP M = CL_Except_ok ()))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> qid_spec_tac `Ms` >>
  Induct_on `keys` >> simp [CL_classMajors_CheckM_def, CL_Except_bind_ok] >>
  rpt strip_tac >> gvs [] >> metis_tac [oneTheory.one]
QED

(* Lean: ConLeche.targetMajorPins_key  Verify_Inductives_GenRecRun.lean:118 *)
Theorem CL_targetMajorPins_key:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(ops:CL_CheckerOps_CheckM) (rP:num) (M:CL_TargetMajor).
       CL_targetMajorPins_CheckM ops fe rP M = CL_Except_ok () ==>
       M.member = NONE ==>
       CL_familyKeyCheck_CheckM ops fe.env (CL_FEnv_findQ fe) rP M.ind M.lvls M.ds = CL_Except_ok ())
Proof
  rw [CL_targetMajorPins_CheckM_def] >>
  fs [CL_Except_bind_ok]
QED

(* Lean: ConLeche.ClassEnvAgree  Verify_Inductives_GenRecRun.lean:128 *)
Definition CL_ClassEnvAgree_def:
  (CL_ClassEnvAgree : CL_CheckerOps_CheckM -> CL_BlockShape -> CL_FEnv -> CL_FEnv -> bool)
    (ops:CL_CheckerOps_CheckM)
    (p:CL_BlockShape)
    (fe1:CL_FEnv)
    (fe:CL_FEnv) <=>
    !(II:CL_Name) (cv:CL_ConstantVal) (caps:CL_IndCaps).
      ~MEM II (CL_BlockShape_memberNames p) ==>
      CL_FEnv_findQ fe1 II = SOME (CL_ConstantInfo_indInfo cv caps) ==>
      CL_FEnv_findQ fe II = CL_FEnv_findQ fe1 II /\
      CL_targetCtorsOf fe II = CL_targetCtorsOf fe1 II /\
      CL_familyTelescope_CheckM ops fe.env cv caps = CL_familyTelescope_CheckM ops fe1.env cv caps
End

(* Lean: ConLeche.targetCtorsOf_indInfo  Verify_Inductives_GenRecRun.lean:136 *)
Theorem CL_targetCtorsOf_indInfo:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(II:CL_Name) (q:num # (CL_ConstantVal # num) list).
       CL_targetCtorsOf fe II = SOME q ==>
       (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
          CL_FEnv_findQ fe II = SOME (CL_ConstantInfo_indInfo cv caps)))
Proof
  rw [CL_targetCtorsOf_def, CL_nestContainer_def] >>
  Cases_on `CL_FEnv_findQ fe II` >> gvs [] >> Cases_on `x` >> gvs []
QED

Theorem genrec_findIdx_missing[local]:
  !xs II i. CL_List_findIdxQ_go (\x. x = II) xs i = NONE <=> ~MEM II xs
Proof
  Induct >> simp [CL_List_findIdxQ_go_def] >> rw [] >> metis_tac []
QED

(* Lean: ConLeche.targetMajorOf_transport  Verify_Inductives_GenRecRun.lean:145 *)
Theorem CL_targetMajorOf_transport:
  !(ops:CL_CheckerOps_CheckM) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe:CL_FEnv).
       CL_FEnv_ok fe ==>
       (!(p:CL_BlockShape).
          CL_ClassEnvAgree ops p fe1 fe ==>
          (!(pfvs:CL_Expr list) (fvs:CL_Expr list) (mty:CL_Expr) (M:CL_TargetMajor).
             CL_targetMajorOf_CheckM ops fe1 p pfvs fvs mty = CL_Except_ok M ==>
             CL_targetMajorOf_CheckM ops fe p pfvs fvs mty = CL_Except_ok M)))
Proof
  rpt strip_tac >>
  Cases_on `CL_Expr_getAppFn mty` >> fs [CL_targetMajorOf_CheckM_def] >>
  rename1 `CL_Expr_getAppFn mty = CL_Expr_const II us` >>
  Cases_on `CL_List_findIdxQ (\x. x = II) (CL_BlockShape_memberNames p)` >> fs [] >>
  Cases_on `II = CL_quotName` >> fs [CL_Except_bind_simps] >>
  Cases_on `CL_targetCtorsOf fe1 II` >> fs [] >>
  PairCases_on `x` >> rename1 `CL_targetCtorsOf fe1 II = SOME (nPc, ctors)` >>
  `~MEM II (CL_BlockShape_memberNames p)` by
    fs [CL_List_findIdxQ_def, genrec_findIdx_missing] >>
  `?cv caps. CL_FEnv_findQ fe1 II = SOME (CL_ConstantInfo_indInfo cv caps)` by
    metis_tac [CL_targetCtorsOf_indInfo] >>
  qpat_x_assum `CL_ClassEnvAgree _ _ _ _` mp_tac >>
  simp [CL_ClassEnvAgree_def] >> disch_then (qspecl_then [`II`,`cv`,`caps`] mp_tac) >>
  impl_tac >- simp [] >> strip_tac >>
  `CL_targetOutsideInst_CheckM ops fe II us (TAKE nPc (CL_Expr_getAppArgs mty)) =
   CL_targetOutsideInst_CheckM ops fe1 II us (TAKE nPc (CL_Expr_getAppArgs mty))` by
    fs [CL_targetOutsideInst_CheckM_def] >>
  fs []
QED

(* Lean: ConLeche.ClassMajorRun.transport  Verify_Inductives_GenRecRun.lean:180 *)
Theorem CL_ClassMajorRun_transport:
  !(mode:CL_CheckMode) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe:CL_FEnv).
       CL_FEnv_ok fe ==>
       (!(p:CL_BlockShape) (FF:num).
          CL_ClassEnvAgree (CL_fueledOps mode FF) p fe1 fe ==>
          (!(pfvs:CL_Expr list) (key:CL_ClassKey) (M:CL_TargetMajor) CC.
             CL_ClassMajorRun mode FF fe1 p pfvs key M CC ==>
             (?x. CL_ClassMajorRun mode FF fe p pfvs key M x /\ T))))
Proof
  simp [CL_ClassMajorRun_def] >> metis_tac [CL_targetMajorOf_transport]
QED

(* Lean: ConLeche.classKeyOf_run  Verify_Inductives_GenRecRun.lean:191 *)
Theorem CL_classKeyOf_run:
  !(nP:num) (params:CL_Expr list) (k:CL_ClassKey) (k':CL_ClassKey).
    CL_classKeyOf_CheckM nP params k = CL_Except_ok k' ==>
    k' = CL_classKeyCanon params k /\
    (!(x:CL_Expr). MEM x (CL_classKeyCanon params k).ds ==> CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= nP)
Proof
  rw [CL_classKeyOf_CheckM_def] >>
  gvs [CL_Except_bind_simps, EVERY_MEM]
QED

(* Lean: ConLeche.ClassesRun  Verify_Inductives_GenRecRun.lean:209 *)
Definition CL_ClassesRun_def:
  CL_ClassesRun (mode:CL_CheckMode) (FF:num) (fe1:CL_FEnv) (p:CL_BlockShape) (params:CL_Expr list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    (keys:CL_ClassKey list) <=>
    CL_classRead p.nP (CL_classNPcOf p fe1) p.recs = SOME rd /\
    CL_List_mapM_exc (CL_classKeyOf_CheckM p.nP params) (CL_ClassRead_classes rd) = CL_Except_ok keys /\
    CL_classMajors_CheckM (CL_fueledOps mode FF) fe1 p params keys = CL_Except_ok Ms /\
    (!(t:num). t < CL_BlockShape_k p ==> LENGTH (FILTER (\(x:CL_TargetMajor). x.member = SOME t) Ms) = 1)
End

(* Lean: ConLeche.checkBlockClasses_run  Verify_Inductives_GenRecRun.lean:222 *)
Theorem CL_checkBlockClasses_run:
  !(mode:CL_CheckMode) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(p:CL_BlockShape) (params:CL_Expr list) (rd:CL_ClassRead) (Ms:CL_TargetMajor list) (FF:num).
       CL_checkBlockClasses_CheckM (CL_fueledOps mode FF) fe1 p params = CL_Except_ok (rd, Ms) ==>
       (?(x:CL_ClassKey list). CL_ClassesRun mode FF fe1 p params rd Ms x /\ T))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp [CL_checkBlockClasses_CheckM_def, CL_Except_bind_ok, CL_Except_bind_simps] >>
  strip_tac >> gvs [AllCaseEqs()] >>
  simp [CL_ClassesRun_def, EVERY_MEM, MEM_COUNT_LIST] >>
  fs [EVERY_MEM, MEM_COUNT_LIST] >>
  Cases_on `CL_classRead p.nP (CL_classNPcOf p fe1) p.recs` >>
  gvs [CL_unwrapOr_CheckM_def] >> metis_tac []
QED

(* Lean: ConLeche.mapM_ok_length  Verify_Inductives_GenRecRun.lean:239 *)
Theorem CL_mapM_ok_length:
  !(f:'alpha -> ('eps, 'beta) CL_Except) (l:'alpha list) (l':'beta list).
    CL_List_mapM_exc f l = CL_Except_ok l' ==> LENGTH l' = LENGTH l
Proof
  gen_tac >> Induct >> simp [CL_List_mapM_exc_def, CL_Except_bind_ok] >>
  rpt strip_tac >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.mapM_ok_getElem?  Verify_Inductives_GenRecRun.lean:252 *)
Theorem CL_mapM_ok_getElemQ:
  !(f:'alpha -> ('eps, 'beta) CL_Except) (l:'alpha list) (l':'beta list).
    CL_List_mapM_exc f l = CL_Except_ok l' ==>
    (!(i:num) (a:'alpha). oEL i l = SOME a ==> (?(b:'beta). oEL i l' = SOME b /\ f a = CL_Except_ok b))
Proof
  gen_tac >> Induct >> simp [CL_List_mapM_exc_def, CL_Except_bind_ok, listTheory.oEL_THM] >>
  rpt strip_tac >> gvs [] >> Cases_on `i` >> gvs [listTheory.oEL_THM] >> metis_tac []
QED

(* Lean: ConLeche.classesNfs_run  Verify_Inductives_GenRecRun.lean:268 *)
Theorem CL_classesNfs_run:
  !(mode:CL_CheckMode) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (tbl:CL_NestCtorNf list) (FF:num) (Ms0:CL_TargetMajor list) (Ms:CL_TargetMajor list).
    CL_classesNfs_CheckM (CL_fueledOps mode FF) env p formerTys tbl Ms0 = CL_Except_ok Ms ==>
    LENGTH Ms = LENGTH Ms0 /\
    (!(i:num) (M0:CL_TargetMajor).
       oEL i Ms0 = SOME M0 ==>
       (?(nfs:CL_NestCtorNf list).
          oEL i Ms =
            SOME
              (<| ind := M0.ind ; lvls := M0.lvls ; ds := M0.ds ; nPc := M0.nPc ; nIdx := M0.nIdx ; ctors := M0.ctors ; member := M0.member ; nfs := nfs ; pfvs := M0.pfvs |> : CL_TargetMajor) /\
          CL_targetMajorNfs_CheckM (CL_fueledOps mode FF) env p formerTys M0.pfvs M0.lvls M0.ds M0.ctors tbl =
            CL_Except_ok nfs))
Proof
  rpt gen_tac >> qid_spec_tac `Ms` >> Induct_on `Ms0` >>
  simp [CL_classesNfs_CheckM_def, CL_Except_bind_ok, listTheory.oEL_THM] >>
  rpt strip_tac >> gvs [] >> TRY (Cases_on `i` >> gvs [listTheory.oEL_THM]) >> metis_tac []
QED

(* Lean: ConLeche.ClassCtorRun  Verify_Inductives_GenRecRun.lean:299 *)
Definition CL_ClassCtorRun_def:
  CL_ClassCtorRun (mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    (c:num)
    (ctor:CL_ConstantVal # num)
    (x:CL_ClassCtor)
    (E:CL_NestCtorNf list)
    (e0:CL_NestCtorNf)
    (s:num)
    (ihs:(num # num) list)
    (fvs:CL_Expr list)
    (oo:CL_Expr) <=>
    E =
      FILTER (\(x1:CL_NestCtorNf). x1.ctor = (FST ctor).name)
        (CL_List_getD Ms c CL_instInhabitedTargetMajor).nfs /\
    CL_List_headQ E = SOME e0 /\
    CL_classMinorSlot_CheckM rd c (FST ctor).name = CL_Except_ok (s, ihs) /\
    CL_openPisAtFvars (SND ctor) e0.ty (p.nP + CL_BlockShape_k p) = SOME (fvs, oo) /\
    CL_classFieldsOf_CheckM p (FST ctor).name ihs 0 fvs = CL_Except_ok x.kinds /\
    CL_classFieldsAgree_CheckM (CL_fueledOps mode FF) env p formerTys Ms fvs (FST ctor).name E 0 x.kinds =
      CL_Except_ok () /\
    CL_instPisWith (CL_List_getD Ms c CL_instInhabitedTargetMajor).ds
      (CL_targetCtorAt (CL_List_getD Ms c CL_instInhabitedTargetMajor) (FST ctor)) =
      SOME x.tyD /\
    x =
      (<| cv := FST ctor ; nF := SND ctor ; kinds := x.kinds ; tyD := x.tyD ; tyN := e0.ty |> : CL_ClassCtor)
End
