Theory CL3_Verify_Inductives_GenRecRun_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_GenRec CLT_Kernel_Expr CLT3_Kernel_Name
  CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env CLT3_Kernel_CheckerBase
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
  CL3_Verify_ExceptBind_1 CL3_Kernel_CheckerBase_1 CL3_Verify_Inductives_GenRecRun_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem classCtor_unwrapOr_ok[local]:
  CL_unwrapOr_CheckM u err = CL_Except_ok v ==> u = SOME v
Proof
  Cases_on ‘u’ >> simp [CL_unwrapOr_CheckM_def]
QED

(* Lean: ConLeche.classCtorOf_run  Verify_Inductives_GenRecRun.lean:321 *)
Theorem CL_classCtorOf_run:
  !(mode:CL_CheckMode) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (rd:CL_ClassRead) (Ms:CL_TargetMajor list) (c:num) (ctor:CL_ConstantVal # num) (x:CL_ClassCtor) (FF:num).
    CL_classCtorOf_CheckM (CL_fueledOps mode FF) env p formerTys rd Ms c ctor = CL_Except_ok x ==>
    (?(x1:CL_NestCtorNf list # CL_NestCtorNf # num # (num # num) list # CL_Expr list # CL_Expr).
       CL_ClassCtorRun mode FF env p formerTys rd Ms c ctor x (FST x1) (FST (SND x1)) (FST (SND (SND x1)))
         (FST (SND (SND (SND x1))))
         (FST (SND (SND (SND (SND x1)))))
         (SND (SND (SND (SND (SND x1))))) /\
       T)
Proof
  rpt gen_tac >>
  simp [CL_classCtorOf_CheckM_def, Once CL_Except_bind_ok] >> strip_tac >>
  rename1 ‘CL_unwrapOr_CheckM (CL_List_headQ _) _ = CL_Except_ok e0’ >>
  fs [Once CL_Except_bind_ok] >>
  rename1 ‘CL_classMinorSlot_CheckM _ _ _ = CL_Except_ok slot’ >>
  PairCases_on ‘slot’ >> fs [Once CL_Except_bind_ok] >>
  rename1 ‘CL_unwrapOr_CheckM (CL_openPisAtFvars _ _ _) _ = CL_Except_ok opened’ >>
  PairCases_on ‘opened’ >> fs [Once CL_Except_bind_ok] >>
  fs [Once CL_Except_bind_ok] >> fs [Once CL_Except_bind_ok] >>
  gvs [] >> imp_res_tac classCtor_unwrapOr_ok >>
  qexists_tac ‘(FILTER (\n:CL_NestCtorNf. n.ctor = (FST ctor).name)
                    (CL_List_getD Ms c CL_instInhabitedTargetMajor).nfs,
                e0, slot0, slot1, opened0, opened1)’ >>
  simp [CL_ClassCtorRun_def]
QED

(* Lean: ConLeche.classCtorsOf_run  Verify_Inductives_GenRecRun.lean:342 *)
Theorem CL_classCtorsOf_run:
  !(mode:CL_CheckMode) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (rd:CL_ClassRead) (Ms:CL_TargetMajor list) (c:num) (FF:num) (cs:(CL_ConstantVal # num) list) (xs:CL_ClassCtor list).
    CL_classCtorsOf_CheckM (CL_fueledOps mode FF) env p formerTys rd Ms c cs = CL_Except_ok xs ==>
    LENGTH xs = LENGTH cs /\
    (!(j:num) (ctor:CL_ConstantVal # num).
       oEL j cs = SOME ctor ==>
       (?(x:CL_ClassCtor).
          oEL j xs = SOME x /\
          (?(x1:CL_NestCtorNf list # CL_NestCtorNf # num # (num # num) list # CL_Expr list # CL_Expr).
             CL_ClassCtorRun mode FF env p formerTys rd Ms c ctor x (FST x1) (FST (SND x1))
               (FST (SND (SND x1)))
               (FST (SND (SND (SND x1))))
               (FST (SND (SND (SND (SND x1)))))
               (SND (SND (SND (SND (SND x1))))) /\
             T)))
Proof
  rpt gen_tac >> qid_spec_tac ‘xs’ >> Induct_on ‘cs’
  >- simp [CL_classCtorsOf_CheckM_def, oEL_def] >>
  rpt gen_tac >> simp [CL_classCtorsOf_CheckM_def, CL_Except_bind_ok] >>
  strip_tac >>
  qpat_x_assum ‘!ys. _’ (drule_then strip_assume_tac) >>
  gvs [] >> rpt gen_tac >> Cases_on ‘j’ >> simp [oEL_def] >>
  strip_tac >> gvs [] >> metis_tac [CL_classCtorOf_run]
QED
