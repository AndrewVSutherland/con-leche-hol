Theory CL3_Model_Inductives_GenRuleFree_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Prelude CLT3_Kernel_Error CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_GenRec CLT_Kernel_Expr CLT_Kernel_Name
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Inductives_GenRecRun_1
  CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4
  CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7
  CL3_Verify_Inductives_GenRecRun_8 CL3_Kernel_Inductives_GenRec_1 CL3_Model_Inductives_GenRuleFree_1
  CL3_Model_Inductives_GenRuleFree_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.classCtorRun_unique  Model_Inductives_GenRuleFree.lean:475 *)
Theorem CL_Model_classCtorRun_unique:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape) (formerTys:CL_Expr list) (rd:CL_ClassRead) (Ms:CL_TargetMajor list) (c:num) (ctor:CL_ConstantVal # num) (x:CL_ClassCtor) (x':CL_ClassCtor) (CC:CL_NestCtorNf list # CL_NestCtorNf # num # (num # num) list # CL_Expr list # CL_Expr).
    CL_ClassCtorRun mode FF env p formerTys rd Ms c ctor x (FST CC) (FST (SND CC)) (FST (SND (SND CC)))
      (FST (SND (SND (SND CC))))
      (FST (SND (SND (SND (SND CC)))))
      (SND (SND (SND (SND (SND CC))))) ==>
    (!(C':CL_NestCtorNf list # CL_NestCtorNf # num # (num # num) list # CL_Expr list # CL_Expr).
       CL_ClassCtorRun mode FF env p formerTys rd Ms c ctor x' (FST C') (FST (SND C')) (FST (SND (SND C')))
         (FST (SND (SND (SND C'))))
         (FST (SND (SND (SND (SND C')))))
         (SND (SND (SND (SND (SND C'))))) ==>
       x = x')
Proof
  PURE_REWRITE_TAC [CL_ClassCtorRun_def] >> rpt strip_tac >>
  `FST (SND CC) = FST (SND C')` by metis_tac [SOME_11] >>
  `FST (SND (SND (SND CC))) = FST (SND (SND (SND C')))` by
    metis_tac [CL_Except_11, PAIR_EQ] >>
  `FST (SND (SND (SND (SND CC)))) = FST (SND (SND (SND (SND C'))))` by
    metis_tac [SOME_11, PAIR_EQ] >>
  `x.kinds = x'.kinds` by metis_tac [CL_Except_11] >>
  `x.tyD = x'.tyD` by metis_tac [SOME_11] >>
  metis_tac []
QED
