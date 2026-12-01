Theory CL3_Model_Inductives_GenRecExtra_14
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck CLT_Kernel_ExprOps
  CLT_SetTheory_Core CLT3_Kernel_Inductives_BlockShape CL3_Model_Inductives_TargetClasses_1
  CL3_Model_Inductives_TargetClasses_2 CL3_Model_Inductives_TargetClasses_3
  CL3_Model_Inductives_TargetClasses_4 CL3_Model_Inductives_TargetClasses_5
  CL3_Model_Inductives_TargetClasses_6 CL3_Model_Inductives_TargetClasses_7
  CL3_Model_Inductives_TargetClasses_8 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Inductives_TargetRuleData_1 CL3_Model_Inductives_GenClsSem_1 CL3_Model_Inductives_GenClsSem_2
  CL3_Model_Inductives_GenClsSem_3 CL3_Model_Inductives_GenClsSem_4 CL3_Model_Inductives_GenClsSem_5
  CL3_Model_Inductives_GenClsSem_6 CL3_Model_Inductives_GenClsSem_7 CL3_Model_Inductives_GenClsSem_8
  CL3_Model_Inductives_GenClsSem_9 CL3_Model_Inductives_GenClsSem_10 CL3_Model_Inductives_GenClsSem_11
  CL3_Model_Inductives_GenClsSem_12 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3
  CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Inductives_GenRecExtra_1 CL3_Model_Inductives_GenRecExtra_2
  CL3_Model_Inductives_GenRecExtra_3 CL3_Model_Inductives_GenRecExtra_4 CL3_Model_Inductives_GenRecExtra_7
  CL3_Model_Inductives_GenRecExtra_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genCls_arity  Model_Inductives_GenRecExtra.lean:1291 *)
Theorem CL_Model_genCls_arity:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (pp:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal).
          CL_Model_LfpCover L envC (SND mpC) [] ==>
          (!(j:num) (cvI:CL_ConstantVal).
             CL_Model_GenClsRd L envC mpC d Dc mc cvc pp out j cvI ==>
             (!(i:num) (ctor:CL_ConstantVal # num).
                oEL i (CL_Model_tgtMajor out j).ctors = SOME ctor ==>
                IS_SOME (CL_Expr_stripPis ((CL_Model_tgtMajor out j).nPc + SND ctor) (FST ctor).type)))))
Proof
  rpt strip_tac >>
  fs [CL_Model_GenClsRd_def, CL_Model_LfpCover_def] >>
  qpat_x_assum ‘!D. MEM D _ ==> CL_Model_LfpOwn _ D’
    (fn h => first_assum (strip_assume_tac o REWRITE_RULE [CL_Model_LfpOwn_def] o MATCH_MP h)) >>
  qpat_x_assum ‘!jj cc. oEL jj _ = SOME cc ==> _’
    (fn h => first_assum (strip_assume_tac o MATCH_MP h)) >>
  qpat_x_assum ‘!c. c < _ ==> !jj. jj < _ ==> _’
    (fn h => qpat_x_assum ‘CL_Model_tgtClsM _ _ _ _ < _’
      (fn hm => first_assum (strip_assume_tac o MATCH_MP (MATCH_MP h hm)))) >>
  qpat_x_assum ‘_ = SOME (CL_ConstantInfo_ctorInfo (FST ctor) _ _ _)’
    (fn h => qpat_x_assum ‘_ = SOME (CL_ConstantInfo_ctorInfo _ _ _ _)’
      (fn h' => qpat_x_assum ‘(CL_Model_tgtMajor _ _).nPc = _’
        (fn hn => qpat_x_assum ‘CL_Expr_stripPis _ _ = SOME _’
          (fn hs =>
            REWRITE_TAC [hn] >>
            REWRITE_TAC [REWRITE_RULE [h, optionTheory.SOME_11, CL_ConstantInfo_11] h'] >>
            simp [hs, ONCE_REWRITE_RULE [ADD_COMM] hs]))))
QED
