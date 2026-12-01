Theory CL3_Model_Inductives_GenRecFit1_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Model_Env_Laws CLT_Semantics_Interp CLT_Semantics_Sat
  CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote_VClosed CL_Model_Rules_RedSoundKit_3 CLT3_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Model_Rules_Motive
  CLT_Verify_Denote CLT_Verify_Denote_Lemmas CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Kernel_TypeChecker_1 CL3_Model_Cover_1
  CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_GenClsSem_1 CL3_Model_Inductives_GenClsSem_2
  CL3_Model_Inductives_GenClsSem_3 CL3_Model_Inductives_GenClsSem_4 CL3_Model_Inductives_TargetRuleData_1
  CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
  CL3_Model_Inductives_TargetClasses_7 CL3_Model_Inductives_TargetClasses_8 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_Inductives_GenRecFit1_1 CL3_Model_Inductives_GenRecFit1_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.stripPis_isSome_of_lfpCtor  Model_Inductives_GenRecFit1.lean:296 *)
Theorem CL_Model_stripPis_isSome_of_lfpCtor:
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
                IS_SOME (CL_Expr_stripPis (CL_Model_tgtMajor out j).nPc (FST ctor).type)))))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Model_GenClsRd _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp [CL_Model_GenClsRd_def] >> strip_tac >>
  qabbrev_tac `D = CL_Model_tgtClsD d Dc out j` >>
  qabbrev_tac `mm = CL_Model_tgtClsM mc pp out j` >>
  `CL_Model_LfpOwn envC D` by
    (qpat_x_assum `CL_Model_LfpCover _ _ _ _` mp_tac >>
     simp [CL_Model_LfpCover_def] >> strip_tac >>
     qpat_x_assum `!D'. MEM D' _ ==> CL_Model_LfpOwn envC D'`
       (qspec_then `D` irule) >>
     first_assum ACCEPT_TAC) >>
  qpat_x_assum `!k ct. oEL k _ = SOME ct ==> _`
    (qspecl_then [`i`, `ctor`] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_x_assum `CL_Model_LfpOwn envC D` mp_tac >>
  simp [CL_Model_LfpOwn_def] >> strip_tac >>
  qpat_x_assum `!c. c < D.k ==> !k. k < D.nctors c ==> _`
    (qspec_then `mm` mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  disch_then (qspec_then `i` mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
  gvs [] >>
  irule CL_stripPis_isSome_of_le >>
  qexists_tac `LENGTH (CL_Model_tgtMajor out j).ds + SND ctor` >>
  simp []
QED
