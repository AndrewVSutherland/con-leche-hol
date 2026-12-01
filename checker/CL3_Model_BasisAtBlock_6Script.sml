Theory CL3_Model_BasisAtBlock_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Verify_EnvPreds CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Basis CLT3_Kernel_Canon CL3_Kernel_Canon_1
  CL3_Model_BasisRename_1 CL3_Model_BasisRename_2 CL3_Model_BasisRename_3 CL3_Model_BasisRename_4
  CL3_Model_BasisRename_5 CL3_Model_BasisRename_6 CL3_Model_BasisAtBlock_1 CL3_Model_BasisAtBlock_2
  CL3_Model_BasisAtBlock_3 CL3_Model_BasisAtBlock_4 CL3_Model_BasisAtBlock_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.pinRulesLF  Model_BasisAtBlock.lean:824 *)
Definition CL_Model_pinRulesLF_def:
  ((CL_Model_pinRulesLF : CL_ConstantInfo -> bool) (CL_ConstantInfo_recInfo _ _ _ _ rules) <=>
     EVERY (\(r:CL_RecRule). NULL (CL_ConstantInfo_toConstantVal (CL_pinnedInfo r.ctor)).levelParams) rules) /\
  ((CL_Model_pinRulesLF : CL_ConstantInfo -> bool) _ <=> T)
End

(* Lean: ConLeche.Model.hlf_of  Model_BasisAtBlock.lean:830 *)
Theorem CL_Model_hlf_of:
  !(L0:CL_ConstantInfo list).
    (!(p:CL_ConstantInfo). MEM p L0 ==> CL_Model_pinRulesLF p) ==>
    (!(p:CL_ConstantInfo).
       MEM p L0 ==>
       (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
          p = CL_ConstantInfo_recInfo cv mI rP isK rules ==>
          (!(r:CL_RecRule).
             MEM r rules ==> (CL_ConstantInfo_toConstantVal (CL_pinnedInfo r.ctor)).levelParams = [])))
Proof
  rpt strip_tac >> gvs [] >>
  qpat_x_assum `!p. MEM p L0 ==> _` drule >>
  simp [CL_Model_pinRulesLF_def, EVERY_MEM, NULL_EQ] >>
  disch_then drule >> simp []
QED

(* Lean: ConLeche.Model.pinAgrees_cv  Model_BasisAtBlock.lean:839 *)
Theorem CL_Model_pinAgrees_cv:
  !(c:CL_ConstantInfo) (c':CL_ConstantInfo).
    CL_pinAgrees c c' ==>
    CL_ConstantInfo_toConstantVal c = CL_ConstantInfo_toConstantVal c' /\
    CL_Model_conKind c = CL_Model_conKind c'
Proof
  rpt gen_tac >> Cases_on `c` >> Cases_on `c'` >>
  simp [CL_pinAgrees_def, CL_ConstantInfo_toConstantVal_def, CL_Model_conKind_def] >>
  strip_tac >>
  TRY (drule CL_ConstantInfo_eq_of_beqP >> simp []) >>
  TRY (drule CL_ConstantVal_eq_of_beqP >> simp [])
QED
