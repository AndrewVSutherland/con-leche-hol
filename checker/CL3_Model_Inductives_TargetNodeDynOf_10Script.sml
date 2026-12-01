Theory CL3_Model_Inductives_TargetNodeDynOf_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Verify_Inductives_PosNodes_1 CL3_Model_Inductives_TargetNodeAdm_1
  CL3_Model_Inductives_TargetNodeAdm_2 CL3_Model_Inductives_TargetNodeAdm_3
  CL3_Model_Inductives_TargetNodeAdm_4 CL3_Model_Inductives_TargetNodeDynOf_1
  CL3_Model_Inductives_TargetNodeDynOf_2 CL3_Model_Inductives_TargetNodeDynOf_3
  CL3_Model_Inductives_TargetNodeDynOf_4 CL3_Model_Inductives_TargetNodeDynOf_5
  CL3_Model_Inductives_TargetNodeDynOf_6 CL3_Model_Inductives_TargetNodeDynOf_7
  CL3_Model_Inductives_TargetNodeDynOf_8 CL3_Model_Inductives_TargetNodeDynOf_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.exists_pos  Model_Inductives_TargetNodeDynOf.lean:869 *)
Theorem CL_Model_exists_pos:
  !(ns:CL_PosTree list) (u:CL_PosTree).
    MEM u ns ==>
    (?(oo:num). oo <> 0 /\ oo <= LENGTH ns /\ CL_List_getD ns (oo - 1) CL_instInhabitedPosTree = u)
Proof
  rw [MEM_EL] >> qexists_tac ‘SUC n’ >>
  simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM]
QED

(* Lean: ConLeche.Model.holeOwnerF_fuel  Model_Inductives_TargetNodeDynOf.lean:877 *)
Theorem CL_Model_holeOwnerF_fuel:
  !(ns:CL_PosTree list) (par:num -> num) (f:num) (f':num) (b:num) (i:num).
    b < f ==> b < f' ==> CL_Model_holeOwnerF ns par f b i = CL_Model_holeOwnerF ns par f' b i
Proof
  gen_tac >> gen_tac >> Induct >- simp [] >>
  Cases >- simp [] >>
  rpt strip_tac >> simp [CL_Model_holeOwnerF_def] >>
  IF_CASES_TAC >> simp [] >>
  first_x_assum irule >> fs []
QED
