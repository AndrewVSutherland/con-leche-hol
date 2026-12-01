Theory CL3_Model_Inductives_TargetCallKid_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Verify_Inductives_PosNodes_1 CL3_Model_Inductives_TargetNodeAdm_1
  CL3_Model_Inductives_TargetNodeAdm_2 CL3_Model_Inductives_TargetNodeAdm_3
  CL3_Model_Inductives_TargetNodeAdm_4 CL3_Model_Inductives_TargetNodeDynOf_1
  CL3_Model_Inductives_TargetNodeDynOf_2 CL3_Model_Inductives_TargetNodeDynOf_3
  CL3_Model_Inductives_TargetNodeDynOf_4 CL3_Model_Inductives_TargetNodeDynOf_5
  CL3_Model_Inductives_TargetNodeDynOf_6 CL3_Model_Inductives_TargetNodeDynOf_7
  CL3_Model_Inductives_TargetNodeDynOf_8 CL3_Model_Inductives_TargetNodeDynOf_9
  CL3_Model_Inductives_TargetNodeDynOf_10 CL3_Model_Inductives_TargetNodeDynOf_13
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.holeOwner_kid  Model_Inductives_TargetCallKid.lean:41 *)
Theorem CL_Model_holeOwner_kid:
  !(ns:CL_PosTree list) (par:num -> num) (b:num) (b':num).
    par b' = b ==>
    b < b' ==>
    (!(u:CL_PosTree).
       CL_List_getD ns (b - 1) CL_instInhabitedPosTree = u ==>
       (!(i:num).
          CL_Model_holeOwner ns par b' i =
            (if i < LENGTH (CL_PosTree_anc u) then CL_Model_holeOwner ns par b i else b)))
Proof
  rpt strip_tac >>
  simp [CL_Model_holeOwner_def, ADD1 |> GSYM, Once CL_Model_holeOwnerF_def] >>
  Cases_on `i < LENGTH (CL_PosTree_anc u)` >> simp [] >>
  irule CL_Model_holeOwnerF_fuel >> simp []
QED
