Theory CL3_Model_Inductives_TargetNodeDynOf_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CL3_Model_Inductives_TargetNodeDynOf_1
  CL3_Model_Inductives_TargetNodeDynOf_2 CL3_Model_Inductives_TargetNodeDynOf_3
  CL3_Model_Inductives_TargetNodeDynOf_4 CL3_Model_Inductives_TargetNodeDynOf_5
  CL3_Model_Inductives_TargetNodeDynOf_6 CL3_Model_Inductives_TargetNodeDynOf_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.stack_suffix  Model_Inductives_TargetNodeDynOf.lean:824 *)
Theorem CL_Model_stack_suffix:
  !(X:CL_NestHole list) (G:CL_NestHole list) (A:CL_NestHole list) (prog:CL_NestHole list).
    prog = X ++ G ++ A ==>
    (!(i:num).
       LENGTH A <= i ==> i <= LENGTH prog ==> (?(Y:CL_NestHole list). DROP (LENGTH prog - i) prog = Y ++ A))
Proof
  rpt strip_tac >> gvs [] >>
  qexists_tac ‘DROP (LENGTH X + LENGTH G + LENGTH A - i) (X ++ G)’ >>
  ‘LENGTH A + (LENGTH G + LENGTH X) - i <= LENGTH (X ++ G) /\ X ++ G ++ A = (X ++ G) ++ A’ by simp [] >>
  pop_assum (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  drule_then (qspec_then ‘A’ assume_tac) DROP_APPEND1 >> gvs []
QED
