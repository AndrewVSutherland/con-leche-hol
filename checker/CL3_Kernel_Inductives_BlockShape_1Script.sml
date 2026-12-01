Theory CL3_Kernel_Inductives_BlockShape_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.BlockShape.recTgtAt  Kernel_Inductives_BlockShape.lean:170 *)
Definition CL_BlockShape_recTgtAt_def:
  (CL_BlockShape_recTgtAt : CL_BlockShape -> num -> num) (p:CL_BlockShape) (r:num) =
    (CL_List_getD p.recs r CL_instInhabitedRecShape).tgt
End

(* Lean: ConLeche.BlockShape.withSort_members  Kernel_Inductives_BlockShape.lean:195 *)
Theorem CL_BlockShape_withSort_members:
  !(p:CL_BlockShape) (s:CL_Level). (CL_BlockShape_withSort p s).members = p.members
Proof
  simp [CL_BlockShape_withSort_def]
QED
