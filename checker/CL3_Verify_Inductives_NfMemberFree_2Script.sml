Theory CL3_Verify_Inductives_NfMemberFree_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CL3_Verify_Inductives_NfMemberFree_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.natOpResult_const  Verify_Inductives_NfMemberFree.lean:269 *)
Theorem CL_natOpResult_const:
  !(c:CL_Name) (a:num) (b:num) (bn:CL_Name).
    CL_natOpResult c a b = SOME (CL_Expr_const bn []) ==>
    (c = CL_natBeqName \/ c = CL_natBleName) /\ (bn = CL_boolTrueName \/ bn = CL_boolFalseName)
Proof
  rw [CL_natOpResult_def] >> fs []
QED
