Theory CL3_Model_Inductives_BlockAccRunCont_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_BlockInstall
  CLT_Kernel_Level CLT3_Kernel_Inductives_BlockShape CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_BlockAccRunCont_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.nestCtx_sort_eval  Model_Inductives_BlockAccRunCont.lean:227 *)
Theorem CL_Model_nestCtx_sort_eval:
  !(d:'V CL_Model_BlockData) (p:CL_BlockShape).
    p.resSort = d.resSort ==>
    (!(fvsP:CL_Expr list) (findQ:CL_Name -> CL_ConstantInfo option) (psi:CL_Name -> num).
       CL_Level_eval psi (CL_BlockShape_nestCtx p fvsP findQ).sort = CL_Model_BlockData_w d psi)
Proof
  rw [CL_BlockShape_nestCtx_def, CL_Model_BlockData_w_def]
QED
