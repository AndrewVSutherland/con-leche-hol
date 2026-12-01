Theory CL3_Model_Inductives_GenRecPre_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_Term_Subst CLT_SetTheory_Core
  CLT_SetTheory_Derive_Pt CLT_Kernel_Env CL3_Semantics_Tower_BlockRecTower_1
  CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4
  CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6 CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17 CL3_Model_Inductives_GenRecPre_1
  CL3_Model_Inductives_GenRecPre_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockRecEqs_univZero  Model_Inductives_GenRecPre.lean:111 *)
Theorem CL_Model_blockRecEqs_univZero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(nCt:num -> num) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (pdoms0:(CL_Name -> num) -> num -> CL_Term_Term list) (fdoms0:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (es0:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (ihs:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (mk0:(CL_Name -> num) -> num -> num -> CL_Term_Term) (Rb0:(CL_Name -> num) -> num -> num -> CL_Term_Term) (psi:CL_Name -> num) (sigma:num -> 'V) (e:CL_Term_Term).
       MEM e (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0 psi) ==>
       L.Mem (CL_Semantics_interp L sigma e) (CL_SetTheory_univZero L))
Proof
  gen_tac >> disch_tac >> ntac 10 gen_tac >>
  simp [CL_Model_blockRecEqs_def, CL_Model_blockIotaEqsAV_def] >>
  ho_match_mp_tac CL_Semantics_forall_iotaEqsAV >>
  simp [CL_Semantics_iotaEqAV_univZero]
QED
