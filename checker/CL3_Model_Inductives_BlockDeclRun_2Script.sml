Theory CL3_Model_Inductives_BlockDeclRun_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Prelude CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env CLT3_Kernel_Env CLT_Verify_Denote CLT_Verify_Denote_VClosed
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
  CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
  CL3_Model_Inductives_BlockDeclRun_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockRecCtorTy  Model_Inductives_BlockDeclRun.lean:126 *)
Definition CL_Model_blockRecCtorTy_def:
  (CL_Model_blockRecCtorTy : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> num -> num -> (CL_Name -> num) -> CL_Term_Term)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (envC:CL_Env)
    (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list)
    (j:num)
    (i:num)
    (psi:CL_Name -> num) =
    CL_Option_getD
      (CL_Verify_denote acval envC psi 0
         (FST (CL_List_getD (SND (SND (SND (CL_List_getD rs j (CL_instInhabitedConstantVal, ([], (0, []))))))) i (CL_instInhabitedConstantVal, 0))).type)
      CL_Term_instInhabitedTerm
End

(* Lean: ConLeche.Model.domsBelow_of_getD  Model_Inductives_BlockDeclRun.lean:136 *)
Theorem CL_Model_domsBelow_of_getD:
  !(m:num) (Fs:CL_Term_Term list).
    (!(q:num).
       q < LENGTH Fs ==> CL_Term_Term_bvarsBelow (m + q) (CL_List_getD Fs q CL_Term_instInhabitedTerm)) ==>
    CL_Semantics_DomsBelow m Fs
Proof
  rpt gen_tac >> qid_spec_tac `m` >> qid_spec_tac `Fs` >>
  Induct >> simp [CL_Semantics_DomsBelow_def] >>
  rpt gen_tac >> disch_tac >> conj_tac
  >- (first_x_assum (qspec_then `0` mp_tac) >>
      simp [CL_List_getD_def, oEL_def, CL_Option_getD_def])
  >> first_x_assum irule >> rpt strip_tac >>
  first_x_assum (qspec_then `SUC q` mp_tac) >>
  simp [CL_List_getD_def, oEL_def, ADD_CLAUSES] >>
  `SUC (m + q) = m + (q + 1)` by decide_tac >> simp []
QED
