Theory CL3_Model_Inductives_StreamRecsSwap_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck
  CLT3_Kernel_CoreDefs CL3_Verify_Inductives_StreamRecsInv_1 CL3_Verify_Inductives_StreamRecsInv_2
  CL3_Verify_Extend_RecsTy_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_BlockTail_1
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_Inductives_StreamRecsSwap_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem CL_streamRecs_nil_cons[local]:
  (!out. CL_streamRecs [] out = []) /\ (!recs. CL_streamRecs recs [] = []) /\
  (!rc recs g out. CL_streamRecs (rc::recs) (g::out) =
     ((<| name := (FST g).name ; levelParams := (FST g).levelParams ; type := rc.cvR.type |> : CL_ConstantVal),
      (FST (SND g), MAP (\(x:CL_RecRule). x.rhs) rc.rules)) :: CL_streamRecs recs out)
Proof
  rw[CL_streamRecs_def] >> Cases_on `recs` >> simp[]
QED

(* Lean: ConLeche.Model.swapTyList_streamRecs  Model_Inductives_StreamRecsSwap.lean:236 *)
Theorem CL_Model_swapTyList_streamRecs:
  !(q:CL_BlockShape) (m:num) (recs:CL_RecShape list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (env0:CL_Env) (env3:CL_Env).
    LENGTH out = LENGTH recs ==>
    (!(g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)). MEM g out ==> ~CL_reservedRecName (FST g).name) ==>
    CL_SwapTyList env0.consts env3.consts ==>
    env3.tables = env0.tables ==>
    CL_SwapTyList (CL_consBlockRecsT q m out env0).consts
      (CL_consBlockRecsT q m (CL_streamRecs recs out) env3).consts
Proof
  Induct_on `recs` >> rpt gen_tac >> Cases_on `out` >>
  simp[CL_streamRecs_nil_cons, CL_consBlockRecsT_def] >>
  rpt strip_tac >> PairCases_on `h'` >> gvs[CL_consBlockRecsT_def] >>
  first_x_assum irule >> simp[] >>
  irule (cj 2 CL_SwapTyList_rules) >> simp[CL_SwapPairTy_def] >>
  first_x_assum (qspec_then `(h'0,h'1,h'2)` mp_tac) >> simp[]
QED

(* Lean: ConLeche.Model.find?_consBlockRecsT_of_not_mem  Model_Inductives_StreamRecsSwap.lean:257 *)
Theorem CL_Model_findQ_consBlockRecsT_of_not_mem:
  !(q:CL_BlockShape) (n:CL_Name) (m:num) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (env:CL_Env).
    (!(t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)). MEM t out ==> (FST t).name <> n) ==>
    CL_Env_findQ (CL_consBlockRecsT q m out env) n = CL_Env_findQ env n
Proof
  Induct_on `out` >- simp[CL_consBlockRecsT_def] >>
  gen_tac >> PairCases_on `h` >> strip_tac >> rpt gen_tac >> strip_tac >>
  simp[CL_consBlockRecsT_def] >>
  `!t. MEM t out ==> (FST t).name <> n` by metis_tac[MEM] >>
  first_x_assum drule >> disch_then (fn th => simp[th]) >>
  Cases_on `env` >> simp[CL_Env_findQ_cons, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  IF_CASES_TAC >- (qpat_x_assum `!t. MEM t (_::_) ==> _` (qspec_then `(h0,h1,h2)` mp_tac) >> simp[]) >>
  AP_THM_TAC >> AP_TERM_TAC >> simp[CL_Env_component_equality]
QED
