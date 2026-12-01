Theory CL3_Semantics_Inductives_BlockConsFind_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Level
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Level
  CL3_Kernel_Inductives_SumInstall_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_Inductives_BlockInv_1 CL3_Verify_Inductives_BlockInv_2
  CL3_Verify_Inductives_BlockInv_3 CL3_Verify_Inductives_BlockInv_4 CL3_Kernel_TypeChecker_1
  CL3_Verify_Extend_Inversions_1 CL3_Kernel_CheckerBase_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.consSumCtors_find?_of_not_mem  Semantics_Inductives_BlockConsFind.lean:31 *)
Theorem CL_Semantics_consSumCtors_findQ_of_not_mem:
  !(nP:num) (TT:CL_Name) (n:CL_Name) (ctorList:(CL_ConstantVal # num) list) (env:CL_Env).
    ~MEM n (MAP (\(x:CL_ConstantVal # num). (FST x).name) ctorList) ==>
    CL_Env_findQ (CL_consSumCtors nP TT ctorList env) n = CL_Env_findQ env n
Proof
  rpt gen_tac >> qid_spec_tac `env` >> qid_spec_tac `ctorList` >>
  Induct >> simp [CL_consSumCtors_def] >> rpt strip_tac >>
  simp [CL_Env_findQ_def, FIND_thm, CL_ConstantInfo_name_def,
        CL_ConstantInfo_toConstantVal_def, EQ_SYM_EQ]
QED

(* Lean: ConLeche.Semantics.consBlockInds_find?_of_ne  Semantics_Inductives_BlockConsFind.lean:50 *)
Theorem CL_Semantics_consBlockInds_findQ_of_ne:
  !(p1:CL_BlockShape) (isRec:bool) (n:CL_Name) (formers:CL_ConstantVal list) (i:num) (env:CL_Env).
    (!(cv:CL_ConstantVal). MEM cv formers ==> cv.name <> n) ==>
    CL_Env_findQ (CL_consBlockInds p1 isRec formers i env) n = CL_Env_findQ env n
Proof
  rpt gen_tac >> qid_spec_tac `env` >> qid_spec_tac `i` >>
  qid_spec_tac `formers` >> Induct >> simp [CL_consBlockInds_def] >>
  rpt strip_tac >>
  simp [CL_Env_findQ_def, FIND_thm, CL_ConstantInfo_name_def,
        CL_ConstantInfo_toConstantVal_def, EQ_SYM_EQ]
QED

(* Lean: ConLeche.Semantics.consBlockCtors_find?_of_ne  Semantics_Inductives_BlockConsFind.lean:63 *)
Theorem CL_Semantics_consBlockCtors_findQ_of_ne:
  !(nP:num) (n:CL_Name) (groups:(CL_Name # (CL_ConstantVal # num) list) list) (env:CL_Env).
    (!(g:CL_Name # (CL_ConstantVal # num) list).
       MEM g groups ==> ~MEM n (MAP (\(x:CL_ConstantVal # num). (FST x).name) (SND g))) ==>
    CL_Env_findQ (CL_consBlockCtors nP groups env) n = CL_Env_findQ env n
Proof
  rpt gen_tac >> qid_spec_tac `env` >> qid_spec_tac `groups` >>
  Induct >- simp [CL_consBlockCtors_def] >>
  rpt gen_tac >> PairCases_on `h` >>
  simp [CL_consBlockCtors_def, DISJ_IMP_THM, FORALL_AND_THM] >>
  metis_tac [CL_Semantics_consSumCtors_findQ_of_not_mem]
QED

(* Lean: ConLeche.Semantics.consSumCtors_find?_indInfo  Semantics_Inductives_BlockConsFind.lean:75 *)
Theorem CL_Semantics_consSumCtors_findQ_indInfo:
  !(nP:num) (TT:CL_Name) (n:CL_Name) (cv:CL_ConstantVal) (caps:CL_IndCaps) (ctorList:(CL_ConstantVal # num) list) (env:CL_Env).
    CL_Env_findQ (CL_consSumCtors nP TT ctorList env) n = SOME (CL_ConstantInfo_indInfo cv caps) ==>
    CL_Env_findQ env n = SOME (CL_ConstantInfo_indInfo cv caps)
Proof
  rpt gen_tac >> qid_spec_tac `env` >> qid_spec_tac `ctorList` >>
  Induct >> simp [CL_consSumCtors_def] >> rpt gen_tac >> disch_tac >>
  first_x_assum drule >> Cases_on `(FST h).name = n` >>
  gvs [CL_Env_findQ_def, FIND_thm, CL_ConstantInfo_name_def,
       CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.Semantics.consBlockCtors_find?_indInfo  Semantics_Inductives_BlockConsFind.lean:91 *)
Theorem CL_Semantics_consBlockCtors_findQ_indInfo:
  !(nP:num) (n:CL_Name) (cv:CL_ConstantVal) (caps:CL_IndCaps) (groups:(CL_Name # (CL_ConstantVal # num) list) list) (env:CL_Env).
    CL_Env_findQ (CL_consBlockCtors nP groups env) n = SOME (CL_ConstantInfo_indInfo cv caps) ==>
    CL_Env_findQ env n = SOME (CL_ConstantInfo_indInfo cv caps)
Proof
  rpt gen_tac >> qid_spec_tac `env` >> qid_spec_tac `groups` >>
  Induct >- simp [CL_consBlockCtors_def] >>
  rpt gen_tac >> PairCases_on `h` >> simp [CL_consBlockCtors_def] >>
  metis_tac [CL_Semantics_consSumCtors_findQ_indInfo]
QED

(* Lean: ConLeche.Semantics.checkBlockInds_fresh  Semantics_Inductives_BlockConsFind.lean:102 *)
Theorem CL_Semantics_checkBlockInds_fresh:
  !(mode:CL_CheckMode) (env:CL_Env) (envI:CL_Env) (p:CL_BlockShape) (isRec:bool) (p1:CL_BlockShape) (FF:num).
    CL_checkBlockInds_CheckM (CL_fueledOps mode FF) env p isRec = CL_Except_ok (envI, p1) ==>
    (!(cv:CL_ConstantVal). MEM cv (CL_BlockShape_formers p) ==> CL_Env_findQ env cv.name = NONE)
Proof
  rpt gen_tac >> strip_tac >> drule CL_checkBlockInds_checked >>
  simp [CL_BlockShape_formers_def, MEM_MAP] >>
  metis_tac [CL_checkConstantVal_inv]
QED
