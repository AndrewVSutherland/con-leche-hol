Theory CL4_Verify_Cached_DeclPushes_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CLT_Prelude CLT3_Prelude CLT3_Kernel_FEnv CLT3_Kernel_Env CLT_Kernel_Env CLT3_Kernel_Error
  CLT3_Kernel_NatOpPinSet CLT3_Cached_ParsedC CLT3_Cached_Justify CLT3_Cached_Decls CL3_Kernel_Install_1
  CL3_Cached_Decls_1 CL3_Cached_Decls_3 CL3_Verify_Cached_DeclPushes_1 CL3_Verify_Cached_DeclPushes_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Continues the port of ConLeche/Verify/Cached/DeclPushes.lean after checker/CL3_Verify_Cached_DeclPushes_5
   (which has every declaration of that file except the two below, and checkDecls_agree). *)

(* Lean: ConLeche.Cached.checkRecordC_yields  Verify_Cached_DeclPushes.lean:743 *)
Theorem CL_Cached_checkRecordC_yields:
  !(pins:CL_NatOpPinSet list) (mode:CL_CheckMode) (J:CL_Cached_Solution option) (fe:CL_FEnv) (pd:CL_Declaration) (P:CL_FEnv -> bool).
    CL_Cached_Yields (CL_Cached_checkDeclStepC mode pins fe pd) P ==>
    (!(J':CL_Cached_Solution) (cv:CL_ConstantVal).
       J = SOME J' ==>
       CL_Cached_justifiable pd = SOME cv ==>
       CL_Cached_Yields (CL_Cached_checkRecordC mode pins J fe pd) P) ==>
    CL_Cached_Yields (CL_Cached_checkRecordC mode pins J fe pd) P
Proof
  rpt gen_tac >> rpt disch_tac >>
  Cases_on `CL_Cached_justifiable pd`
  >- (Cases_on `J` >> simp [CL_Cached_checkRecordC_def]) >>
  Cases_on `J`
  >- simp [CL_Cached_checkRecordC_def] >>
  first_x_assum irule >> simp []
QED

(* Lean: ConLeche.Cached.checkDecls_env  Verify_Cached_DeclPushes.lean:784 *)
Theorem CL_Cached_checkDecls_env:
  !(pins:CL_NatOpPinSet list) (maxNatSize:num) (mode:CL_CheckMode) (ds:CL_Declaration list) (justify:CL_Env option) (env:CL_Env).
    CL_Cached_checkDeclsWith mode pins maxNatSize ds justify = CL_Except_ok env ==>
    env = CL_streamEnv (CL_Cached_sideRecords justify ds) CL_Env_empty
Proof
  rpt strip_tac >>
  drule CL_Cached_checkDecls_run >> strip_tac >>
  drule CL_Cached_declsRun_env >>
  simp [CL_mkFEnv_def, CL_FEnv_ofParts_def]
QED
