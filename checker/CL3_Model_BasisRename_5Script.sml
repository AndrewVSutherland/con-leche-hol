Theory CL3_Model_BasisRename_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_EvalLemmas CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT_Kernel_Name CLT_Kernel_Basis_Names CLT3_Kernel_CoreDefs CLT_Verify_EnvPreds
  CLT_Kernel_Env CLT_Kernel_Expr CL3_Model_DivMod_1 CL3_Model_DivMod_2 CL3_Verify_PinRen_1 CL3_Verify_PinRen_2
  CL3_Verify_PinRen_3 CL3_Kernel_CoreDefs_1 CL3_Verify_EnvGuards_1 CL3_Verify_Denote_Install_1
  CL3_Verify_Denote_Install_2 CL3_Model_BasisRename_1 CL3_Model_BasisRename_2 CL3_Model_BasisRename_3
  CL3_Model_BasisRename_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());
val _ = computeLib.add_funs [CL_EvalLemmasTheory.CL_Char_ofNatAux_eq_compute];

(* Lean: ConLeche.Model.natOpNames_nonres  Model_BasisRename.lean:738 *)
Theorem CL_Model_natOpNames_nonres:
  !(c:CL_Name). MEM c (CL_natOpNames ++ CL_natDivModNames) ==> ~MEM c CL_reservedBasisNames
Proof
  simp [MEM_APPEND, CL_natOpNames_def, CL_natDivModNames_def] >>
  gen_tac >> strip_tac >> gvs [] >> EVAL_TAC
QED

(* Lean: ConLeche.Model.dmValNames_noLps  Model_BasisRename.lean:741 *)
Theorem CL_Model_dmValNames_noLps:
  !(c:CL_Name).
    MEM c CL_natDivModNames ==>
    (!(n:CL_Name).
       MEM n (CL_Model_dmValNames c) ==> (CL_ConstantInfo_toConstantVal (CL_pinnedInfo n)).levelParams = [])
Proof
  simp [CL_natDivModNames_def] >> rpt strip_tac >> gvs [] >>
  qpat_x_assum `MEM _ _` mp_tac >> CONV_TAC (LAND_CONV EVAL) >>
  strip_tac >> gvs [] >> EVAL_TAC
QED

Theorem boolNames_nonres[local]:
  ~MEM CL_boolName CL_reservedBasisNames /\
  ~MEM CL_boolTrueName CL_reservedBasisNames /\
  ~MEM CL_boolFalseName CL_reservedBasisNames
Proof
  EVAL_TAC
QED

(* Lean: ConLeche.Model.natOpGuard_ren  Model_BasisRename.lean:744 *)
Theorem CL_Model_natOpGuard_ren:
  !(env:CL_Env) (env':CL_Env).
    CL_Verify_RenEnv env env' ==>
    (!(c:CL_Name).
       MEM c (CL_natOpNames ++ CL_natDivModNames) ==> (CL_natOpGuard env' c <=> CL_natOpGuard env c))
Proof
  rpt strip_tac >>
  drule CL_Verify_RenEnv_find_nonres >> disch_tac >>
  `!n. MEM n (CL_natOpDeps c) ==> CL_Env_findQ env' n = CL_Env_findQ env n`
    by metis_tac [CL_Model_natOpDeps_nonres] >>
  `EVERY (\n. IS_SOME (CL_Env_findQ env' n)) (CL_natOpDeps c) <=>
   EVERY (\n. IS_SOME (CL_Env_findQ env n)) (CL_natOpDeps c)`
    by (simp [EVERY_MEM] >> metis_tac []) >>
  `CL_Env_findQ env' CL_boolTrueName = CL_Env_findQ env CL_boolTrueName /\
   CL_Env_findQ env' CL_boolFalseName = CL_Env_findQ env CL_boolFalseName`
    by metis_tac [boolNames_nonres] >>
  `CL_natLitSupported env' <=> CL_natLitSupported env`
    by metis_tac [CL_Verify_RenEnv_natLit] >>
  asm_rewrite_tac [CL_natOpGuard_def]
QED

(* Lean: ConLeche.Model.natOpDepsOk_ren  Model_BasisRename.lean:755 *)
Theorem CL_Model_natOpDepsOk_ren:
  !(env:CL_Env) (env':CL_Env).
    CL_Verify_RenEnv env env' ==>
    (!(c:CL_Name).
       MEM c (CL_natOpNames ++ CL_natDivModNames) ==>
       EVERY (CL_natOpPinnedOk env) (CL_natOpDeps c) ==>
       EVERY (CL_natOpPinnedOk env') (CL_natOpDeps c))
Proof
  rpt strip_tac >>
  drule CL_Verify_RenEnv_find_nonres >> disch_tac >>
  `!n. MEM n (CL_natOpDeps c) ==> CL_Env_findQ env' n = CL_Env_findQ env n`
    by metis_tac [CL_Model_natOpDeps_nonres] >>
  `CL_Env_findQ env' CL_boolName = CL_Env_findQ env CL_boolName`
    by metis_tac [boolNames_nonres] >>
  irule (Q.SPECL [`env`, `env'`, `c`] CL_Verify_natOpDepsOk_of_find) >>
  metis_tac []
QED
