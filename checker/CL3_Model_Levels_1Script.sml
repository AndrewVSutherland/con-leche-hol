Theory CL3_Model_Levels_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Name CL_Verify_Level_2 CLT_Kernel_Expr CLT_Kernel_Level CLT_Verify_Level
  CLT_Verify_Denote CLT_Kernel_CoreDefs CLT_Kernel_Basis_Names
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.AcvalParamsAt  Model_Levels.lean:52 *)
Definition CL_Model_AcvalParamsAt_def:
  (CL_Model_AcvalParamsAt : CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> bool) (env:CL_Env)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) <=>
    !(n:CL_Name) (ci:CL_ConstantInfo).
      CL_Env_findQ env n = SOME ci ==>
      (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
         (!(p:CL_Name). MEM p (CL_ConstantInfo_toConstantVal ci).levelParams ==> psi1 p = psi2 p) ==>
         acval n psi1 = acval n psi2)
End

(* Lean: ConLeche.Model.acvalAt_isEmpty  Model_Levels.lean:63 *)
Theorem CL_Model_acvalAt_isEmpty:
  !(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
    CL_Model_AcvalParamsAt env acval ==>
    (!(n:CL_Name) (ci:CL_ConstantInfo).
       CL_Env_findQ env n = SOME ci ==>
       NULL (CL_ConstantInfo_toConstantVal ci).levelParams ==>
       (!(psi1:CL_Name -> num) (psi2:CL_Name -> num). acval n psi1 = acval n psi2))
Proof
  rw [CL_Model_AcvalParamsAt_def, NULL_EQ] >> metis_tac [MEM]
QED

(* Lean: ConLeche.Model.acvalAt_oneParam  Model_Levels.lean:74 *)
Theorem CL_Model_acvalAt_oneParam:
  !(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
    CL_Model_AcvalParamsAt env acval ==>
    (!(n:CL_Name) (ci:CL_ConstantInfo).
       CL_Env_findQ env n = SOME ci ==>
       LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams = 1 ==>
       (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
          acval n (CL_Level_substFn psi1 (CL_ConstantInfo_toConstantVal ci).levelParams [CL_Level_zero]) =
            acval n (CL_Level_substFn psi2 (CL_ConstantInfo_toConstantVal ci).levelParams [CL_Level_zero])))
Proof
  rw [CL_Model_AcvalParamsAt_def] >>
  first_x_assum (qspecl_then [`n`, `ci`] mp_tac) >> simp [] >>
  disch_then (qspecl_then [`CL_Level_substFn psi1 (CL_ConstantInfo_toConstantVal ci).levelParams [CL_Level_zero]`,
                          `CL_Level_substFn psi2 (CL_ConstantInfo_toConstantVal ci).levelParams [CL_Level_zero]`] irule) >>
  Cases_on `(CL_ConstantInfo_toConstantVal ci).levelParams` >>
  gvs [CL_Level_substFn_def, CL_Level_eval_def]
QED

(* Lean: ConLeche.Model.acvalAt_scalar  Model_Levels.lean:93 *)
Theorem CL_Model_acvalAt_scalar:
  !(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
    CL_Model_AcvalParamsAt env acval ==>
    (!(nm:CL_Name) (f:CL_ConstantInfo option -> bool).
       f (CL_Env_findQ env nm) ==>
       ~f NONE ==>
       (!(ci:CL_ConstantInfo). f (SOME ci) ==> NULL (CL_ConstantInfo_toConstantVal ci).levelParams) ==>
       (!(psi1:CL_Name -> num) (psi2:CL_Name -> num). acval nm psi1 = acval nm psi2))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  Cases_on `CL_Env_findQ env nm` >> simp [] >>
  metis_tac [CL_Model_acvalAt_isEmpty]
QED

(* Lean: ConLeche.Model.acvalAt_one  Model_Levels.lean:106 *)
Theorem CL_Model_acvalAt_one:
  !(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
    CL_Model_AcvalParamsAt env acval ==>
    (!(nm:CL_Name) (f:CL_ConstantInfo option -> bool).
       f (CL_Env_findQ env nm) ==>
       ~f NONE ==>
       (!(ci:CL_ConstantInfo). f (SOME ci) ==> LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams = 1) ==>
       (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
          acval nm (CL_Level_substFn psi1 (CL_Verify_levelParamsAt env nm) [CL_Level_zero]) =
            acval nm (CL_Level_substFn psi2 (CL_Verify_levelParamsAt env nm) [CL_Level_zero])))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  Cases_on `CL_Env_findQ env nm` >> simp [CL_Verify_levelParamsAt_def] >>
  metis_tac [CL_Model_acvalAt_oneParam]
QED

(* Lean: ConLeche.Model.acvalAt_natPair  Model_Levels.lean:126 *)
Theorem CL_Model_acvalAt_natPair:
  !(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
    CL_Model_AcvalParamsAt env acval ==>
    CL_natLitSupported env ==>
    (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
       acval CL_natZeroName psi1 = acval CL_natZeroName psi2 /\
       acval CL_natSuccName psi1 = acval CL_natSuccName psi2)
Proof
  rw [CL_natLitSupported_def]
  >- (drule_then (fn th => mp_tac (Q.SPECL [`CL_natZeroName`, `CL_natZeroOk`] th))
        CL_Model_acvalAt_scalar >>
      `!ci. CL_natZeroOk (SOME ci) ==> NULL (CL_ConstantInfo_toConstantVal ci).levelParams`
        by (Cases >> simp [CL_natZeroOk_def, CL_ConstantInfo_toConstantVal_def]) >>
      simp [CL_natZeroOk_def])
  >- (drule_then (fn th => mp_tac (Q.SPECL [`CL_natSuccName`, `CL_natSuccOk`] th))
        CL_Model_acvalAt_scalar >>
      `!ci. CL_natSuccOk (SOME ci) ==> NULL (CL_ConstantInfo_toConstantVal ci).levelParams`
        by (Cases >> simp [CL_natSuccOk_def, CL_ConstantInfo_toConstantVal_def]) >>
      simp [CL_natSuccOk_def])
QED
