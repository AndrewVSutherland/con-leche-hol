Theory CL3_Verify_EnvExt_Rel_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT3_Kernel_Error CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT_Kernel_PropWhen CLT_Kernel_Level CL3_Kernel_Core_1 CL3_Kernel_Core_2
  CL3_Verify_EnvExt_Reads_1 CL3_Verify_EnvExt_Reads_2 CL3_Verify_EnvExt_Reads_3 CL3_Verify_EnvExt_Reads_4
  CL3_Verify_EnvExt_Reads_5 CL3_Verify_EnvExt_Rel_1 CL3_Verify_EnvExt_Rel_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.formerNeverZeroAt_rel  Verify_EnvExt_Rel.lean:389 *)
Theorem CL_Verify_formerNeverZeroAt_rel:
  !(env1:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(cvT:CL_ConstantVal) (caps:CL_IndCaps) (us:CL_Level list).
       CL_Verify_Res env1 cvT.type ==>
       CL_Verify_Rel CL_Verify_TT (CL_formerNeverZeroAt_CheckM r2.whnf cvT caps us)
         (CL_formerNeverZeroAt_CheckM r1.whnf cvT caps us))
Proof
  rpt strip_tac >>
  `!n d e. CL_Verify_Res env1 e ==>
       CL_formerSortLoop_CheckM r2.whnf d n e =
       CL_formerSortLoop_CheckM r1.whnf d n e` by
    metis_tac [CL_Verify_formerSortLoop_rel, CL_Verify_Rel_def] >>
  Cases_on `CL_formerResSort cvT.type` >>
  simp [CL_formerNeverZeroAt_CheckM_def, CL_Verify_Rel_def,
        CL_Verify_TT_def, CL_Verify_res_inst]
QED

Theorem ctorFamily_res[local]:
  !env n cv caps.
    CL_Verify_StoredFacts env /\
    CL_ctorFamily (CL_Env_findQ env) n = SOME (cv,caps) ==>
    CL_Verify_Res env cv.type
Proof
  rpt gen_tac >>
  Cases_on `CL_Env_findQ env n` >> simp [CL_ctorFamily_def] >>
  Cases_on `x` >> gvs [CL_ctorFamily_def] >> strip_tac >>
  drule CL_Verify_StoredFacts_type >>
  disch_then (qspecl_then [`n`, `CL_ConstantInfo_indInfo cv caps`] mp_tac) >>
  simp [CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.Verify.iotaCase3At_rel  Verify_EnvExt_Rel.lean:399 *)
Theorem CL_Verify_iotaCase3At_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    CL_Verify_EnvExt env1 env2 ==>
    (!(isK:bool) (TT:CL_Name).
       IS_SOME (CL_Env_findQ env1 TT) ==>
       (!(us:CL_Level list).
          CL_Verify_Rel CL_Verify_TT (CL_iotaCase3At_CheckM r2.whnf (CL_Env_findQ env2) isK TT us)
            (CL_iotaCase3At_CheckM r1.whnf (CL_Env_findQ env1) isK TT us)))
Proof
  rpt strip_tac >>
  `CL_Env_findQ env2 TT = CL_Env_findQ env1 TT` by
    metis_tac [CL_Verify_EnvExt_find_of_isSome] >>
  `CL_ctorFamily (CL_Env_findQ env2) TT = CL_ctorFamily (CL_Env_findQ env1) TT` by
    simp [CL_ctorFamily_def] >>
  Cases_on `isK` >>
  simp [CL_iotaCase3At_CheckM_def, CL_Verify_Rel_def, CL_Verify_TT_def] >>
  Cases_on `CL_ctorFamily (CL_Env_findQ env1) TT` >> simp [] >>
  PairCases_on `x` >> simp [] >>
  `CL_Verify_Res env1 x0.type` by
    metis_tac [ctorFamily_res, CL_Verify_EnvExt_def] >>
  `CL_formerNeverZeroAt_CheckM r2.whnf x0 x1 us =
   CL_formerNeverZeroAt_CheckM r1.whnf x0 x1 us` by
    metis_tac [CL_Verify_formerNeverZeroAt_rel, CL_Verify_Rel_def] >>
  simp []
QED

(* Lean: ConLeche.Verify.familyNeverZeroAt_rel  Verify_EnvExt_Rel.lean:430 *)
Theorem CL_Verify_familyNeverZeroAt_rel:
  !(env1:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    (!(cvT:CL_ConstantVal) (caps:CL_IndCaps) (us:CL_Level list).
       CL_Verify_Res env1 cvT.type ==>
       CL_Verify_Rel CL_Verify_TT (CL_familyNeverZeroAt_CheckM r2.whnf cvT caps us)
         (CL_familyNeverZeroAt_CheckM r1.whnf cvT caps us))
Proof
  rpt strip_tac >>
  Cases_on `caps.neverZero` >>
  simp [CL_familyNeverZeroAt_CheckM_def, CL_Verify_Rel_def, CL_Verify_TT_def] >>
  metis_tac [CL_Verify_formerNeverZeroAt_rel, CL_Verify_Rel_def]
QED

(* Lean: ConLeche.Verify.iotaCaseAt_rel  Verify_EnvExt_Rel.lean:439 *)
Theorem CL_Verify_iotaCaseAt_rel:
  !(env1:CL_Env) (env2:CL_Env) (r2:CL_CoreFns_CheckM) (r1:CL_CoreFns_CheckM).
    CL_Verify_KR env1 r2 r1 ==>
    CL_Verify_EnvExt env1 env2 ==>
    (!(isK:bool) (TT:CL_Name).
       IS_SOME (CL_Env_findQ env1 TT) ==>
       (!(us:CL_Level list).
          CL_Verify_Rel CL_Verify_TT (CL_iotaCaseAt_CheckM r2.whnf (CL_Env_findQ env2) isK TT us)
            (CL_iotaCaseAt_CheckM r1.whnf (CL_Env_findQ env1) isK TT us)))
Proof
  rpt strip_tac >>
  `CL_Env_findQ env2 TT = CL_Env_findQ env1 TT` by
    metis_tac [CL_Verify_EnvExt_find_of_isSome] >>
  `CL_iotaNoCert (CL_Env_findQ env2) isK TT (LENGTH us) =
   CL_iotaNoCert (CL_Env_findQ env1) isK TT (LENGTH us)` by
    simp [CL_iotaNoCert_def, CL_ctorFamily_def] >>
  Cases_on `CL_iotaNoCert (CL_Env_findQ env1) isK TT (LENGTH us)` >>
  simp [CL_iotaCaseAt_CheckM_def, CL_Verify_Rel_def, CL_Verify_TT_def] >>
  metis_tac [CL_Verify_iotaCase3At_rel, CL_Verify_Rel_def]
QED
