Theory CL3_Semantics_Bridge_Sound_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_NatOpPinSet CLT3_Kernel_Env
  CL3_Semantics_Inductives_DeclBlock_1 CL3_Semantics_Inductives_DeclBlock_2 CL3_Kernel_CheckDecl_1
  CL3_Semantics_DeclRun_1 CL3_Kernel_Inductives_IotaRead_1 CL3_Semantics_Bridge_DeclRun_1
  CL3_Semantics_Bridge_DeclRun_2 CL3_Semantics_Bridge_DeclRun_3 CL3_Semantics_Bridge_DeclRun_4
  CL3_Kernel_Inductives_BlockTail_1 CL3_Kernel_CheckerBase_1 CL3_Verify_Inductives_BlockShapeInv_1
  CL3_Verify_Inductives_BlockShapeInv_2 CL3_Verify_Inductives_BlockShapeInv_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.DeclIndRunDispatchK  Semantics_Bridge_Sound.lean:25 *)
Definition CL_Semantics_DeclIndRunDispatchK_def:
  (CL_Semantics_DeclIndRunDispatchK : num -> CL_Env -> CL_ConstantInfo list -> num -> CL_Env -> bool)
    (FF:num)
    (env:CL_Env)
    (block:CL_ConstantInfo list)
    (nP:num)
    (env2:CL_Env) <=>
    case CL_readBlock nP block of
      CL_Except_ok p => CL_Semantics_BlockRun FF env block p env2
    | CL_Except_error _ => F
End

(* Lean: ConLeche.Semantics.checkDeclRun_ofEnvFactsK  Semantics_Bridge_Sound.lean:37 *)
Theorem CL_Semantics_checkDeclRun_ofEnvFactsK:
  !(pins:CL_NatOpPinSet list) (FF:num) (env:CL_Env) (env2:CL_Env) (d:CL_Declaration).
    CL_checkDecl_CheckM CL_CheckMode_verified (CL_fueledOps CL_CheckMode_verified FF) pins env d =
      CL_Except_ok env2 ==>
    CL_Semantics_DeclRun FF (CL_Semantics_DeclIndRunDispatchK FF env) env d env2
Proof
  rpt gen_tac >> disch_tac >>
  qspecl_then [`pins`, `FF`, `CL_Semantics_DeclIndRunDispatchK FF env`,
                `env`, `env2`] mp_tac CL_Semantics_checkDeclRun_of >>
  impl_tac >| [ALL_TAC, disch_then (qspec_then `d` mp_tac) >> simp []] >>
  rpt gen_tac >>
  simp [CL_checkDeclKind_CheckM_def, CL_Semantics_DeclIndRunDispatchK_def] >>
  Cases_on `CL_indParamsOk nP block` >> simp [] >>
  Cases_on `CL_readBlock nP block` >> simp [CL_Except_bind_ok] >>
  rpt strip_tac >>
  rename1 `CL_readBlock nP block = CL_Except_ok p` >>
  rename1 `CL_checkBlock_CheckM _ env block p = CL_Except_ok env'` >>
  Cases_on `CL_blockReadsOk (CL_Env_findQ env') p` >> gvs [] >>
  drule_then assume_tac CL_readBlock_declared >>
  irule CL_Semantics_blockRun_of >> simp []
QED
