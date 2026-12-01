Theory CL3_Verify_Cached_WalkersC_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT3_Kernel_CheckerBase CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_ExprOps
  CLT3_Kernel_Basis_Names CLT3_Cached_IndPass CLT3_Cached_ExprOpsC CLT3_Kernel_CoreDefs CLT3_Kernel_Level
  CLT3_Kernel_TrustAxioms CLT_Kernel_Env CLT3_Cached_CoreC CLT3_Kernel_Name CLT_Kernel_CoreDefs CLT3_Kernel_Env
  CLT_Kernel_ExprOps CLT3_Kernel_FEnv CLT3_Cached_CheckerC CLT3_Kernel_Core CLT3_Cached_StateC CLT_Kernel_Level
  CLT3_Kernel_Inductives_StructParts CLT3_Kernel_Inductives_BlockShape CLT3_Cached_IndPositivity
  CLT3_Kernel_Install CL3_Verify_Cached_IndWalksC_1 CL3_Verify_Cached_IndWalksC_2 CL3_Kernel_CheckerBase_1
  CL3_Kernel_DeclCheck_1 CL3_Verify_Cached_GuardsC_1 CL3_Verify_Cached_GuardsC_2 CL3_Verify_Cached_GuardsC_3
  CL3_Verify_Cached_GuardsC_4 CL3_Verify_Cached_GuardsC_5 CL3_Kernel_Inductives_StructParts_1
  CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2 CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4
  CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6 CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8
  CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10 CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12
  CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14 CL3_Verify_Cached_OpsC_15 CL3_Verify_Cached_OpsC_16
  CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18 CL3_Verify_Cached_OpsC_19 CL3_Verify_Cached_OpsC_20
  CL3_Kernel_Install_1 CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_BlockInstall_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.unresolvedConstsErrorLC_eq  Verify_Cached_WalkersC.lean:20 *)
Theorem CL_Cached_unresolvedConstsErrorLC_eq:
  CL_Cached_unresolvedConstsErrorLC = CL_unresolvedConstsErrorL
Proof
  simp [FUN_EQ_THM, CL_Cached_unresolvedConstsErrorLC_def,
        CL_unresolvedConstsErrorL_def, CL_unresolvedConstsError_def,
        CL_Expr_mentionsAnyConstC_spec]
QED

(* Lean: ConLeche.Cached.checkConstantValC_eq  Verify_Cached_WalkersC.lean:26 *)
Theorem CL_Cached_checkConstantValC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(cv:CL_ConstantVal) (a:bool) (r:bool) (s:bool).
       CL_Cached_checkConstantValC mode fe cv a r s =
         CL_checkConstantValF_CheckCM (CL_Cached_sharedOpsC mode fe) fe cv a r s)
Proof
  rw [CL_Cached_checkConstantValC_def, CL_checkConstantValF_CheckCM_def,
      CL_Expr_allLevelParamsDefinedC_spec, CL_Cached_constsResolveFC_spec,
      CL_Cached_unresolvedConstsErrorLC_eq, CL_Cached_sharedOpsC_def,
      CL_Cached_opI_def, CL_Cached_opS_def, CL_Cached_opSIxC_def]
QED

(* Lean: ConLeche.Cached.structProjBodiesGoC_eq  Verify_Cached_WalkersC.lean:34 *)
Theorem CL_Cached_structProjBodiesGoC_eq:
  !(TT:CL_Name) (vs:CL_Expr list) (k:num) (i:num) (r:CL_Expr).
    CL_Cached_structProjBodiesGoC TT vs k i r = CL_structProjBodiesGo TT vs k i r
Proof
  gen_tac >>
  `!k vs i r. CL_Cached_structProjBodiesGoC TT vs k i r = CL_structProjBodiesGo TT vs k i r`
    suffices_by metis_tac [] >>
  Induct >> simp [CL_Cached_structProjBodiesGoC_def, CL_structProjBodiesGo_def] >>
  rpt gen_tac >> Cases_on `r` >>
  simp [CL_Cached_structProjBodiesGoC_def, CL_structProjBodiesGo_def,
        CL_Expr_instantiateLiftC_spec]
QED

(* Lean: ConLeche.Cached.structProjBodiesC_eq  Verify_Cached_WalkersC.lean:50 *)
Theorem CL_Cached_structProjBodiesC_eq:
  !(TT:CL_Name) (nP:num) (nF:num) (cty:CL_Expr).
    CL_Cached_structProjBodiesC TT nP nF cty = CL_structProjBodies TT nP nF cty
Proof
  simp [CL_Cached_structProjBodiesC_def, CL_structProjBodies_def,
        CL_Cached_structProjBodiesGoC_eq] >> rpt gen_tac >>
  Cases_on `CL_Expr_stripPis nP cty` >> simp [] >> PairCases_on `x` >> simp []
QED

(* Lean: ConLeche.Cached.blockTablesC_eq  Verify_Cached_WalkersC.lean:58 *)
Theorem CL_Cached_blockTablesC_eq:
  !(p:CL_BlockShape) (ms:CL_MemberShape list). CL_Cached_blockTablesC p ms = CL_blockTables p ms
Proof
  gen_tac >> Induct >>
  simp [CL_Cached_blockTablesC_def, CL_blockTables_def, CL_Cached_structProjBodiesC_eq]
QED

(* Lean: ConLeche.Cached.whnfTelescopeC_eq  Verify_Cached_WalkersC.lean:75 *)
Theorem CL_Cached_whnfTelescopeC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(i:num) (n:num) (e:CL_Expr).
       CL_Cached_whnfTelescopeC mode fe i n e =
         CL_whnfTelescope_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env i n e)
Proof
  rpt gen_tac >> strip_tac >>
  `!n i e. CL_Cached_whnfTelescopeC mode fe i n e =
    CL_whnfTelescope_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env i n e`
    suffices_by metis_tac [] >>
  Induct >> simp [CL_Cached_whnfTelescopeC_def, CL_whnfTelescope_CheckCM_def,
                  CL_Expr_instantiate1C_spec, CL_Cached_sharedOpsC_def, CL_Cached_opW_def]
QED

(* Lean: ConLeche.Cached.reducedFormerC_eq  Verify_Cached_WalkersC.lean:85 *)
Theorem CL_Cached_reducedFormerC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(cv:CL_ConstantVal) (n:num).
       CL_Cached_reducedFormerC mode fe cv n =
         CL_reducedFormer_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env cv n)
Proof
  simp [CL_Cached_reducedFormerC_def, CL_reducedFormer_CheckCM_def,
        CL_Cached_whnfTelescopeC_eq, CL_Expr_closeTelescopeC_eq]
QED

(* Lean: ConLeche.Cached.familyTelescopeC_eq  Verify_Cached_WalkersC.lean:91 *)
Theorem CL_Cached_familyTelescopeC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
       CL_Cached_familyTelescopeC mode fe cv caps =
         CL_familyTelescope_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env cv caps)
Proof
  simp [CL_Cached_familyTelescopeC_def, CL_familyTelescope_CheckCM_def,
        CL_Cached_reducedFormerC_eq]
QED

(* Lean: ConLeche.Cached.blockIsRecC_eq  Verify_Cached_WalkersC.lean:97 *)
Theorem CL_Cached_blockIsRecC_eq:
  !(p:CL_BlockShape). CL_Cached_blockIsRecC p <=> CL_blockIsRec p
Proof
  simp [CL_Cached_blockIsRecC_def, CL_blockIsRec_def, CL_Expr_piDomsMentionAnyC_spec]
QED

(* Lean: ConLeche.Cached.Expr.dropVarsC_eq  Verify_Cached_WalkersC.lean:101 *)
Theorem CL_Cached_Expr_dropVarsC_eq:
  !(n:num). CL_Cached_Expr_dropVarsC n = CL_Expr_dropVars n
Proof
  Induct >> simp [FUN_EQ_THM, CL_Cached_Expr_dropVarsC_def, CL_Expr_dropVars_def,
                  CL_Expr_instantiate1C_spec]
QED

(* Lean: ConLeche.Cached.recFireC_eq  Verify_Cached_WalkersC.lean:106 *)
Theorem CL_Cached_recFireC_eq:
  !(p:CL_BlockShape) (rc:CL_RecShape). CL_Cached_recFireC p rc = CL_recFire p rc
Proof
  simp [CL_Cached_recFireC_def, CL_recFire_def, CL_Cached_Expr_dropVarsC_eq]
QED

(* Lean: ConLeche.Cached.blockRecsC_eq  Verify_Cached_WalkersC.lean:110 *)
Theorem CL_Cached_blockRecsC_eq:
  !(p:CL_BlockShape) (rcs:CL_RecShape list). CL_Cached_blockRecsC p rcs = CL_blockRecs p rcs
Proof
  gen_tac >> Induct >>
  simp [CL_Cached_blockRecsC_def, CL_blockRecs_def, CL_Cached_recFireC_eq]
QED

(* Lean: ConLeche.Cached.blockConstantsC_eq  Verify_Cached_WalkersC.lean:114 *)
Theorem CL_Cached_blockConstantsC_eq:
  !(p:CL_BlockShape). CL_Cached_blockConstantsC p = CL_blockConstants p
Proof
  simp [CL_Cached_blockConstantsC_def, CL_blockConstants_def,
        CL_Cached_blockIsRecC_eq, CL_Cached_blockRecsC_eq]
QED
