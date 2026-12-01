Theory CL3_Verify_Cached_PinsC_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Cached_ExprOpsC CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_CoreDefs CLT_Kernel_ExprOps CLT3_Kernel_FEnv
  CLT3_Cached_StateC CLT3_Cached_ParsedC CLT_Kernel_Level CLT_Kernel_Env CLT3_Kernel_NatOpPinSet
  CLT3_Kernel_Checker CLT3_Kernel_DeclCheck CLT3_Cached_CoreC CLT3_Kernel_Error CLT3_Kernel_Env
  CLT3_Cached_CheckerC CLT3_Kernel_Core CLT3_Kernel_CheckerBase CLT3_Kernel_Name CLT3_Kernel_TrustAxioms
  CL3_Kernel_DeclCheck_1 CL3_Verify_Cached_GuardsC_1 CL3_Verify_Cached_GuardsC_2 CL3_Verify_Cached_GuardsC_3
  CL3_Verify_Cached_GuardsC_4 CL3_Verify_Cached_GuardsC_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.substConstAllC_spec  Verify_Cached_PinsC.lean:23 *)
Theorem CL_Cached_substConstAllC_spec:
  !(n:CL_Name) (r:CL_Expr) (e:CL_Expr). CL_Expr_substConstAllC n r e = CL_Expr_substConstAll n r e
Proof
  simp [CL_Expr_substConstAllC_def]
QED

(* Lean: ConLeche.Cached.divModCertGuardC_eq  Verify_Cached_PinsC.lean:29 *)
Theorem CL_Cached_divModCertGuardC_eq:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(c:CL_Name) (annVal:CL_Expr) (hyps:CL_Expr list) (eqE:CL_Expr) (proof:CL_Expr).
       CL_Cached_divModCertGuardC fe c annVal hyps eqE (CL_Expr_substConstAllC c annVal proof) <=>
         CL_divModCertGuardF fe c annVal hyps eqE proof)
Proof
  simp [CL_Cached_divModCertGuardC_def, CL_divModCertGuardF_def,
        CL_Cached_substConstAllC_spec, CL_Expr_allLevelParamsDefinedC_spec,
        CL_Cached_constsResolveFC_spec]
QED

(* Lean: ConLeche.Cached.divModPinGuardC_eq  Verify_Cached_PinsC.lean:36 *)
Theorem CL_Cached_divModPinGuardC_eq:
  !(ps:CL_NatOpPinSet) (fe:CL_FEnv).
    CL_FEnv_ok fe ==> (!(c:CL_Name). CL_Cached_divModPinGuardC ps fe c <=> CL_divModPinGuardF ps fe c)
Proof
  simp [CL_Cached_divModPinGuardC_def, CL_divModPinGuardF_def,
        CL_Expr_allLevelParamsDefinedC_spec, CL_Cached_constsResolveFC_spec]
QED

(* Lean: ConLeche.Cached.divModCertsGuardC_eq  Verify_Cached_PinsC.lean:41 *)
Theorem CL_Cached_divModCertsGuardC_eq:
  !(ps:CL_NatOpPinSet) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(c:CL_Name) (annVal:CL_Expr).
       EVERY
         (\(p:(CL_Expr list # CL_Expr) # CL_Expr).
            CL_Cached_divModCertGuardC fe c annVal (FST (FST p)) (SND (FST p)) (SND p))
         (ZIP (CL_divModCertStmts c, MAP (CL_Expr_substConstAllC c annVal) (CL_divModCertProofs ps c))) <=>
         CL_divModCertsGuardF ps fe c annVal)
Proof
  rpt strip_tac >> simp [CL_divModCertsGuardF_def] >>
  qspec_tac (`CL_divModCertProofs ps c`,`proofs`) >>
  qspec_tac (`CL_divModCertStmts c`,`stmts`) >>
  Induct_on `stmts` >> simp [ZIP_def] >> Cases_on `proofs` >>
  simp [ZIP_def, CL_Cached_divModCertGuardC_eq]
QED

(* Lean: ConLeche.Cached.checkTypePinsC_eq  Verify_Cached_PinsC.lean:50 *)
Theorem CL_Cached_checkTypePinsC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(ps:(CL_Name # CL_Expr) list).
       CL_Cached_checkTypePinsC mode fe ps = CL_checkTypePinsF_CheckCM (CL_Cached_sharedOpsC mode fe) fe ps)
Proof
  rpt gen_tac >> disch_tac >> Induct >>
  simp [CL_Cached_checkTypePinsC_def, CL_checkTypePinsF_CheckCM_def,
        CL_Cached_sharedOpsC_def, CL_Cached_opB_def]
QED

(* Lean: ConLeche.Cached.checkDivModCertsC_eq  Verify_Cached_PinsC.lean:58 *)
Theorem CL_Cached_checkDivModCertsC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(c:CL_Name) (annVal:CL_Expr) (stmts:(CL_Expr list # CL_Expr) list) (proofs:CL_Expr list).
       CL_Cached_checkDivModCertsC mode fe c annVal stmts (MAP (CL_Expr_substConstAllC c annVal) proofs) =
         CL_checkDivModCertsF_CheckCM (CL_Cached_sharedOpsC mode fe) fe c annVal stmts proofs)
Proof
  rpt gen_tac >> disch_tac >> ntac 2 gen_tac >>
  Induct >-
    (Cases_on `proofs` >> simp [CL_Cached_checkDivModCertsC_def,
                               CL_checkDivModCertsF_CheckCM_def]) >>
  simp [FORALL_PROD] >> Cases_on `proofs` >>
  simp [CL_Cached_checkDivModCertsC_def, CL_checkDivModCertsF_CheckCM_def,
        CL_Cached_divModCertGuardC_eq] >>
  simp [CL_Cached_substConstAllC_spec, CL_Cached_sharedOpsC_def, CL_Cached_opI_def, CL_Cached_opB_def]
QED

(* Lean: ConLeche.Cached.checkDivModPinAtC_eq  Verify_Cached_PinsC.lean:70 *)
Theorem CL_Cached_checkDivModPinAtC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(c:CL_Name) (value':CL_Expr) (ps:CL_NatOpPinSet).
       CL_Cached_checkDivModPinAtC mode fe c value' ps
         (MAP (CL_Expr_substConstAllC c value') (CL_divModCertProofs ps c)) =
         CL_checkDivModPinAtF_CheckCM (CL_Cached_sharedOpsC mode fe) fe c value' ps)
Proof
  simp [CL_Cached_checkDivModPinAtC_def, CL_checkDivModPinAtF_CheckCM_def,
        CL_Cached_checkDivModCertsC_eq, CL_Cached_checkTypePinsC_eq] >>
  simp [CL_Cached_sharedOpsC_def, CL_Cached_opB_def]
QED

(* Lean: ConLeche.Cached.checkDivModPinLoopC_eq  Verify_Cached_PinsC.lean:77 *)
Theorem CL_Cached_checkDivModPinLoopC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(c:CL_Name) (value':CL_Expr) (pins:CL_NatOpPinSet list) (tried:CL_String list).
       CL_Cached_checkDivModPinLoopC mode fe c value' pins tried =
         CL_checkDivModPinLoopF_CheckCM (CL_Cached_sharedOpsC mode fe) fe c value' pins tried)
Proof
  rpt gen_tac >> disch_tac >> ntac 2 gen_tac >> Induct >>
  simp [CL_Cached_checkDivModPinLoopC_def, CL_checkDivModPinLoopF_CheckCM_def,
        CL_Cached_divModPinGuardC_eq, CL_Cached_divModCertsGuardC_eq,
        GSYM CL_Cached_substConstAllC_spec, CL_Cached_checkDivModPinAtC_eq]
QED

(* Lean: ConLeche.Cached.checkDivModPinC_eq  Verify_Cached_PinsC.lean:86 *)
Theorem CL_Cached_checkDivModPinC_eq:
  !(mode:CL_CheckMode) (pins:CL_NatOpPinSet list) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(c:CL_Name).
          CL_Cached_checkDivModPinC mode pins fe fe2 c =
            CL_checkDivModPinF_CheckCM (CL_Cached_sharedOpsC mode fe) pins fe fe2 c))
Proof
  rpt strip_tac >>
  simp [CL_Cached_checkDivModPinC_def, CL_checkDivModPinF_CheckCM_def] >>
  Cases_on `CL_FEnv_findQ fe2 c` >> simp [] >> Cases_on `x` >>
  simp [CL_Cached_checkDivModPinLoopC_eq]
QED

(* Lean: ConLeche.Cached.reducePinGuardC_eq  Verify_Cached_PinsC.lean:96 *)
Theorem CL_Cached_reducePinGuardC_eq:
  !(fe:CL_FEnv).
    CL_FEnv_ok fe ==> (!(c:CL_Name). CL_Cached_reducePinGuardC fe c <=> CL_reducePinGuardF fe c)
Proof
  simp [CL_Cached_reducePinGuardC_def, CL_reducePinGuardF_def,
        CL_Expr_allLevelParamsDefinedC_spec, CL_Cached_constsResolveFC_spec]
QED

(* Lean: ConLeche.Cached.checkReducePinC_eq  Verify_Cached_PinsC.lean:101 *)
Theorem CL_Cached_checkReducePinC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(c:CL_Name) (value:CL_Expr).
          CL_Cached_checkReducePinC mode fe fe2 c value =
            CL_checkReducePinF_CheckCM (CL_Cached_sharedOpsC mode fe) fe fe2 c value))
Proof
  simp [CL_Cached_checkReducePinC_def, CL_checkReducePinF_CheckCM_def,
        CL_Cached_reducePinGuardC_eq, CL_Cached_sharedOpsC_def, CL_Cached_opB_def]
QED
