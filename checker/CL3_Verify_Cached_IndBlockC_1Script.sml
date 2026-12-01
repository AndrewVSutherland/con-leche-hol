Theory CL3_Verify_Cached_IndBlockC_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Inductives_BlockShape CLT3_Cached_IndBlock
  CLT_Kernel_Name CLT3_Kernel_Error CLT3_Kernel_Inductives_SumInstall CLT_Kernel_Expr CLT3_Kernel_Env
  CLT3_Cached_IndPass CLT3_Kernel_ExprOps CLT_Kernel_ExprOps CLT3_Cached_CheckerC CLT3_Kernel_CheckerBase CLT3_Cached_StateC
  CLT3_Cached_CoreC CLT3_Kernel_Core CL_Kernel_ExprOps_1 CLT_Kernel_Level CLT_Kernel_CoreDefs
  CLT3_Cached_ExprOpsC CLT3_Kernel_Inductives_StructParts CLT3_Cached_IndPositivity CL3_Verify_CheckerF_1
  CL3_Verify_CheckerF_2 CL3_Verify_CheckerF_3 CL3_Kernel_Inductives_BlockInstall_1
  CL3_Kernel_Inductives_SumInstall_1 CL3_Verify_Cached_WalkersC_1 CL3_Kernel_DeclCheck_1
  CL3_Kernel_CheckerBase_1 CL3_Verify_Cached_IndWalksC_1 CL3_Verify_Cached_IndWalksC_2
  CL3_Kernel_Inductives_StructInstall_1 CL3_Verify_Cached_OpsC_1 CL3_Verify_Cached_OpsC_2
  CL3_Verify_Cached_OpsC_3 CL3_Verify_Cached_OpsC_4 CL3_Verify_Cached_OpsC_5 CL3_Verify_Cached_OpsC_6
  CL3_Verify_Cached_OpsC_7 CL3_Verify_Cached_OpsC_8 CL3_Verify_Cached_OpsC_9 CL3_Verify_Cached_OpsC_10
  CL3_Verify_Cached_OpsC_11 CL3_Verify_Cached_OpsC_12 CL3_Verify_Cached_OpsC_13 CL3_Verify_Cached_OpsC_14
  CL3_Verify_Cached_OpsC_15 CL3_Verify_Cached_OpsC_16 CL3_Verify_Cached_OpsC_17 CL3_Verify_Cached_OpsC_18
  CL3_Verify_Cached_OpsC_19 CL3_Verify_Cached_OpsC_20 CL3_Verify_Cached_GuardsC_1 CL3_Verify_Cached_GuardsC_2
  CL3_Verify_Cached_GuardsC_3 CL3_Verify_Cached_GuardsC_4 CL3_Verify_Cached_GuardsC_5
  CL3_Verify_Cached_IndPositivityC_1 CL3_Verify_Cached_IndPositivityC_2 CL3_Verify_Cached_IndPositivityC_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.consBlockIndsF_mkFEnv  Verify_Cached_IndBlockC.lean:36 *)
Theorem CL_Cached_consBlockIndsF_mkFEnv:
  !(p1:CL_BlockShape) (isRec:bool) (formers:CL_ConstantVal list) (i:num) (env:CL_Env).
    CL_Cached_consBlockIndsF p1 isRec formers i (CL_mkFEnv env) =
      CL_mkFEnv (CL_consBlockInds p1 isRec formers i env)
Proof
  rpt gen_tac >> qid_spec_tac ‘env’ >> qid_spec_tac ‘i’ >>
  Induct_on ‘formers’ >> simp [CL_Cached_consBlockIndsF_def, CL_consBlockInds_def, CL_push_mkFEnv]
QED

(* Lean: ConLeche.Cached.consSumCtorsF_mkFEnv  Verify_Cached_IndBlockC.lean:44 *)
Theorem CL_Cached_consSumCtorsF_mkFEnv:
  !(nP:num) (TT:CL_Name) (cs:(CL_ConstantVal # num) list) (env:CL_Env).
    CL_Cached_consSumCtorsF nP TT cs (CL_mkFEnv env) = CL_mkFEnv (CL_consSumCtors nP TT cs env)
Proof
  rpt gen_tac >> qid_spec_tac ‘env’ >> Induct_on ‘cs’ >>
  simp [CL_Cached_consSumCtorsF_def, CL_consSumCtors_def, CL_push_mkFEnv]
QED

(* Lean: ConLeche.Cached.consBlockCtorsF_mkFEnv  Verify_Cached_IndBlockC.lean:53 *)
Theorem CL_Cached_consBlockCtorsF_mkFEnv:
  !(nP:num) (groups:(CL_Name # (CL_ConstantVal # num) list) list) (env:CL_Env).
    CL_Cached_consBlockCtorsF nP groups (CL_mkFEnv env) = CL_mkFEnv (CL_consBlockCtors nP groups env)
Proof
  rpt gen_tac >> qid_spec_tac ‘env’ >> Induct_on ‘groups’ >>
  rpt gen_tac >> TRY (PairCases_on ‘h’) >>
  simp [CL_Cached_consBlockCtorsF_def, CL_consBlockCtors_def, CL_Cached_consSumCtorsF_mkFEnv]
QED

(* Lean: ConLeche.Cached.checkBlockTeleC_eq  Verify_Cached_IndBlockC.lean:63 *)
Theorem CL_Cached_checkBlockTeleC_eq:
  !(mode:CL_CheckMode) (env:CL_Env) (nP:num) (ms:CL_MemberShape).
    CL_Cached_checkBlockTeleC mode (CL_mkFEnv env) nP ms =
      CL_checkBlockTele_CheckCM (CL_Cached_sharedOpsC mode (CL_mkFEnv env)) env nP ms
Proof
  simp [CL_Cached_checkBlockTeleC_def, CL_checkBlockTele_CheckCM_def,
        CL_Cached_checkConstantValC_eq, CL_checkConstantValF_eq_CheckCM, CL_FEnv_ok_mkFEnv]
QED

(* Lean: ConLeche.Cached.checkBlockTelesC_eq  Verify_Cached_IndBlockC.lean:68 *)
Theorem CL_Cached_checkBlockTelesC_eq:
  !(mode:CL_CheckMode) (env:CL_Env) (nP:num) (ms:CL_MemberShape list).
    CL_Cached_checkBlockTelesC mode (CL_mkFEnv env) nP ms =
      CL_checkBlockTeles_CheckCM (CL_Cached_sharedOpsC mode (CL_mkFEnv env)) env nP ms
Proof
  rpt gen_tac >> Induct_on ‘ms’ >>
  simp [CL_Cached_checkBlockTelesC_def, CL_checkBlockTeles_CheckCM_def, CL_Cached_checkBlockTeleC_eq]
QED

val shared_ops_indblock = prove (
  “(CL_Cached_sharedOpsC mode fe).isDefEq env d a b =
      CL_Cached_defeqI mode fe F CL_checkFuel d a b /\
    (CL_Cached_sharedOpsC mode fe).inferType env d e =
      CL_Cached_inferI mode fe F CL_checkFuel F d e /\
    (CL_Cached_sharedOpsC mode fe).ensureSort env d e =
      CL_Cached_ensureSortI mode fe F CL_checkFuel d e”,
  simp [CL_Cached_sharedOpsC_def, CL_Cached_opB_def, CL_Cached_opI_def, CL_Cached_opS_def]);

(* The cached and generic definitions import identical copies from T3 and T2. *)
val fvar_type_indblock = prove (
  “CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD = CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD”,
  simp [FUN_EQ_THM] >> Cases >>
  simp [CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def,
        CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def]);

(* Lean: ConLeche.Cached.checkBlockDomsAtC_eq  Verify_Cached_IndBlockC.lean:76 *)
Theorem CL_Cached_checkBlockDomsAtC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(off:num) (fvs:CL_Expr list) (doms:CL_Expr list) (j:num).
       CL_Cached_checkBlockDomsAtC mode fe off fvs doms j =
         CL_checkBlockDomsAt_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env off fvs doms j)
Proof
  rpt strip_tac >> Induct_on ‘j’ >>
  simp [CL_Cached_checkBlockDomsAtC_def, CL_checkBlockDomsAt_CheckCM_def, shared_ops_indblock, fvar_type_indblock]
QED

(* Lean: ConLeche.Cached.checkBlockAgreeC_eq  Verify_Cached_IndBlockC.lean:84 *)
Theorem CL_Cached_checkBlockAgreeC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(nP:num) (cvTa0:CL_ConstantVal) (s0:CL_Level) (cvs:(CL_ConstantVal # CL_Level) list).
       CL_Cached_checkBlockAgreeC mode fe nP cvTa0 s0 cvs =
         CL_checkBlockAgree_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env nP cvTa0 s0 cvs)
Proof
  rpt strip_tac >> Induct_on ‘cvs’ >> rpt gen_tac >> TRY (PairCases_on ‘h’) >>
  simp [CL_Cached_checkBlockAgreeC_def, CL_checkBlockAgree_CheckCM_def,
        CL_Cached_openPisAtFvarsC_eq, CL_Cached_checkBlockDomsAtC_eq, fvar_type_indblock]
QED

(* Lean: ConLeche.Cached.checkBlockIndsC_eq  Verify_Cached_IndBlockC.lean:92 *)
Theorem CL_Cached_checkBlockIndsC_eq:
  !(mode:CL_CheckMode) (env:CL_Env) (p:CL_BlockShape) (isRec:bool).
    CL_Cached_checkBlockIndsC mode (CL_mkFEnv env) p isRec =
      CL_StateT_bind (CL_checkBlockInds_CheckCM (CL_Cached_sharedOpsC mode (CL_mkFEnv env)) env p isRec) (\(r:CL_Env # CL_BlockShape).
      CL_StateT_pure (CL_mkFEnv (FST r), SND r))
Proof
  rpt gen_tac >> Cases_on ‘p.members’ >>
  simp [CL_Cached_checkBlockIndsC_def, CL_checkBlockInds_CheckCM_def,
        CL_Cached_checkBlockTeleC_eq, CL_Cached_checkBlockTelesC_eq,
        pairTheory.ELIM_UNCURRY, CL_StateT_bind_assoc, CL_StateT_bind_pure, CL_StateT_bind_throw,
        CL_Cached_checkBlockAgreeC_eq, CL_FEnv_ok_mkFEnv, CL_mkFEnv_env,
        CL_Cached_consBlockIndsF_mkFEnv]
QED

(* Lean: ConLeche.Cached.checkStructDomsAtC_eq  Verify_Cached_IndBlockC.lean:106 *)
Theorem CL_Cached_checkStructDomsAtC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(off:num) (fvs:CL_Expr list) (doms:CL_Expr list) (j:num).
       CL_Cached_checkStructDomsAtC mode fe off fvs doms j =
         CL_checkStructDomsAt_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env off fvs doms j)
Proof
  rpt strip_tac >> Induct_on ‘j’ >>
  simp [CL_Cached_checkStructDomsAtC_def, CL_checkStructDomsAt_CheckCM_def, shared_ops_indblock, fvar_type_indblock]
QED

(* Lean: ConLeche.Cached.checkStructFieldSortsC_eq  Verify_Cached_IndBlockC.lean:115 *)
Theorem CL_Cached_checkStructFieldSortsC_eq:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(isProp:bool) (large:bool) (s:CL_Level) (nP:num) (fvs:CL_Expr list) (idxArgs:CL_Expr list) (j:num).
       CL_Cached_checkStructFieldSortsC mode fe isProp large s nP fvs idxArgs j =
         CL_checkStructFieldSortsI_CheckCM (CL_Cached_sharedOpsC mode fe) fe.env isProp large s nP fvs
           idxArgs
           j)
Proof
  rpt strip_tac >> Induct_on ‘j’ >>
  simp [CL_Cached_checkStructFieldSortsC_def, CL_checkStructFieldSortsI_CheckCM_def, shared_ops_indblock, fvar_type_indblock]
QED

(* Lean: ConLeche.Cached.checkSumCtorC_eq  Verify_Cached_IndBlockC.lean:125 *)
Theorem CL_Cached_checkSumCtorC_eq:
  !(mode:CL_CheckMode) (env0:CL_Env) (env:CL_Env) (TT:CL_Name) (lps:CL_Name list) (nP:num) (nIdx:num) (resSort:CL_Level) (isProp:bool) (large:bool) (cvC:CL_ConstantVal) (nF:num) (cvTa:CL_ConstantVal).
    CL_Cached_checkSumCtorC mode (CL_mkFEnv env0) (CL_mkFEnv env) TT lps nP nIdx resSort isProp large cvC nF
      cvTa =
      CL_checkSumCtor_CheckCM (CL_Cached_sharedOpsC mode (CL_mkFEnv env)) env0 env TT lps nP nIdx resSort
        isProp
        large
        cvC
        nF
        cvTa
Proof
  simp [CL_Cached_checkSumCtorC_def, CL_checkSumCtor_CheckCM_def,
        CL_Cached_checkConstantValC_eq, CL_checkConstantValF_eq_CheckCM,
        CL_Cached_openPisAtFvarsC_eq, CL_Cached_checkStructDomsAtC_eq, CL_Expr_getAppArgsC_spec,
        CL_Cached_constsResolveFC_spec, CL_constsResolveF_eq, CL_Cached_checkStructFieldSortsC_eq,
        CL_FEnv_ok_mkFEnv, CL_mkFEnv_env, fvar_type_indblock]
QED

(* Lean: ConLeche.Cached.checkSumCtorsC_eq  Verify_Cached_IndBlockC.lean:134 *)
Theorem CL_Cached_checkSumCtorsC_eq:
  !(mode:CL_CheckMode) (env0:CL_Env) (env:CL_Env) (TT:CL_Name) (lps:CL_Name list) (nP:num) (nIdx:num) (resSort:CL_Level) (isProp:bool) (large:bool) (cvTa:CL_ConstantVal) (cs:(CL_ConstantVal # num) list).
    CL_Cached_checkSumCtorsC mode (CL_mkFEnv env0) (CL_mkFEnv env) TT lps nP nIdx resSort isProp large cvTa
      cs =
      CL_checkSumCtors_CheckCM (CL_Cached_sharedOpsC mode (CL_mkFEnv env)) env0 env TT lps nP nIdx resSort
        isProp
        large
        cvTa
        cs
Proof
  rpt gen_tac >> Induct_on ‘cs’ >> rpt gen_tac >> TRY (PairCases_on ‘h’) >>
  simp [CL_Cached_checkSumCtorsC_def, CL_checkSumCtors_CheckCM_def, CL_Cached_checkSumCtorC_eq]
QED

(* Lean: ConLeche.Cached.checkBlockCtorsC_eq  Verify_Cached_IndBlockC.lean:145 *)
Theorem CL_Cached_checkBlockCtorsC_eq:
  !(mode:CL_CheckMode) (env0:CL_Env) (env:CL_Env) (p:CL_BlockShape) (ms:CL_MemberShape list).
    CL_Cached_checkBlockCtorsC mode (CL_mkFEnv env0) (CL_mkFEnv env) p ms =
      CL_checkBlockCtors_CheckCM (CL_Cached_sharedOpsC mode (CL_mkFEnv env)) env0 env p ms
Proof
  rpt gen_tac >> Induct_on ‘ms’ >>
  simp [CL_Cached_checkBlockCtorsC_def, CL_checkBlockCtors_CheckCM_def, CL_Cached_checkSumCtorsC_eq]
QED

(* Lean: ConLeche.Cached.checkBlockIdxSortsC_eq  Verify_Cached_IndBlockC.lean:154 *)
Theorem CL_Cached_checkBlockIdxSortsC_eq:
  !(mode:CL_CheckMode) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(p:CL_BlockShape) (ms:CL_MemberShape list).
       CL_Cached_checkBlockIdxSortsC mode fe1 p ms =
         CL_checkBlockIdxSorts_CheckCM (CL_Cached_sharedOpsC mode fe1) fe1.env p ms)
Proof
  rpt strip_tac >> Induct_on ‘ms’ >>
  simp [CL_Cached_checkBlockIdxSortsC_def, CL_checkBlockIdxSorts_CheckCM_def,
        CL_Cached_openPisAtFvarsC_eq, CL_Cached_checkStructFieldSortsIC_eq]
QED
