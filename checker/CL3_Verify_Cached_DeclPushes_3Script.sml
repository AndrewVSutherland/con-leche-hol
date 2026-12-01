Theory CL3_Verify_Cached_DeclPushes_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Cached_CoreC CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT3_Kernel_Name CLT3_Cached_ParsedC
  CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_ExprOps CLT3_Kernel_FEnv CLT3_Cached_IndPass CLT3_Kernel_Core
  CLT3_Cached_ExprOpsC CLT3_Cached_StateC CLT_Kernel_Level CLT3_Kernel_Inductives_SumInstall
  CLT3_Kernel_CoreDefs CLT3_Kernel_Level CLT3_Kernel_TrustAxioms CLT3_Kernel_Basis_Names CLT_Kernel_CoreDefs
  CLT3_Cached_IndBlock CLT3_Kernel_Inductives_StructParts CL_Kernel_ExprOps_1 CLT3_Kernel_CheckerBase
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_Inductives_RecCheck CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_DeclCheck_1 CL3_Verify_Cached_DeclPushes_1 CL3_Verify_Cached_DeclPushes_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.checkDefnValCI_shape  Verify_Cached_DeclPushes.lean:161 *)
Theorem CL_Cached_checkDefnValCI_shape:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(cv:CL_ConstantVal) (value:CL_Expr) (hint:CL_ReducibilityHint).
       CL_Cached_Yields (CL_Cached_checkDefnValCI mode fe cv value hint)
         (\(ci:CL_ConstantInfo). ci = CL_ConstantInfo_defnInfo cv value hint))
Proof
  rw [CL_Cached_checkDefnValCI_def, CL_Cached_Yields_def] >>
  gvs [CL_StateT_bind_throw, CL_StateT_if_apply, CL_StateT_bind_ok,
       CL_StateT_throw_apply, CL_StateT_pure_apply, AllCaseEqs()]
QED

(* Lean: ConLeche.Cached.checkThmValCI_shape  Verify_Cached_DeclPushes.lean:171 *)
Theorem CL_Cached_checkThmValCI_shape:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(cv:CL_ConstantVal) (value:CL_Expr).
       CL_Cached_Yields (CL_Cached_checkThmValCI mode fe cv value)
         (\(ci:CL_ConstantInfo). ci = CL_ConstantInfo_thmInfo cv))
Proof
  rw [CL_Cached_checkThmValCI_def, CL_Cached_Yields_def] >>
  gvs [CL_StateT_bind_throw, CL_StateT_if_apply, CL_StateT_bind_ok,
       CL_StateT_throw_apply, CL_StateT_pure_apply, AllCaseEqs()]
QED

(* Lean: ConLeche.Cached.checkOpaqueValCI_shape  Verify_Cached_DeclPushes.lean:179 *)
Theorem CL_Cached_checkOpaqueValCI_shape:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(cv:CL_ConstantVal) (value:CL_Expr).
       CL_Cached_Yields (CL_Cached_checkOpaqueValCI mode fe cv value)
         (\(ci:CL_ConstantInfo). ci = CL_ConstantInfo_axiomInfo cv))
Proof
  rw [CL_Cached_checkOpaqueValCI_def, CL_Cached_Yields_def] >>
  gvs [CL_StateT_bind_throw, CL_StateT_if_apply, CL_StateT_bind_ok,
       CL_StateT_throw_apply, CL_StateT_pure_apply, AllCaseEqs()]
QED

(* Lean: ConLeche.Cached.checkSumTele_name  Verify_Cached_DeclPushes.lean:199 *)
Theorem CL_Cached_checkSumTele_name:
  !(n:num) (cvTa0:CL_ConstantVal).
    CL_Cached_Yields (CL_checkSumTele n cvTa0) (\(r:CL_ConstantVal # CL_Level). (FST r).name = cvTa0.name)
Proof
  rw [CL_checkSumTele_def, CL_Cached_Yields_def] >>
  Cases_on `CL_Expr_stripPis n cvTa0.type` >>
  gvs [CL_StateT_throw_apply, CL_StateT_pure_apply] >>
  PairCases_on `x` >> Cases_on `x1` >>
  gvs [CL_StateT_throw_apply, CL_StateT_pure_apply]
QED

(* Lean: ConLeche.Cached.checkConstantValC_fresh  Verify_Cached_DeclPushes.lean:213 *)
Theorem CL_Cached_checkConstantValC_fresh:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(cv:CL_ConstantVal) (a:bool) (b:bool) (c:bool).
       CL_Cached_Yields (CL_Cached_checkConstantValC mode fe cv a b c)
         (\(x:unit). CL_FEnv_findQ fe cv.name = NONE))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  Cases_on `CL_FEnv_findQ fe cv.name` >> simp [] >>
  gvs [CL_Cached_Yields_def, CL_Cached_checkConstantValC_def,
    CL_StateT_bind_throw,
    CL_StateT_throw_apply]
QED

(* Lean: ConLeche.Cached.checkSumCtorC_fresh  Verify_Cached_DeclPushes.lean:221 *)
Theorem CL_Cached_checkSumCtorC_fresh:
  !(mode:CL_CheckMode) (fe0:CL_FEnv).
    CL_FEnv_ok fe0 ==>
    (!(fe:CL_FEnv).
       CL_FEnv_ok fe ==>
       (!(TT:CL_Name) (lps:CL_Name list) (nP:num) (nIdx:num) (rs:CL_Level) (isProp:bool) (large:bool) (cvC:CL_ConstantVal) (nF:num) (cvTa:CL_ConstantVal).
          CL_Cached_Yields (CL_Cached_checkSumCtorC mode fe0 fe TT lps nP nIdx rs isProp large cvC nF cvTa)
            (\(x:unit). CL_FEnv_findQ fe cvC.name = NONE)))
Proof
  rw [CL_Cached_checkSumCtorC_def, CL_Cached_Yields_def,
      Once CL_StateT_bind_ok] >>
  drule_all (SIMP_RULE bool_ss [CL_Cached_Yields_def]
    CL_Cached_checkConstantValC_fresh) >> simp []
QED

(* Lean: ConLeche.Cached.checkSumCtorsC_fresh  Verify_Cached_DeclPushes.lean:230 *)
Theorem CL_Cached_checkSumCtorsC_fresh:
  !(mode:CL_CheckMode) (fe0:CL_FEnv).
    CL_FEnv_ok fe0 ==>
    (!(fe:CL_FEnv).
       CL_FEnv_ok fe ==>
       (!(TT:CL_Name) (lps:CL_Name list) (nP:num) (nIdx:num) (rs:CL_Level) (isProp:bool) (large:bool) (cvTa:CL_ConstantVal) (cs:(CL_ConstantVal # num) list).
          CL_Cached_Yields (CL_Cached_checkSumCtorsC mode fe0 fe TT lps nP nIdx rs isProp large cvTa cs)
            (\(x:unit). !(c:CL_ConstantVal # num). MEM c cs ==> CL_FEnv_findQ fe (FST c).name = NONE)))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >> rpt gen_tac >>
  Induct_on `cs` >> gvs [CL_Cached_checkSumCtorsC_def, CL_Cached_Yields_def,
    CL_StateT_bind_ok] >>
  rpt strip_tac >> gvs [] >>
  metis_tac [REWRITE_RULE [CL_Cached_Yields_def] CL_Cached_checkSumCtorC_fresh]
QED

(* Lean: ConLeche.Cached.checkBlockTeleC_fresh  Verify_Cached_DeclPushes.lean:260 *)
Theorem CL_Cached_checkBlockTeleC_fresh:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(nP:num) (ms:CL_MemberShape).
       CL_Cached_Yields (CL_Cached_checkBlockTeleC mode fe nP ms)
         (\(r:CL_ConstantVal # CL_Level). (FST r).name = ms.cvT.name /\ CL_FEnv_findQ fe ms.cvT.name = NONE))
Proof
  rw [CL_Cached_checkBlockTeleC_def, CL_Cached_Yields_def] >>
  gvs [CL_StateT_bind_throw, CL_StateT_if_apply, CL_StateT_throw_apply,
       CL_StateT_pure_apply, CL_StateT_bind_ok, EXISTS_PROD, AllCaseEqs()] >>
  rpt strip_tac >> gvs []
  >- (drule (REWRITE_RULE [CL_Cached_Yields_def] CL_Cached_checkSumTele_name) >>
      simp [])
  >- (drule_all (REWRITE_RULE [CL_Cached_Yields_def] CL_Cached_checkConstantValC_fresh) >>
      simp [])
QED

(* Lean: ConLeche.Cached.checkBlockTelesC_fresh  Verify_Cached_DeclPushes.lean:272 *)
Theorem CL_Cached_checkBlockTelesC_fresh:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(nP:num) (mss:CL_MemberShape list).
       CL_Cached_Yields (CL_Cached_checkBlockTelesC mode fe nP mss)
         (\(rs:(CL_ConstantVal # CL_Level) list).
            MAP (\(x:CL_ConstantVal # CL_Level). (FST x).name) rs =
              MAP (\(x:CL_MemberShape). x.cvT.name) mss /\
            (!(ms:CL_MemberShape). MEM ms mss ==> CL_FEnv_findQ fe ms.cvT.name = NONE)))
Proof
  rpt strip_tac >> qid_spec_tac `mss` >> Induct >>
  gvs [CL_Cached_checkBlockTelesC_def, CL_Cached_Yields_def,
       CL_StateT_bind_ok, CL_StateT_pure_apply] >>
  rpt strip_tac >> gvs [] >>
  metis_tac [REWRITE_RULE [CL_Cached_Yields_def] CL_Cached_checkBlockTeleC_fresh]
QED

(* Lean: ConLeche.Cached.checkBlockIndsC_fresh  Verify_Cached_DeclPushes.lean:288 *)
Theorem CL_Cached_checkBlockIndsC_fresh:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (isRec:bool).
       CL_Cached_Yields (CL_Cached_checkBlockIndsC mode fe p isRec)
         (\(r:CL_FEnv # CL_BlockShape).
            (?(s:CL_Level). SND r = CL_BlockShape_withSort p s) /\
            FST r =
              CL_Cached_consBlockIndsF (SND r) isRec (MAP (\(x:CL_MemberShape). x.declared) p.members) 0 fe /\
            (!(ms:CL_MemberShape). MEM ms p.members ==> CL_FEnv_findQ fe ms.cvT.name = NONE)))
Proof
  rw [CL_Cached_checkBlockIndsC_def, CL_Cached_Yields_def] >>
  Cases_on `p.members` >>
  gvs [CL_StateT_throw_apply, CL_StateT_bind_ok, EXISTS_PROD,
       CL_StateT_pure_apply] >>
  rpt strip_tac >> gvs [] >>
  metis_tac (map (REWRITE_RULE [CL_Cached_Yields_def])
    [CL_Cached_checkBlockTeleC_fresh, CL_Cached_checkBlockTelesC_fresh])
QED

(* Lean: ConLeche.Cached.checkBlockCtorsC_fresh  Verify_Cached_DeclPushes.lean:320 *)
Theorem CL_Cached_checkBlockCtorsC_fresh:
  !(mode:CL_CheckMode) (fe0:CL_FEnv).
    CL_FEnv_ok fe0 ==>
    (!(fe:CL_FEnv).
       CL_FEnv_ok fe ==>
       (!(p:CL_BlockShape) (l:CL_MemberShape list).
          CL_Cached_Yields (CL_Cached_checkBlockCtorsC mode fe0 fe p l)
            (\(x:unit).
               !(ms:CL_MemberShape).
                 MEM ms l ==>
                 (!(c:CL_ConstantVal # num). MEM c ms.ctors ==> CL_FEnv_findQ fe (FST c).name = NONE))))
Proof
  rpt strip_tac >> qid_spec_tac `l` >> Induct >>
  gvs [CL_Cached_checkBlockCtorsC_def, CL_Cached_Yields_def,
       CL_StateT_bind_ok] >> rpt strip_tac >> gvs [] >>
  metis_tac [REWRITE_RULE [CL_Cached_Yields_def] CL_Cached_checkSumCtorsC_fresh]
QED

(* Lean: ConLeche.Cached.Yields.unwrapOr  Verify_Cached_DeclPushes.lean:336 *)
Theorem CL_Cached_Yields_unwrapOr:
  !(oo:'alpha option) (e:CL_CheckError). CL_Cached_Yields (CL_unwrapOr oo e) (\(a:'alpha). oo = SOME a)
Proof
  Cases_on `oo` >>
  simp [CL_unwrapOr_def, CL_Cached_Yields_def,
        CL_StateT_pure_apply, CL_StateT_throw_apply]
QED

(* Lean: ConLeche.Cached.classConstOk_fresh  Verify_Cached_DeclPushes.lean:346 *)
Theorem CL_Cached_classConstOk_fresh:
  !(ops:CL_CheckerOps) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(cv:CL_ConstantVal).
       CL_Cached_Yields (CL_classConstOk_CheckCM ops fe cv) (\(x:unit). CL_FEnv_findQ fe cv.name = NONE))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  Cases_on `CL_FEnv_findQ fe cv.name` >> simp [] >>
  gvs [CL_Cached_Yields_def, CL_classConstOk_CheckCM_def,
       CL_StateT_bind_throw, CL_StateT_throw_apply]
QED

(* Lean: ConLeche.Cached.classRecTyOk_name  Verify_Cached_DeclPushes.lean:354 *)
Theorem CL_Cached_classRecTyOk_name:
  !(ops:CL_CheckerOps) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(g:CL_ClassGen) (k:num) (rc:CL_RecShape) (cvRi:CL_ConstantVal) (c:num).
       CL_Cached_Yields (CL_classRecTyOk_CheckCM ops fe g k rc cvRi c)
         (\(cvG:CL_ConstantVal). cvG.name = rc.cvR.name /\ CL_FEnv_findQ fe rc.cvR.name = NONE))
Proof
  rw [CL_classRecTyOk_CheckCM_def, CL_Cached_Yields_def] >>
  gvs [CL_StateT_bind_throw, CL_StateT_if_apply, CL_StateT_throw_apply,
       CL_StateT_pure_apply, CL_StateT_bind_ok, AllCaseEqs(),
       CL_classRecTyCheck_CheckCM_def] >>
  rpt strip_tac >> gvs [] >>
  drule_all (REWRITE_RULE [CL_Cached_Yields_def] CL_Cached_classConstOk_fresh) >> simp []
QED
