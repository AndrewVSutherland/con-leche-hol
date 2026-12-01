Theory CL3_Verify_Inductives_StreamRecsInv_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT3_Kernel_Name CLT_Kernel_Name CLT_Kernel_Env CL_Kernel_ExprOps_1
  CLT3_Kernel_CheckerBase CLT_Kernel_CoreDefs CLT_Kernel_ExprOps CLT3_Kernel_FEnv CLT_Kernel_Level
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_SumInstall CLT3_Kernel_Inductives_BlockShape
  CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
  CL3_Verify_ExceptBind_1 CL3_Kernel_Inductives_StreamRecs_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_DeclCheck_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Kernel_Inductives_BlockTail_1 CL3_Verify_Inductives_StreamRecsInv_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.recDomsAt_inv  Verify_Inductives_StreamRecsInv.lean:265 *)
Theorem CL_recDomsAt_inv:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (rec:CL_Name) (sfvs:CL_Expr list) (gfvs:CL_Expr list) (k:num) (j:num).
    CL_recDomsAt_CheckM ops env rec sfvs gfvs j k = CL_Except_ok () ==>
    (!(i:num).
       j <= i ==>
       i < j + k ==>
       (?(a:CL_Expr) (b:CL_Expr).
          oEL i sfvs = SOME a /\
          oEL i gfvs = SOME b /\
          ops.isDefEq env i (CL_Expr_fvarTypeD a) (CL_Expr_fvarTypeD b) = CL_Except_ok T))
Proof
ntac 5 gen_tac >> Induct_on ‘k’ >- simp [] >>
  rpt gen_tac >>
  Cases_on ‘oEL j sfvs’ >> Cases_on ‘oEL j gfvs’ >>
  fs [CL_recDomsAt_CheckM_def, CL_unwrapOr_CheckM_def,
      CL_Except_bind_simps, CL_Except_bind_ok, AllCaseEqs()] >>
  rpt strip_tac >> Cases_on ‘i = j’ >- (gvs [] >> metis_tac []) >>
  ‘j + 1 <= i /\ i < j + 1 + k’ by intLib.ARITH_TAC >> metis_tac []
QED

(* Lean: ConLeche.recTyCheck_inv  Verify_Inductives_StreamRecsInv.lean:285 *)
Theorem CL_recTyCheck_inv:
  !(ops:CL_CheckerOps_CheckM) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(rec:CL_Name) (lps:CL_Name list) (n:num) (s:CL_Expr) (g:CL_Expr).
       CL_recTyCheck_CheckM ops fe rec lps n s g = CL_Except_ok () ==>
       CL_Expr_looseBVarsBounded 0 s /\
       ~CL_Expr_hasFvar s /\
       ~CL_Expr_hasFvar g /\
       CL_Expr_allLevelParamsDefined lps s /\
       CL_Expr_constsResolveF fe s /\
       (?(st:CL_Expr) (u:CL_Level).
          ops.inferType fe.env 0 s = CL_Except_ok st /\ ops.ensureSort fe.env 0 st = CL_Except_ok u) /\
       (?(sfvs:CL_Expr list) (srest:CL_Expr) (gfvs:CL_Expr list) (grest:CL_Expr).
          CL_openPisAtFvars n s 0 = SOME (sfvs, srest) /\
          CL_openPisAtFvars n g 0 = SOME (gfvs, grest) /\
          CL_recDomsAt_CheckM ops fe.env rec sfvs gfvs 0 n = CL_Except_ok () /\
          ops.isDefEq fe.env n srest grest = CL_Except_ok T))
Proof
rpt gen_tac >> strip_tac >> rpt gen_tac >>
  Cases_on ‘CL_openPisAtFvars n s 0’ >-
    simp [CL_recTyCheck_CheckM_def, CL_recTyOpened_CheckM_def,
          CL_Except_bind_simps, CL_Except_bind_ok, AllCaseEqs()] >>
  rename1 ‘CL_openPisAtFvars n s 0 = SOME p’ >> PairCases_on ‘p’ >>
  Cases_on ‘CL_openPisAtFvars n g 0’ >-
    simp [CL_recTyCheck_CheckM_def, CL_recTyOpened_CheckM_def,
          CL_Except_bind_simps, CL_Except_bind_ok, AllCaseEqs()] >>
  rename1 ‘CL_openPisAtFvars n g 0 = SOME z’ >> PairCases_on ‘z’ >>
  simp [CL_recTyCheck_CheckM_def, CL_recTyOpened_CheckM_def,
        CL_Except_bind_simps, CL_Except_bind_ok, AllCaseEqs()] >>
  metis_tac []
QED

(* Lean: ConLeche.ruleAgree_inv  Verify_Inductives_StreamRecsInv.lean:325 *)
Theorem CL_ruleAgree_inv:
  !(ops:CL_CheckerOps_CheckM) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(rec:CL_Name) (ctor:CL_Name) (lps:CL_Name list) (s:CL_Expr) (g:CL_Expr).
       CL_ruleAgree_CheckM ops fe rec ctor lps s g = CL_Except_ok () ==>
       CL_Expr_looseBVarsBounded 0 s /\
       ~CL_Expr_hasFvar s /\
       ~CL_Expr_hasFvar g /\
       CL_Expr_allLevelParamsDefined lps s /\
       CL_Expr_constsResolveF fe s /\
       (?(ts:CL_Expr) (tg:CL_Expr).
          ops.inferType fe.env 0 s = CL_Except_ok ts /\
          ops.inferType fe.env 0 g = CL_Except_ok tg /\
          ops.isDefEq fe.env 0 ts tg = CL_Except_ok T /\
          ops.isDefEq fe.env 0 s g = CL_Except_ok T))
Proof
simp [CL_ruleAgree_CheckM_def, CL_Except_bind_simps, CL_Except_bind_ok,
        AllCaseEqs()] >> metis_tac []
QED

(* Lean: ConLeche.tgtRuleAt  Verify_Inductives_StreamRecsInv.lean:356 *)
Definition CL_tgtRuleAt_def:
  (CL_tgtRuleAt : CL_TargetMajor -> num -> CL_ConstantVal # num -> CL_Expr -> CL_RecRule) (M:CL_TargetMajor)
    (rP:num)
    (c:CL_ConstantVal # num)
    (rhs:CL_Expr) =
    case M.member of
      NONE =>
          (<| ctor := (FST c).name ; nfields := SND c ; fire := CL_auxRuleFire M rP ; rhs := rhs |> : CL_RecRule)
    | SOME _ =>
          (<| ctor := (FST c).name ; nfields := SND c ; fire := CL_RecRuleFire_plain ; rhs := rhs |> : CL_RecRule)
End

Theorem stream_ZIP_nil:
  (!ys:'b list. ZIP ([]:'a list,ys) = []) /\
  (!xs:'a list. ZIP (xs,[]:'b list) = [])
Proof
  rpt strip_tac >> irule (iffLR LENGTH_NIL) >>
  PURE_REWRITE_TAC [LENGTH_ZIP_MIN, LENGTH, MIN_0] >> REFL_TAC
QED

(* Lean: ConLeche.sumRules_eq_map  Verify_Inductives_StreamRecsInv.lean:366 *)
Theorem CL_sumRules_eq_map:
  !(cs:(CL_ConstantVal # num) list) (rhss:CL_Expr list).
    CL_sumRules cs rhss =
      MAP
        (\(p:(CL_ConstantVal # num) # CL_Expr).
           (<| ctor := (FST (FST p)).name ; nfields := SND (FST p) ; fire := CL_RecRuleFire_plain ; rhs := SND p |> : CL_RecRule))
        (ZIP (cs, rhss))
Proof
Induct_on ‘cs’ >> Cases_on ‘rhss’ >> simp [CL_sumRules_def, ZIP, stream_ZIP_nil]
QED

(* Lean: ConLeche.generatedRules_eq_map  Verify_Inductives_StreamRecsInv.lean:375 *)
Theorem CL_generatedRules_eq_map:
  !(rP:num) (M:CL_TargetMajor) (rhss:CL_Expr list).
    CL_generatedRules rP M rhss =
      MAP (\(p:(CL_ConstantVal # num) # CL_Expr). CL_tgtRuleAt M rP (FST p) (SND p)) (ZIP (M.ctors, rhss))
Proof
rpt gen_tac >> Cases_on ‘M.member’ >>
  simp [CL_generatedRules_def, CL_sumRules_eq_map, CL_tgtRuleAt_def,
        MAP_MAP_o, combinTheory.o_DEF, UNCURRY]
QED

Theorem stream_oEL_ZIP:
  !i (xs:'a list) (ys:'b list) x y.
    oEL i (ZIP (xs,ys)) = SOME (x,y) <=>
    oEL i xs = SOME x /\ oEL i ys = SOME y
Proof
  Induct_on ‘i’ >> Cases_on ‘xs’ >> Cases_on ‘ys’ >>
  simp [ZIP, oEL_def, stream_ZIP_nil]
QED

Theorem stream_MEM_oEL:
  MEM (x:'a) xs <=> ?i. oEL i xs = SOME x
Proof
  simp [oEL_EQ_EL, MEM_EL]
QED

(* Lean: ConLeche.streamRule_corr  Verify_Inductives_StreamRecsInv.lean:382 *)
Theorem CL_streamRule_corr:
  !(rP:num) (M:CL_TargetMajor) (rhssS:CL_Expr list) (rhssG:CL_Expr list).
    LENGTH rhssS = LENGTH rhssG ==>
    (!(r:CL_RecRule).
       MEM r (CL_generatedRules rP M rhssS) ==>
       (?(i:num) (rG:CL_RecRule).
          MEM rG (CL_generatedRules rP M rhssG) /\
          oEL i rhssS = SOME r.rhs /\
          oEL i rhssG = SOME rG.rhs /\
          r = (<| ctor := rG.ctor ; nfields := rG.nfields ; fire := rG.fire ; rhs := r.rhs |> : CL_RecRule)))
Proof
rw [CL_generatedRules_eq_map] >>
  qpat_x_assum ‘MEM _ _’ mp_tac >> simp [MEM_MAP] >>
  disch_then (qx_choose_then ‘p’ strip_assume_tac) >> PairCases_on ‘p’ >> gvs [] >>
  qpat_x_assum ‘MEM _ _’ mp_tac >> simp [stream_MEM_oEL] >>
  disch_then (qx_choose_then ‘i’ mp_tac) >> simp [stream_oEL_ZIP] >> strip_tac >>
  ‘oEL i rhssG = SOME (EL i rhssG)’ by fs [oEL_EQ_EL] >>
  qexistsl_tac [‘i’, ‘CL_tgtRuleAt M rP (p0,p1) (EL i rhssG)’] >>
  conj_tac
  >- (simp [MEM_MAP] >> qexists_tac ‘((p0,p1), EL i rhssG)’ >>
      simp [stream_MEM_oEL, stream_oEL_ZIP] >> qexists_tac ‘i’ >> simp []) >>
  Cases_on ‘M.member’ >> gs [CL_tgtRuleAt_def]
QED

(* Lean: ConLeche.recEntryG  Verify_Inductives_StreamRecsInv.lean:399 *)
Definition CL_recEntryG_def:
  (CL_recEntryG : CL_BlockShape -> num -> CL_ConstantVal # (CL_TargetMajor # CL_Expr list) -> CL_ConstantInfo)
    (q:CL_BlockShape)
    (j:num)
    (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) =
    CL_ConstantInfo_recInfo (FST g) (CL_BlockShape_majorIdxAt q j) (CL_BlockShape_rulePrefixAt q j)
      (CL_recKExpected q (FST (SND g)))
      (CL_generatedRules (CL_BlockShape_rulePrefixAt q j) (FST (SND g)) (SND (SND g)))
End

(* Lean: ConLeche.recEntryS  Verify_Inductives_StreamRecsInv.lean:405 *)
Definition CL_recEntryS_def:
  (CL_recEntryS : CL_BlockShape -> num -> CL_RecShape -> CL_ConstantVal # (CL_TargetMajor # CL_Expr list) -> CL_ConstantInfo)
    (q:CL_BlockShape)
    (j:num)
    (rc:CL_RecShape)
    (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) =
    CL_ConstantInfo_recInfo
      (let xsrc = FST g in
       (<| name := xsrc.name ; levelParams := xsrc.levelParams ; type := rc.cvR.type |> : CL_ConstantVal))
      (CL_BlockShape_majorIdxAt q j)
      (CL_BlockShape_rulePrefixAt q j)
      (CL_recKExpected q (FST (SND g)))
      (CL_generatedRules (CL_BlockShape_rulePrefixAt q j) (FST (SND g))
         (MAP (\(x:CL_RecRule). x.rhs) rc.rules))
End

(* Lean: ConLeche.StreamCorr  Verify_Inductives_StreamRecsInv.lean:412 *)
Definition CL_StreamCorr_def:
  (CL_StreamCorr : CL_BlockShape -> (num -> CL_RecShape -> CL_ConstantVal # (CL_TargetMajor # CL_Expr list) -> bool) -> CL_Env -> CL_Env -> bool)
    (q:CL_BlockShape)
    (Q:num -> CL_RecShape -> CL_ConstantVal # (CL_TargetMajor # CL_Expr list) -> bool)
    (envS:CL_Env)
    (envG:CL_Env) <=>
    (!(n:CL_Name) (ci:CL_ConstantInfo).
       CL_Env_findQ envS n = SOME ci ==>
       CL_Env_findQ envG n = SOME ci \/
       (?(j:num) (rc:CL_RecShape) (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
          Q j rc g /\
          (FST g).name = n /\
          CL_Env_findQ envG n = SOME (CL_recEntryG q j g) /\
          ci = CL_recEntryS q j rc g)) /\
    (!(c:CL_ConstantInfo).
       MEM c envS.consts ==>
       MEM c envG.consts \/
       (?(j:num) (rc:CL_RecShape) (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
          Q j rc g /\ c = CL_recEntryS q j rc g /\ MEM (CL_recEntryG q j g) envG.consts))
End

(* Lean: ConLeche.StreamCorr.refl  Verify_Inductives_StreamRecsInv.lean:424 *)
Theorem CL_StreamCorr_refl:
  !(q:CL_BlockShape) (Q:num -> CL_RecShape -> CL_ConstantVal # (CL_TargetMajor # CL_Expr list) -> bool) (env:CL_Env).
    CL_StreamCorr q Q env env
Proof
simp [CL_StreamCorr_def]
QED

(* Lean: ConLeche.StreamCorr.cons  Verify_Inductives_StreamRecsInv.lean:429 *)
Theorem CL_StreamCorr_cons:
  !(q:CL_BlockShape) (Q:num -> CL_RecShape -> CL_ConstantVal # (CL_TargetMajor # CL_Expr list) -> bool) (envS:CL_Env) (envG:CL_Env).
    CL_StreamCorr q Q envS envG ==>
    (!(j:num) (rc:CL_RecShape) (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       Q j rc g ==>
       CL_StreamCorr q Q <| consts := (CL_recEntryS q j rc g :: envS.consts) ; tables := envS.tables |>
         <| consts := (CL_recEntryG q j g :: envG.consts) ; tables := envG.tables |>)
Proof
rpt gen_tac >> simp [CL_StreamCorr_def, CL_Env_findQ_def, FIND_thm] >>
  strip_tac >> rpt gen_tac >> strip_tac >> conj_tac
  >- (‘CL_ConstantInfo_name (CL_recEntryS q j rc g) = (FST g).name /\
       CL_ConstantInfo_name (CL_recEntryG q j g) = (FST g).name’ by
        simp [CL_recEntryG_def, CL_recEntryS_def, CL_ConstantInfo_name_def,
              CL_ConstantInfo_toConstantVal_def] >>
      rpt gen_tac >> Cases_on ‘(FST g).name = n’ >> gvs [] >> metis_tac []) >>
  metis_tac []
QED

Theorem stream_consBlockRecsT_step:
  CL_consBlockRecsT q m (g::out) env =
    CL_consBlockRecsT q (m+1) out
      <| consts := CL_recEntryG q m g :: env.consts; tables := env.tables |> /\
  CL_consBlockRecsT q m (CL_streamRecs (rc::recs) (g::out)) env =
    CL_consBlockRecsT q (m+1) (CL_streamRecs recs out)
      <| consts := CL_recEntryS q m rc g :: env.consts; tables := env.tables |>
Proof
  PairCases_on ‘g’ >>
  simp [CL_consBlockRecsT_def, CL_streamRecs_def, CL_recEntryG_def, CL_recEntryS_def]
QED

(* Lean: ConLeche.StreamCorr.consBlockRecsT  Verify_Inductives_StreamRecsInv.lean:453 *)
Theorem CL_StreamCorr_consBlockRecsT:
  !(q:CL_BlockShape) (Q:num -> CL_RecShape -> CL_ConstantVal # (CL_TargetMajor # CL_Expr list) -> bool) (m:num) (recs:CL_RecShape list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (envS:CL_Env) (envG:CL_Env).
    LENGTH out = LENGTH recs ==>
    (!(i:num) (rc:CL_RecShape) (g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       oEL i recs = SOME rc ==> oEL i out = SOME g ==> Q (m + i) rc g) ==>
    CL_StreamCorr q Q envS envG ==>
    CL_StreamCorr q Q (CL_consBlockRecsT q m (CL_streamRecs recs out) envS) (CL_consBlockRecsT q m out envG)
Proof
ntac 4 gen_tac >> qid_spec_tac ‘m’ >> Induct_on ‘recs’ >-
    (gen_tac >> Cases_on ‘out’ >> simp [CL_streamRecs_def, CL_consBlockRecsT_def]) >>
  rpt gen_tac >> Cases_on ‘out’ >> simp [stream_consBlockRecsT_step] >>
  rpt strip_tac >>
  qpat_x_assum ‘!m out envS envG. _’ irule >> simp [] >> conj_tac
  >- (rpt strip_tac >> ‘i + (m + 1) = m + SUC i’ by intLib.ARITH_TAC >>
      qpat_x_assum ‘!i rc g. _’ (qspec_then ‘SUC i’ mp_tac) >>
      simp [oEL_def] >> metis_tac []) >>
  irule CL_StreamCorr_cons >> simp [] >>
  qpat_x_assum ‘!i rc g. _’ (qspec_then ‘0’ mp_tac) >> simp [oEL_def]
QED
