Theory CL3_Verify_Cached_GenRecC_31
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr
  CLT_Verify_Inductives_NestedRead CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck CLT_Kernel_ExprOps CLT_Kernel_CoreDefs
  CLT_Verify_EnvWF CLT_Kernel_Level CLT3_Kernel_Inductives_GenRec CLT_Kernel_Name CLT3_Kernel_CoreDefs
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Kernel_Inductives_RecCheck_1
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Inductives_GenRec_1 CL3_Verify_Inductives_TargetAuxFire_1
  CL3_Verify_Inductives_TargetAuxFire_2 CL3_Verify_Inductives_TargetAuxFire_3
  CL3_Verify_Inductives_TargetAuxFire_4 CL3_Verify_Inductives_TargetAuxFire_5
  CL3_Verify_Inductives_TargetAuxFire_6 CL3_Kernel_Inductives_BlockTail_1 CL3_Verify_Cached_TargetRecC_1
  CL3_Verify_Cached_TargetRecC_2 CL3_Verify_Cached_TargetRecC_3 CL3_Verify_Cached_TargetRecC_4
  CL3_Verify_Cached_TargetRecC_5 CL3_Verify_Cached_TargetRecC_6 CL3_Verify_Cached_TargetRecC_7
  CL3_Verify_Cached_TargetRecC_8 CL3_Kernel_CheckerBase_1 CL3_Verify_ExceptBind_1 CL3_Verify_CheckerF_1
  CL3_Verify_CheckerF_2 CL3_Verify_CheckerF_3 CL3_Kernel_DeclCheck_1 CL3_Verify_BridgeWfImp_1
  CL3_Verify_Cached_GenRecC_1 CL3_Verify_Cached_GenRecC_2 CL3_Verify_Cached_GenRecC_3
  CL3_Verify_Cached_GenRecC_4 CL3_Verify_Cached_GenRecC_5 CL3_Verify_Cached_GenRecC_6
  CL3_Verify_Cached_GenRecC_7 CL3_Verify_Cached_GenRecC_8 CL3_Verify_Cached_GenRecC_9
  CL3_Verify_Cached_GenRecC_10 CL3_Verify_Cached_GenRecC_11 CL3_Verify_Cached_GenRecC_12
  CL3_Verify_Cached_GenRecC_13 CL3_Verify_Cached_GenRecC_14 CL3_Verify_Cached_GenRecC_15
  CL3_Verify_Cached_GenRecC_16 CL3_Verify_Cached_GenRecC_17 CL3_Verify_Cached_GenRecC_18
  CL3_Verify_Cached_GenRecC_19 CL3_Verify_Cached_GenRecC_20 CL3_Verify_Cached_GenRecC_21
  CL3_Verify_Cached_GenRecC_22 CL3_Verify_Cached_GenRecC_23 CL3_Verify_Cached_GenRecC_24
  CL3_Verify_Cached_GenRecC_25 CL3_Verify_Cached_GenRecC_26 CL3_Verify_Cached_GenRecC_27
  CL3_Verify_Cached_GenRecC_28 CL3_Verify_Cached_GenRecC_29 CL3_Verify_Cached_GenRecC_30
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.genRecCheck_recsWF  Verify_Cached_GenRecC.lean:1171 *)
Theorem CL_Cached_genRecCheck_recsWF:
  !(mode:CL_CheckMode) (env2:CL_Env).
    CL_EnvWF env2 ==>
    (!(p:CL_BlockShape) (nestedBit:bool) (params:CL_Expr list) (tbl:CL_NestCtorNf list) (rd:CL_ClassRead) (Ms0:CL_TargetMajor list) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (FF:num).
       CL_genRecCheck_CheckM (CL_fueledOps mode FF) (CL_mkFEnv env2) p nestedBit params tbl rd Ms0 block =
         CL_Except_ok out ==>
       LENGTH params = p.nP ==>
       (!(M:CL_TargetMajor). MEM M Ms0 ==> CL_ClassOutParams p.nP M) ==>
       CL_EnvWF (CL_consBlockRecsT p 0 out env2))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  `CL_FEnv_ok (CL_mkFEnv env2)` by simp [CL_FEnv_ok_mkFEnv] >>
  drule_all CL_genRecCheck_run >> strip_tac >>
  drule_all CL_Cached_genRecCheck_outFacts >> strip_tac >>
  `!t. MEM t out ==> CL_LitShapeAt (FST t)` by
    (qspecl_then [`mode`, `CL_mkFEnv env2`] mp_tac CL_Cached_genRecCheck_outShape >>
     impl_tac >- simp [] >>
     disch_then (qspecl_then [`env2`, `p`, `nestedBit`, `params`, `tbl`, `rd`, `Ms0`, `block`, `out`, `FF`] mp_tac) >> simp []) >>
  irule CL_Cached_envWF_consBlockRecsT >> asm_rewrite_tac [] >>
  rpt (gen_tac ORELSE disch_tac) >>
  `oEL i (CL_tgtRs out) =
    SOME (FST t, SND (SND t), (FST (SND t)).nIdx, (FST (SND t)).ctors)`
    by fs [CL_tgtRs_def, oEL_EQ_EL, EL_MAP] >>
  qspecl_then [`mode`, `FF`, `CL_mkFEnv env2`] mp_tac CL_genStageRuleBinds >>
  simp [] >>
  disch_then (qspecl_then [`p`, `nestedBit`, `block`, `out`, `params`, `tbl`, `rd`, `Ms0`, `x`] mp_tac) >>
  simp [] >>
  disch_then (qspecl_then [`i`, `(FST t, SND (SND t), (FST (SND t)).nIdx, (FST (SND t)).ctors)`] mp_tac) >>
  simp [] >> disch_then (qspecl_then [`j`, `ctor`] mp_tac) >>
  simp [] >> disch_then (qspec_then `rhs` mp_tac) >> simp []
QED

Theorem grec31_constant_typeWF:
  !ops env cv u.
    CL_checkConstantValF_CheckM ops (CL_mkFEnv env) cv F F F = CL_Except_ok u ==>
    ~CL_Expr_hasFvar cv.type /\
    CL_Expr_allLevelParamsDefined cv.levelParams cv.type /\
    CL_Expr_constsResolve env cv.type /\
    CL_Expr_looseBVarsBounded 0 cv.type
Proof
  rpt gen_tac >>
  simp [CL_checkConstantValF_CheckM_def, CL_Except_bind_simps, CL_constsResolveF_eq] >>
  rpt (IF_CASES_TAC >> simp [])
QED

(* Lean: ConLeche.Cached.classStreamRecs_typeWF  Verify_Cached_GenRecC.lean:1187 *)
Theorem CL_Cached_classStreamRecs_typeWF:
  !(mode:CL_CheckMode) (env:CL_Env) (FF:num) (recs:CL_RecShape list) (cvs:CL_ConstantVal list).
    CL_classStreamRecs_CheckM (CL_fueledOps mode FF) (CL_mkFEnv env) recs = CL_Except_ok cvs ==>
    (!(rc:CL_RecShape).
       MEM rc recs ==>
       ~CL_Expr_hasFvar rc.cvR.type /\
       CL_Expr_allLevelParamsDefined rc.cvR.levelParams rc.cvR.type /\
       CL_Expr_constsResolve env rc.cvR.type /\
       CL_Expr_looseBVarsBounded 0 rc.cvR.type)
Proof
  rpt gen_tac >> qid_spec_tac `cvs` >> Induct_on `recs` >>
  simp [CL_classStreamRecs_CheckM_def, CL_Except_bind_ok] >>
  rpt strip_tac >> gvs [] >> metis_tac [grec31_constant_typeWF]
QED

Theorem grec31_bare_ok:
  !xs p n fe. CL_FEnv_ok fe ==> CL_FEnv_ok (CL_consBlockRecsBareF p n xs fe)
Proof
  Induct >> simp [CL_consBlockRecsBareF_def] >> rpt gen_tac >>
  rename1 `CL_consBlockRecsBareF _ _ (cvn :: _) _` >> PairCases_on `cvn` >>
  simp [CL_consBlockRecsBareF_def, CL_FEnv_ok_push]
QED

(* Lean: ConLeche.Cached.genRecCheck_outCv  Verify_Cached_GenRecC.lean:1208 *)
Theorem CL_Cached_genRecCheck_outCv:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (nestedBit:bool) (params:CL_Expr list) (tbl:CL_NestCtorNf list) (rd:CL_ClassRead) (Ms0:CL_TargetMajor list) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (FF:num).
       CL_genRecCheck_CheckM (CL_fueledOps mode FF) fe p nestedBit params tbl rd Ms0 block =
         CL_Except_ok out ==>
       LENGTH out = LENGTH p.recs /\
       (!(i:num) (rc:CL_RecShape) (oo:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
          oEL i p.recs = SOME rc ==>
          oEL i out = SOME oo ==>
          FST oo =
            (let xsrc = rc.cvR in
             (<| name := xsrc.name ; levelParams := xsrc.levelParams ; type := (FST oo).type |> : CL_ConstantVal))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  drule_all CL_genRecCheck_run >> strip_tac >> PairCases_on `x` >>
  fs [CL_GenStageRun_def] >>
  drule_all CL_classRecTysOk_run >> strip_tac >>
  `CL_FEnv_ok (CL_classFeR p x1 x5 rd.recCls fe)` suffices_by
    (strip_tac >> drule_all CL_classRecsRulesOk_run >> strip_tac >>
     conj_tac
     >- (`LENGTH p.recs <= LENGTH rd.recCls` suffices_by simp [MIN_EQ_LE] >>
         CCONTR_TAC >> fs [NOT_LE] >>
         qpat_x_assum `!i rc. oEL i p.recs = SOME rc ==> _`
           (qspecl_then [`LENGTH rd.recCls`, `EL (LENGTH rd.recCls) p.recs`] mp_tac) >>
         simp [oEL_EQ_EL]) >>
     rpt strip_tac >>
     qpat_x_assum `!i rc. oEL i p.recs = SOME rc ==> _`
       (qspecl_then [`i`, `rc`] mp_tac) >>
     simp [] >> strip_tac >>
     qpat_x_assum `!i cvG c. oEL i _ = SOME cvG ==> _`
       (qspecl_then [`i`, `cvG`, `c`] mp_tac) >>
     simp [] >> strip_tac >>
     gvs [CL_ClassRecTyRun_def]) >>
  simp [CL_classFeR_def] >> irule grec31_bare_ok >> simp []
QED

(* Lean: ConLeche.Cached.targetRecPins_unreserved  Verify_Cached_GenRecC.lean:1239 *)
Theorem CL_Cached_targetRecPins_unreserved:
  !(p:CL_BlockShape) (block:CL_ConstantInfo list).
    CL_targetRecPins_CheckM p block = CL_Except_ok () ==>
    (!(rc:CL_RecShape). MEM rc p.recs ==> ~CL_reservedRecName rc.cvR.name)
Proof
  rpt strip_tac >>
  `CL_blockRecNamesUnreserved p` by
    (CCONTR_TAC >> Cases_on `CL_blockRecLpsOk p` >>
     fs [CL_targetRecPins_CheckM_def, CL_Except_bind_simps]) >>
  pop_assum (mp_tac o REWRITE_RULE [CL_blockRecNamesUnreserved_def, EVERY_MEM]) >>
  disch_then (qspec_then `rc` mp_tac) >> simp []
QED

(* Lean: ConLeche.Cached.genRecCheck_out_unreserved  Verify_Cached_GenRecC.lean:1253 *)
Theorem CL_Cached_genRecCheck_out_unreserved:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (nestedBit:bool) (params:CL_Expr list) (tbl:CL_NestCtorNf list) (rd:CL_ClassRead) (Ms0:CL_TargetMajor list) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (FF:num).
       CL_genRecCheck_CheckM (CL_fueledOps mode FF) fe p nestedBit params tbl rd Ms0 block =
         CL_Except_ok out ==>
       (!(oo:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
          MEM oo out ==> ~CL_reservedRecName (FST oo).name))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
  drule_all CL_Cached_genRecCheck_outCv >> strip_tac >>
  drule_all CL_genRecCheck_run >> strip_tac >>
  fs [CL_GenStageRun_def] >>
  qpat_x_assum `MEM oo out` (mp_tac o REWRITE_RULE [MEM_EL]) >>
  disch_then (qx_choose_then `i` strip_assume_tac) >>
  `i < LENGTH p.recs` by fs [] >>
  `oEL i out = SOME oo` by simp [oEL_EQ_EL] >>
  `oEL i p.recs = SOME (EL i p.recs)` by simp [oEL_EQ_EL] >>
  `~CL_reservedRecName (EL i p.recs).cvR.name` by
    (qspecl_then [`p`, `block`] mp_tac CL_Cached_targetRecPins_unreserved >>
     simp [] >> disch_then (qspec_then `EL i p.recs` mp_tac) >> simp [EL_MEM]) >>
  qpat_x_assum `!i rc oo. oEL i p.recs = SOME rc ==> _`
    (qspecl_then [`i`, `EL i p.recs`, `oo`] mp_tac) >>
  simp [] >>
  disch_then (mp_tac o AP_TERM ``\cv:CL_ConstantVal. cv.name``) >> simp []
QED
