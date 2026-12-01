Theory CL3_Verify_Cached_BlockPushes_1
Ancestors
  CLT_Prelude CLT3_Prelude list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env
  CLT3_Kernel_Error CLT3_Kernel_Name CLT3_Kernel_Inductives_SumInstall CL_Kernel_Name_1
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_StreamRecs CLT_Kernel_Level
  CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Basis_Names CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockInstall
  CL3_Verify_Inductives_StreamRecsInv_1 CL3_Verify_Inductives_StreamRecsInv_2 CL3_Kernel_Install_1
  CL3_Kernel_Inductives_StreamRecs_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Inductives_GenRecRun_1
  CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4
  CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7
  CL3_Verify_Inductives_GenRecRun_8 CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_CheckerBase_1 CL3_Verify_Inductives_RecCheckRun_1 CL3_Verify_Inductives_RecCheckRun_2
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Inductives_SumInstall_1 CL3_Kernel_Inductives_BlockTail_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.liftLooseBVars_succ_instantiate1  Verify_Cached_BlockPushes.lean:22 *)
Theorem CL_Expr_liftLooseBVars_succ_instantiate1:
  !(v:CL_Expr) (e:CL_Expr) (k:num) (c:num).
    CL_Expr_instantiate1 (CL_Expr_liftLooseBVars (k + 1) c e) v c = CL_Expr_liftLooseBVars k c e
Proof
gen_tac >> Induct_on `e` >> simp [CL_Expr_liftLooseBVars_def, CL_Expr_instantiate1_def] >>
  rpt gen_tac >> IF_CASES_TAC >> simp [CL_Expr_instantiate1_def] >>
  TRY (rpt (COND_CASES_TAC >> simp [])) >> intLib.ARITH_TAC
QED

(* Lean: ConLeche.Expr.liftLooseBVars_amount_zero  Verify_Cached_BlockPushes.lean:40 *)
Theorem CL_Expr_liftLooseBVars_amount_zero:
  !(e:CL_Expr) (c:num). CL_Expr_liftLooseBVars 0 c e = e
Proof
Induct_on `e` >> simp [CL_Expr_liftLooseBVars_def]
QED

(* Lean: ConLeche.Expr.dropVars_lift  Verify_Cached_BlockPushes.lean:49 *)
Theorem CL_Expr_dropVars_lift:
  !(e:CL_Expr) (n:num). CL_Expr_dropVars n (CL_Expr_liftLooseBVars n 0 e) = e
Proof
gen_tac >> Induct_on `n` >>
  simp [CL_Expr_dropVars_def, CL_Expr_liftLooseBVars_amount_zero,
        REWRITE_RULE [GSYM ADD1] CL_Expr_liftLooseBVars_succ_instantiate1]
QED

(* Lean: ConLeche.recFire_nested  Verify_Cached_BlockPushes.lean:57 *)
Theorem CL_recFire_nested:
  !(p:CL_BlockShape) (rc:CL_RecShape) (lvls:CL_Level list) (pins:CL_Expr list).
    ~(rc.tgt < CL_BlockShape_k p) ==>
    CL_streamNestedOk rc.cvR.type rc.mI rc.rP (CL_RecRuleFire_nested lvls pins) ==>
    CL_recFire p rc = CL_RecRuleFire_nested lvls pins
Proof
rpt gen_tac >> strip_tac >>
  disch_then (strip_assume_tac o MATCH_MP CL_streamNestedOk_read) >>
  simp [CL_recFire_def, LENGTH_COUNT_LIST, REWRITE_RULE [LENGTH_MAP] (Q.SPECL [`MAP f xs`, `ys`] TAKE_LENGTH_APPEND), MAP_MAP_o, combinTheory.o_DEF] >>
  rpt (pop_assum kall_tac) >> Induct_on `pins` >> simp [CL_Expr_dropVars_lift]
QED

(* Lean: ConLeche.sumRules_of_shape  Verify_Cached_BlockPushes.lean:77 *)
Theorem CL_sumRules_of_shape:
  !(rec:CL_Name) (rs:CL_RecRule list) (cs:(CL_ConstantVal # num) list).
    CL_streamRulesShape_CheckM rec rs cs = CL_Except_ok () ==>
    CL_sumRules cs (MAP (\(x:CL_RecRule). x.rhs) rs) =
      MAP
        (\(x:CL_RecRule).
           (<| ctor := x.ctor ; nfields := x.nfields ; fire := CL_RecRuleFire_plain ; rhs := x.rhs |> : CL_RecRule))
        rs
Proof
gen_tac >> Induct_on `rs` >> Cases_on `cs` >>
  simp [CL_streamRulesShape_CheckM_def, CL_sumRules_def, CL_Except_bind_simps] >>
  gen_tac >> IF_CASES_TAC >> gvs [CL_Except_bind_simps]
QED

(* Lean: ConLeche.RecAgrees  Verify_Cached_BlockPushes.lean:96 *)
Definition CL_RecAgrees_def:
  CL_RecAgrees (p:CL_BlockShape) (rc:CL_RecShape) (oo:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) <=>
    FST oo =
      (let xsrc = rc.cvR in
       (<| name := xsrc.name ; levelParams := xsrc.levelParams ; type := (FST oo).type |> : CL_ConstantVal)) /\
    rc.tgt = CL_Option_getD (FST (SND oo)).member (CL_BlockShape_k p) /\
    (!(m:num). (FST (SND oo)).member = SOME m ==> m < CL_BlockShape_k p) /\
    (rc.isK <=> CL_recKExpected p (FST (SND oo))) /\
    CL_streamRulesShape_CheckM rc.cvR.name rc.rules (FST (SND oo)).ctors = CL_Except_ok () /\
    CL_streamNestedOk rc.cvR.type rc.mI rc.rP (CL_generatedFire (FST (SND oo)) rc.rP)
End

(* Lean: ConLeche.RecAgrees.rules  Verify_Cached_BlockPushes.lean:107 *)
Theorem CL_RecAgrees_rules:
  !(p:CL_BlockShape) (rc:CL_RecShape) (oo:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
    CL_RecAgrees p rc oo ==>
    MAP
      (\(x:CL_RecRule).
         (<| ctor := x.ctor ; nfields := x.nfields ; fire := CL_recFire p rc ; rhs := x.rhs |> : CL_RecRule))
      rc.rules =
      CL_generatedRules rc.rP (FST (SND oo)) (MAP (\(x:CL_RecRule). x.rhs) rc.rules)
Proof
rpt gen_tac >> simp [CL_RecAgrees_def] >> strip_tac >>
  drule CL_sumRules_of_shape >> strip_tac >>
  simp [CL_generatedRules_def] >>
  Cases_on `(FST (SND oo)).member` >>
  fs [CL_Option_getD_def, CL_generatedFire_def]
  >- (`CL_recFire p rc = CL_auxRuleFire (FST (SND oo)) rc.rP` by
         (gvs [CL_auxRuleFire_def] >> irule CL_recFire_nested >> simp []) >>
      simp [MAP_MAP_o, combinTheory.o_DEF]) >>
  `rc.tgt < CL_BlockShape_k p` by metis_tac [] >> simp [CL_recFire_def]
QED

(* Lean: ConLeche.blockRecs_eq_infos  Verify_Cached_BlockPushes.lean:130 *)
Theorem CL_blockRecs_eq_infos:
  !(p:CL_BlockShape) (rs:CL_RecShape list) (os:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (m:num).
    LENGTH rs = LENGTH os ==>
    (!(i:num) (rc:CL_RecShape) (oo:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       oEL i rs = SOME rc ==> oEL i os = SOME oo ==> oEL (m + i) p.recs = SOME rc /\ CL_RecAgrees p rc oo) ==>
    CL_blockRecs p rs = CL_blockRecInfosTF p m (CL_streamRecs rs os)
Proof
gen_tac >> Induct_on `rs` >> Cases_on `os` >>
  simp [CL_blockRecs_def, CL_streamRecs_def, CL_blockRecInfosTF_def] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  qpat_assum `!i rc oo. oEL i (h'::rs) = SOME rc ==> _`
    (qspecl_then [`0`,`h'`,`h`] (strip_assume_tac o SIMP_RULE (srw_ss()) [oEL_def])) >>
  `!i rc oo. oEL i rs = SOME rc ==> oEL i t = SOME oo ==>
         oEL ((m+1)+i) p.recs = SOME rc /\ CL_RecAgrees p rc oo` by
     (rpt gen_tac >> rpt disch_tac >>
      qpat_x_assum `!i rc oo. _` (qspecl_then [`SUC i`,`rc`,`oo`] mp_tac) >>
      simp [oEL_def, ADD1, AC ADD_ASSOC ADD_COMM]) >>
  `CL_blockRecs p rs = CL_blockRecInfosTF p (m+1) (CL_streamRecs rs t)` by
    (qpat_x_assum `!os m. LENGTH _ = LENGTH _ ==> _` (qspecl_then [`t`,`m+1`] mp_tac) >>
     impl_tac >- FIRST_ASSUM ACCEPT_TAC >> impl_tac >- FIRST_ASSUM ACCEPT_TAC >> disch_then ACCEPT_TAC) >>
  qpat_x_assum `!i rc oo. oEL i (h'::rs) = SOME rc ==> _` kall_tac >>
  `CL_List_getD p.recs m CL_instInhabitedRecShape = h'` by
     simp [CL_List_getD_def, CL_Option_getD_def] >>
  drule CL_RecAgrees_rules >> strip_tac >>
  gvs [CL_RecAgrees_def,
       CL_BlockShape_majorIdxAt_def, CL_BlockShape_rulePrefixAt_def, CL_streamRecs_def,
       CL_blockRecInfosTF_def, CL_ConstantVal_component_equality]
QED

(* Lean: ConLeche.streamKCheck_inv  Verify_Cached_BlockPushes.lean:157 *)
Theorem CL_streamKCheck_inv:
  !(p:CL_BlockShape) (recs:CL_RecShape list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
    CL_streamKCheck_CheckM p recs out = CL_Except_ok () ==>
    (!(i:num) (rc:CL_RecShape) (oo:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       oEL i recs = SOME rc ==> oEL i out = SOME oo ==> (rc.isK <=> CL_recKExpected p (FST (SND oo))))
Proof
gen_tac >> Induct_on `recs` >> Cases_on `out` >>
  simp [CL_streamKCheck_CheckM_def, CL_Except_bind_simps, oEL_def] >>
  gen_tac >> IF_CASES_TAC >> gvs [CL_Except_bind_simps] >>
  rpt strip_tac >> Cases_on `i` >> gvs [oEL_def] >> metis_tac []
QED

Theorem BlockPushes_classFeR_ok:
  !p Ms cvs cs fe. CL_FEnv_ok fe ==> CL_FEnv_ok (CL_classFeR p Ms cvs cs fe)
Proof
  `!p xs m fe. CL_FEnv_ok fe ==> CL_FEnv_ok (CL_consBlockRecsBareF p m xs fe)` by
    (gen_tac >> Induct_on `xs` >> simp [CL_consBlockRecsBareF_def] >>
     Cases_on `h` >> simp [CL_consBlockRecsBareF_def, CL_FEnv_ok_push]) >>
  simp [CL_classFeR_def]
QED

Theorem BlockPushes_genRecGen_cls:
  (CL_genRecGen p params Ms formerTysC rd ctors pre).cls = Ms
Proof
  simp [CL_genRecGen_def]
QED

Theorem BlockPushes_member_bound:
  CL_TargetMajorRun ops fe p pfvs fvs mty M ==> M.member = SOME m ==> m < CL_BlockShape_k p
Proof
  simp [Once CL_TargetMajorRun_cases] >> strip_tac >>
  gvs [CL_BlockShape_k_def, oEL_THM, AllCaseEqs()]
QED

Theorem BlockPushes_class_nfs_member_bound:
  CL_FEnv_ok fe1 ==>
  CL_classMajors_CheckM (CL_fueledOps mode FF) fe1 p params keys = CL_Except_ok Ms0 ==>
  CL_classesNfs_CheckM (CL_fueledOps mode FF) env p ftys tbl Ms0 = CL_Except_ok Ms ==>
  (CL_List_getD Ms c CL_instInhabitedTargetMajor).member = SOME m ==>
  m < CL_BlockShape_k p
Proof
  rpt strip_tac >> drule CL_classesNfs_run >> strip_tac >>
  qspecl_then [`mode`,`fe1`] mp_tac CL_classMajors_run >> simp [] >>
  disch_then (drule_then strip_assume_tac) >>
  `c < LENGTH Ms` by
    (CCONTR_TAC >> fs [CL_List_getD_def, oEL_THM, CL_Option_getD_def, CL_instInhabitedTargetMajor_def]) >>
  `oEL c Ms0 = SOME (EL c Ms0) /\ oEL c keys = SOME (EL c keys)` by simp [oEL_THM] >>
  `?nfs. oEL c Ms = SOME
      (<| ind := (EL c Ms0).ind; lvls := (EL c Ms0).lvls; ds := (EL c Ms0).ds;
          nPc := (EL c Ms0).nPc; nIdx := (EL c Ms0).nIdx; ctors := (EL c Ms0).ctors;
          member := (EL c Ms0).member; nfs := nfs; pfvs := (EL c Ms0).pfvs |> : CL_TargetMajor)` by metis_tac [] >>
  `?x. CL_ClassMajorRun mode FF fe1 p params (EL c keys) (EL c Ms0) x` by metis_tac [SOME_11] >>
  fs [CL_ClassMajorRun_def, CL_List_getD_def, CL_Option_getD_def] >>
  drule CL_targetMajorOf_run >> strip_tac >> metis_tac [BlockPushes_member_bound]
QED

(* Lean: ConLeche.genRecCheck_outMajor  Verify_Cached_BlockPushes.lean:178 *)
Theorem CL_genRecCheck_outMajor:
  !(mode:CL_CheckMode) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe:CL_FEnv).
       CL_FEnv_ok fe ==>
       (!(p:CL_BlockShape) (nestedBit:bool) (params:CL_Expr list) (tbl:CL_NestCtorNf list) (rd:CL_ClassRead) (Ms0:CL_TargetMajor list) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (FF:num).
          CL_checkBlockClasses_CheckM (CL_fueledOps mode FF) fe1 p params = CL_Except_ok (rd, Ms0) ==>
          CL_genRecCheck_CheckM (CL_fueledOps mode FF) fe p nestedBit params tbl rd Ms0 block =
            CL_Except_ok out ==>
          (!(i:num) (rc:CL_RecShape) (oo:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
             oEL i p.recs = SOME rc ==>
             oEL i out = SOME oo ==>
             rc.tgt = CL_Option_getD (FST (SND oo)).member (CL_BlockShape_k p) /\
             (!(m:num). (FST (SND oo)).member = SOME m ==> m < CL_BlockShape_k p))))
Proof
rpt (gen_tac ORELSE disch_tac) >>
  `?x. CL_GenStageRun mode FF fe p nestedBit params tbl rd Ms0 block out
        (FST x) (FST (SND x)) (FST (SND (SND x))) (FST (SND (SND (SND x))))
        (FST (SND (SND (SND (SND x))))) (SND (SND (SND (SND (SND x)))))` by
      metis_tac [CL_genRecCheck_run] >>
  `?keys. CL_ClassesRun mode FF fe1 p params rd Ms0 keys` by metis_tac [CL_checkBlockClasses_run] >>
  PairCases_on `x` >> fs [CL_GenStageRun_def, CL_ClassesRun_def] >>
  rename1 `CL_genRecGen p params Ms formerTysC rd ctors pre` >>
  rename1 `CL_classRecTysOk_CheckM _ _ _ _ _ _ _ = CL_Except_ok cvGs` >>
  `?c cvG gty. oEL i rd.recCls = SOME c /\ oEL i cvGs = SOME cvG /\
               CL_ClassRecTyRun mode FF fe (CL_genRecGen p params Ms formerTysC rd ctors pre)
                 (CL_BlockShape_k p) rc c cvG gty` by metis_tac [CL_classRecTysOk_run] >>
  `?rhss. oEL i out = SOME (cvG, (CL_List_getD Ms c CL_instInhabitedTargetMajor, rhss))` by
      metis_tac [CL_classRecsRulesOk_run, BlockPushes_classFeR_ok, BlockPushes_genRecGen_cls] >>
  qpat_x_assum `CL_ClassRecTyRun _ _ _ _ _ _ _ _ _` mp_tac >>
  gvs [CL_ClassRecTyRun_def, BlockPushes_genRecGen_cls] >> strip_tac >> simp [] >>
  metis_tac [BlockPushes_class_nfs_member_bound]
QED

(* Lean: ConLeche.consBlockInds_consts'  Verify_Cached_BlockPushes.lean:228 *)
Theorem CL_consBlockInds_consts':
  !(p1:CL_BlockShape) (isRec:bool) (cvs:CL_ConstantVal list) (i:num) (env:CL_Env).
    CL_consBlockInds p1 isRec cvs i env =
      <| consts := (REVERSE
                    (MAP
                       (\(x:CL_ConstantVal # num).
                          CL_ConstantInfo_indInfo (FST x) (CL_blockCapsAt p1 (SND x) isRec))
                       (CL_List_zipIdx cvs i)) ++
                    env.consts) ;
         tables := env.tables |>
Proof
ntac 2 gen_tac >> Induct_on `cvs` >>
  simp [CL_consBlockInds_def, CL_List_zipIdx_def, CL_Env_component_equality]
QED

(* Lean: ConLeche.consSumCtors_eq  Verify_Cached_BlockPushes.lean:239 *)
Theorem CL_consSumCtors_eq:
  !(nP:num) (TT:CL_Name) (cs:(CL_ConstantVal # num) list) (env:CL_Env).
    CL_consSumCtors nP TT cs env =
      <| consts := (REVERSE
                    (MAP (\(c:CL_ConstantVal # num). CL_ConstantInfo_ctorInfo (FST c) nP (SND c) TT) cs) ++
                    env.consts) ;
         tables := env.tables |>
Proof
ntac 2 gen_tac >> Induct_on `cs` >>
  simp [CL_consSumCtors_def, CL_Env_component_equality]
QED

(* Lean: ConLeche.consBlockCtors_eq  Verify_Cached_BlockPushes.lean:249 *)
Theorem CL_consBlockCtors_eq:
  !(nP:num) (L:(CL_Name # (CL_ConstantVal # num) list) list) (env:CL_Env).
    CL_consBlockCtors nP L env =
      <| consts := (REVERSE
                    (FLAT
                       (MAP
                          (\(g:CL_Name # (CL_ConstantVal # num) list).
                             MAP
                               (\(c:CL_ConstantVal # num).
                                  CL_ConstantInfo_ctorInfo (FST c) nP (SND c) (FST g))
                               (SND g))
                          L)) ++
                    env.consts) ;
         tables := env.tables |>
Proof
gen_tac >> Induct_on `L`
  >- simp [CL_consBlockCtors_def, CL_Env_component_equality] >>
  gen_tac >> PairCases_on `h` >>
  simp [CL_consBlockCtors_def, CL_consSumCtors_eq, REVERSE_APPEND, APPEND_ASSOC]
QED

(* Lean: ConLeche.consBlockRecsT_eq_infos  Verify_Cached_BlockPushes.lean:260 *)
Theorem CL_consBlockRecsT_eq_infos:
  !(q:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (m:num) (env:CL_Env).
    CL_consBlockRecsT q m out env =
      <| consts := (REVERSE (CL_blockRecInfosTF q m out) ++ env.consts) ; tables := env.tables |>
Proof
gen_tac >> Induct_on `out`
  >- simp [CL_consBlockRecsT_def, CL_blockRecInfosTF_def, CL_Env_component_equality] >>
  gen_tac >> PairCases_on `h` >>
  simp [CL_consBlockRecsT_def, CL_blockRecInfosTF_def]
QED
