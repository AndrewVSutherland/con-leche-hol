Theory CL3_Verify_Inductives_PosDerivInv_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name
  CL_Verify_InstLevels_1 CLT_Kernel_Level CLT_Kernel_ExprOps CLT_Kernel_Env CLT3_Kernel_CheckerBase
  CLT_Verify_Shift CLT_Kernel_CoreDefs CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_PosDerivFun_1
  CL3_Verify_Inductives_PosDerivFun_2 CL3_Verify_Inductives_PosDerivFun_3 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Verify_Inductives_DirectInv_1
  CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3 CL3_Verify_Inductives_ReplaceApps_1
  CL3_Verify_Inductives_ReplaceApps_2 CL3_Verify_Inductives_ReplaceApps_3 CL3_Verify_Inductives_ReplaceApps_4
  CL3_Verify_Inductives_PosDerivInv_1 CL3_Verify_Inductives_PosDerivInv_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.nestCtors_deriv  Verify_Inductives_PosDerivInv.lean:359 *)
Theorem CL_nestCtors_deriv:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (recC:CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    (!(x:CL_Expr). CL_RunDeriv ops env ctx (recC x)) ==>
    (!(prog:CL_NestHole list) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (names:CL_Name list) (holes:CL_Expr list).
       CL_NestCtx_hiAt ctx (LENGTH prog) = hi ==>
       CL_ProgScoped ctx prog ==>
       (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x) ==>
       (!(x:CL_Expr). MEM x holes ==> CL_Expr_WScoped hi x) ==>
       LENGTH names <= LENGTH holes ==>
       (!(cs:(CL_ConstantVal # num) list) (st:CL_NestState) (os:(CL_NestFieldKind list # CL_Expr) list) (st':CL_NestState).
          (!(x:CL_ConstantVal # num). MEM x cs ==> ~CL_Expr_hasFvar (FST x).type) ==>
          CL_nestCtors_CheckM ctx ops env recC prog hi us ds names holes cs st = CL_Except_ok (os, st') ==>
          CL_DerivCache ops env ctx st ==>
          CL_DerivCache ops env ctx st' /\
          (?(ts:CL_PosTree list).
             CL_PosD ops env ctx (CL_PosJ_ctors prog hi us ds names holes cs) ts /\
             CL_NodesIn ops env ctx st st' ts /\
             CL_CtorsRec ops env ctx st'.ctorNfs prog hi us ds names holes cs /\
             LENGTH os = LENGTH cs /\
             (!(j:num) (ctor:CL_ConstantVal # num).
                oEL j cs = SOME ctor ==>
                (?(oo:CL_NestFieldKind list # CL_Expr).
                   oEL j os = SOME oo /\
                   CL_CtorOut ops env ctx st'.ctorNfs prog hi us ds names holes ctor oo)))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt (disch_then assume_tac) >>
  Induct_on ‘cs’
  >- (simp [Once CL_nestCtors_CheckM_def] >> rpt strip_tac >> gvs [] >>
      qexists_tac ‘[]’ >> simp [CL_PosD_ctorsNil, CL_NodesIn_nil, CL_CtorsRec_def, oEL_def]) >>
  rpt gen_tac >> strip_tac >> disch_tac >> disch_tac >>
  rename1 ‘CL_nestCtors_CheckM _ _ _ _ _ _ _ _ _ _ (x::cs) _ = _’ >>
  PairCases_on ‘x’ >>
  rename1 ‘CL_nestCtors_CheckM _ _ _ _ _ _ _ _ _ _ ((cv,nF)::cs) _ = _’ >>
  qpat_x_assum ‘CL_nestCtors_CheckM _ _ _ _ _ _ _ _ _ _ _ _ = _’ mp_tac >>
  simp [Once CL_nestCtors_CheckM_def, CL_Except_bind_simps] >>
  IF_CASES_TAC >> simp [CL_Except_bind_simps, CL_Except_bind_ok] >>
  disch_then
    (qx_choose_then ‘crest’ (CONJUNCTS_THEN2 assume_tac
       (qx_choose_then ‘ty’ (CONJUNCTS_THEN2 assume_tac
          (qx_choose_then ‘sv’ (CONJUNCTS_THEN2 assume_tac
             (qx_choose_then ‘r’ (CONJUNCTS_THEN2 assume_tac assume_tac)))))))) >>
  PairCases_on ‘r’ >>
  rename1 ‘CL_nestFields_CheckM _ _ _ _ _ _ _ _ = CL_Except_ok (ks,nds,cur,s1)’ >>
  pop_assum mp_tac >>
  simp [CL_Except_bind_simps] >> IF_CASES_TAC >> simp [CL_Except_bind_simps] >>
  IF_CASES_TAC >> simp [CL_Except_bind_simps, CL_Except_bind_ok] >>
  disch_then (qx_choose_then ‘result’ strip_assume_tac) >>
  PairCases_on ‘result’ >>
  rename1 ‘CL_nestCtors_CheckM _ _ _ _ _ _ _ _ _ _ cs _ = CL_Except_ok (os2,s2)’ >>
  pop_assum (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  qpat_x_assum ‘_ = os’ (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum ‘_ = st'’ (SUBST_ALL_TAC o SYM) >>
  ‘CL_nestCrest names us ds holes
     (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) = SOME crest’ by
    metis_tac [CL_unwrapOr_ok] >>
  ‘CL_Expr_WScoped (hi + 0) crest’ by
    (simp [] >>
     qspecl_then [‘names’,‘us’,‘ds’,‘holes’,‘hi’,
       ‘CL_Expr_instantiateLevelParams (cv:CL_ConstantVal).levelParams us cv.type’,‘crest’]
       mp_tac CL_WScoped_nestCrest >>
     fs [MEM_APPEND, CL_Expr_hasFvar_instantiateLevelParams, DISJ_IMP_THM, FORALL_AND_THM]) >>
  ‘CL_NestCtx_hiAt ctx (LENGTH prog) <= hi’ by simp [] >>
  ‘CL_RunDeriv ops env ctx (recC crest)’ by simp [] >>
  drule CL_nestFields_deriv >>
  disch_then (qspecl_then [‘prog’,‘hi’] mp_tac) >>
  simp [] >>
  disch_then (drule_all_then strip_assume_tac) >>
  rename1 ‘CL_NodesIn ops env ctx st s1 ts1’ >>
  qabbrev_tac ‘mid = <| keys := s1.keys; active := s1.active;
      ctorNfs := SNOC (CL_nestCtorNf ctx prog hi us ds cv nds cur) s1.ctorNfs |>’ >>
  ‘CL_DerivCache ops env ctx mid’ by
    (irule CL_DerivCache_grow >> qexists_tac ‘s1’ >> simp [Abbr‘mid’, SNOC_APPEND]) >>
  ‘CL_NodesIn ops env ctx st mid ts1’ by
    (irule CL_NodesIn_grow >> qexists_tac ‘s1’ >> simp [Abbr‘mid’, SNOC_APPEND]) >>
  qpat_x_assum ‘!st os st'. _ ==> _ ==> _ ==> _’
    (qspecl_then [‘mid’,‘os2’,‘s2’] mp_tac) >>
  impl_tac >- (fs [] >> metis_tac []) >>
  impl_tac >- (fs [Abbr‘mid’]) >>
  simp [] >> strip_tac >>
  rename1 ‘CL_NodesIn ops env ctx mid s2 ts2’ >>
  ‘!e. MEM e mid.ctorNfs ==> MEM e s2.ctorNfs’ by
    (qpat_x_assum ‘CL_NodesIn ops env ctx mid s2 ts2’ mp_tac >>
     simp [CL_NodesIn_def] >> metis_tac [MEM_APPEND]) >>
  qexists_tac ‘ts1 ++ ts2’ >>
  rpt conj_tac
  >- (irule CL_PosD_ctorsCons >> metis_tac [])
  >- (irule CL_NodesIn_trans >> metis_tac [])
  >- (simp [Once CL_CtorsRec_def, DISJ_IMP_THM, FORALL_AND_THM] >> conj_tac
      >- (rpt strip_tac >>
          ‘nds' = nds /\ cur' = cur’ by metis_tac [CL_posD_tele_fun] >>
          gvs [] >> qpat_x_assum ‘!e. MEM e mid.ctorNfs ==> _’ irule >>
          simp [Abbr‘mid’, SNOC_APPEND])
      >- (qpat_x_assum ‘CL_CtorsRec _ _ _ _ _ _ _ _ _ _ cs’ mp_tac >>
          simp [Once CL_CtorsRec_def]))
  >- simp []
  >- (rpt gen_tac >> Cases_on ‘j’ >> simp [oEL_def] >> rpt strip_tac >> gvs [] >>
      ONCE_REWRITE_TAC [CL_CtorOut_def] >>
      qexistsl_tac [‘crest’,‘nds’,‘cur’,‘ts1’] >> simp [] >>
      metis_tac [CL_NodesIn_def, CL_TreeRec_mono])
QED
