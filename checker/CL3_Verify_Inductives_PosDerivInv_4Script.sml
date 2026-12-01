Theory CL3_Verify_Inductives_PosDerivInv_4
Ancestors
  list rich_list indexedLists option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT3_Kernel_CheckerBase CLT_Kernel_Env
  CL_Kernel_Name_1 CLT3_Kernel_Name CLT_Kernel_Expr CLT3_Kernel_Inductives_FieldTele CL_Verify_Shift_1
  CLT_Kernel_Basis_Names CLT_Kernel_ExprOps CLT_Verify_Shift CLT3_Kernel_ExprOps
  CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2 CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_PosDerivFun_1 CL3_Verify_Inductives_PosDerivFun_2 CL3_Verify_Inductives_PosDerivFun_3
  CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2 CL3_Verify_Cached_Erase_3
  CL3_Verify_Inductives_NestContInv_1 CL3_Verify_Inductives_NestContInv_2 CL3_Verify_Inductives_PosNodes_1
  CL3_Verify_Inductives_PosDerivInv_1 CL3_Verify_Inductives_PosDerivInv_2 CL3_Verify_Inductives_PosDerivInv_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.nestGroupCtors_deriv  Verify_Inductives_PosDerivInv.lean:470 *)
Theorem CL_nestGroupCtors_deriv:
  !(ctx:CL_NestCtx) (nPc:num) (cs:CL_Name list) (ctors:(CL_ConstantVal # num) list).
    CL_nestGroupCtors_CheckM ctx nPc cs = CL_Except_ok ctors ==> CL_groupCtors ctx nPc cs = SOME ctors
Proof
  gen_tac >> gen_tac >> Induct_on `cs` >-
    simp [CL_nestGroupCtors_CheckM_def,CL_groupCtors_def] >>
  gen_tac >> gen_tac >> simp [CL_nestGroupCtors_CheckM_def, Once CL_groupCtors_def] >>
  Cases_on `CL_nestContainer ctx h` >>
  gvs [CL_unwrapOr_CheckM_def,CL_Except_bind_simps] >>
  PairCases_on `x` >> gvs [AllCaseEqs(),CL_Except_bind_ok,CL_Except_bind_simps] >>
  metis_tac []
QED

Theorem eraseDups_distinct_local:
  !l bs. ALL_DISTINCT bs ==> ALL_DISTINCT (CL_List_eraseDups_loop l bs)
Proof
  Induct >> simp [CL_List_eraseDups_loop_def, ALL_DISTINCT_REVERSE] >> rw []
QED

Theorem eraseDups_mem_local:
  !l bs c. MEM c (CL_List_eraseDups_loop l bs) <=> MEM c l \/ MEM c bs
Proof
  Induct >> simp [CL_List_eraseDups_loop_def] >> rw [] >> metis_tac []
QED

(* Lean: ConLeche.nestFrameMates_nodup  Verify_Inductives_PosDerivInv.lean:498 *)
Theorem CL_nestFrameMates_nodup:
  !(ctx:CL_NestCtx) (CC:CL_Name). ALL_DISTINCT (CC :: CL_nestFrameMates ctx CC)
Proof
  rpt gen_tac >> REWRITE_TAC [CL_nestFrameMates_def, ALL_DISTINCT] >>
  conj_tac >- simp [MEM_FILTER] >>
  irule FILTER_ALL_DISTINCT >> simp [CL_List_eraseDups_def,eraseDups_distinct_local]
QED

(* Lean: ConLeche.mem_nestFrameMates  Verify_Inductives_PosDerivInv.lean:504 *)
Theorem CL_mem_nestFrameMates:
  !(ctx:CL_NestCtx) (CC:CL_Name) (c:CL_Name).
    MEM c (CL_nestFrameMates ctx CC) ==> MEM c (CL_nestBlockOf ctx CC) /\ c <> CC
Proof
  simp [CL_nestFrameMates_def,MEM_FILTER,CL_List_eraseDups_def,eraseDups_mem_local]
QED

Theorem grpHoles_mem_local:
  !hi grp x. MEM x (CL_grpHoles hi grp) ==>
    ?i. i < LENGTH grp /\ x = CL_Expr_fvar (hi + i) (SND (EL i grp))
Proof
  rw [CL_grpHoles_def, MEM_EL, LENGTH_MAPi, EL_MAPi] >> qexists_tac `n` >> simp [] >>
  Cases_on `EL n grp` >> simp []
QED

(* Lean: ConLeche.nestFrame_deriv  Verify_Inductives_PosDerivInv.lean:510 *)
Theorem CL_nestFrame_deriv:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    CL_NestCtxOk ctx ==>
    (!(dep:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env dep e = CL_Except_ok w ==> CL_Expr_WScoped dep e ==> CL_Expr_WScoped dep w) ==>
    CL_RunDeriv ops env ctx rec ==>
    (!(prog:CL_NestHole list) (hi:num) (us:CL_Level list) (ds:CL_Expr list).
       CL_NestCtx_hiAt ctx (LENGTH prog) = hi ==>
       CL_ProgScoped ctx prog ==>
       (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x) ==>
       (!(grp:(CL_Name # CL_Expr) list) (st:CL_NestState) (st':CL_NestState).
          grp <> [] ==>
          ~MEM (FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr))) ctx.names /\
          FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr)) <> CL_quotName ==>
          (?(L:(CL_ConstantVal # num) list).
             CL_nestContainer ctx (FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr))) =
               SOME (LENGTH ds, L)) ==>
          ALL_DISTINCT (MAP (\(x:CL_Name # CL_Expr). FST x) grp) ==>
          (!(p:CL_Name # CL_Expr).
             MEM p grp ==>
             (?(nI:num).
                CL_nestInstType_CheckM ctx ops env hi
                  (<| cname := FST p ; lvls := us ; ds := ds |> : CL_NestKey) =
                  CL_Except_ok (nI, SND p))) ==>
          (!(p:CL_Name # CL_Expr).
             MEM p (TL grp) ==>
             MEM (FST p)
               (CL_nestBlockOf ctx (FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr))))) ==>
          MAP (\(x:CL_Name # CL_Expr). FST x) grp =
            FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr)) ::
              CL_nestFrameMates ctx (FST (CL_List_headD grp (CL_instInhabitedName, CL_instInhabitedExpr))) ==>
          CL_nestFrame_CheckM ctx ops env rec prog hi us ds (LENGTH ds) grp st = CL_Except_ok st' ==>
          CL_DerivCache ops env ctx st ==>
          CL_DerivCache ops env ctx st' /\
          (?(ts:CL_PosTree list).
             CL_PosD ops env ctx (CL_PosJ_frame prog us ds grp) ts /\
             CL_NodesIn ops env ctx st st' ts /\
             CL_FrameRec ops env ctx st'.ctorNfs prog us ds grp)))
Proof
  (rpt (gen_tac ORELSE DISCH_TAC) >> rpt (FIRST_X_ASSUM (fn th => if is_conj (concl th) orelse is_exists (concl th) then STRIP_ASSUME_TAC th else NO_TAC)) >>
  qpat_x_assum `CL_nestFrame_CheckM _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
  simp [CL_nestFrame_CheckM_def, CL_Except_bind_ok] >> strip_tac >>
  rename1 `CL_nestCtors_CheckM _ _ _ _ _ _ _ _ _ _ _ _ = CL_Except_ok xx` >>
  PairCases_on `xx` >> fs [] >>
  qpat_x_assum `MAP _ grp = _ :: _` (fn th => assume_tac th >> RULE_ASSUM_TAC (fn x => if aconv (concl x) (concl th) then x else REWRITE_RULE [GSYM th] x))) >>
  (sg `CL_groupCtors ctx (LENGTH ds) (MAP (\x. FST x) grp) = SOME ctors` >- (irule CL_nestGroupCtors_deriv >> first_assum ACCEPT_TAC)) >>
  (sg `!p. MEM p grp ==> CL_familyKeyCheck_CheckM ops env ctx.findQ hi (FST p) us ds = CL_Except_ok ()` >-
  (qpat_x_assum `CL_familyKeyChecks_CheckM _ _ _ _ _ _ _ = _` (mp_tac o REWRITE_RULE [CL_familyKeyChecks_ok]) >> rpt strip_tac >> first_x_assum irule >> simp [MEM_MAP] >> qexists_tac `p` >> simp [])) >>
  (sg `!x. MEM x (CL_grpHoles hi grp) ==> CL_Expr_WScoped (hi + LENGTH grp) x` >-
  (rpt strip_tac >> drule grpHoles_mem_local >> strip_tac >>
   `MEM (EL i grp) grp` by simp [EL_MEM] >>
   qpat_x_assum `!p. MEM p grp ==> ?nI. _` drule >> strip_tac >>
   `CL_Expr_WScoped hi (SND (EL i grp))` by
     (mp_tac (Q.SPEC `ctx` CL_nestInstType_wscoped) >> impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [`ops`,`env`] mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [`hi`,`hi`,`(<|cname := FST (EL i grp); lvls := us; ds := ds|> : CL_NestKey)`,`nI`,`SND (EL i grp)`] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> disch_then irule >> simp [] >> first_assum ACCEPT_TAC) >>
   simp [CL_Expr_WScoped_def] >> irule CL_Expr_WScoped_mono >> qexists_tac `hi` >> simp [])) >>
  (sg `!x. MEM x ctors ==> ~CL_Expr_hasFvar (FST x).type` >-
  (rpt strip_tac >> drule_all_then strip_assume_tac CL_groupCtors_mem >>
   drule_all_then strip_assume_tac CL_nestContainer_mem >>
   fs [CL_NestCtxOk_def] >> first_x_assum drule >> simp [CL_ConstantInfo_toConstantVal_def])) >>
  (mp_tac (Q.SPECL [`ops`,`env`,`ctx`,`\x:CL_Expr. rec`] CL_nestCtors_deriv) >>
  impl_tac >- (simp [] >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`REVERSE (CL_grpNews us ds hi grp) ++ prog`,`hi + LENGTH grp`,`us`,`ds`,`MAP (\x. FST x) grp`,`CL_grpHoles hi grp`] mp_tac) >>
  impl_tac >- (simp [CL_grpNews_def, CL_NestCtx_hiAt_def] >> fs [CL_NestCtx_hiAt_def])) >>
  (impl_tac >- (qspecl_then [`ctx`,`prog`] mp_tac CL_ProgScoped_push >> impl_tac >- first_assum ACCEPT_TAC >> disch_then (qspecl_then [`us`,`ds`] mp_tac) >> fs [])) >>
  (impl_tac >- (rpt strip_tac >> irule CL_Expr_WScoped_mono >> qexists_tac `hi` >> simp [] >> qpat_x_assum `!x. MEM x ds ==> CL_Expr_WScoped hi x` irule >> simp [])) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  (impl_tac >- simp [CL_grpHoles_def]) >>
  (disch_then (qspecl_then [`ctors`,`st`,`xx0`,`st'`] mp_tac) >> impl_tac >- first_assum ACCEPT_TAC) >>
  (sg `CL_nestCtors_CheckM ctx ops env (\x. rec) (REVERSE (CL_grpNews us ds hi grp) ++ prog) (hi + LENGTH grp) us ds (MAP (\x. FST x) grp) (CL_grpHoles hi grp) ctors st = CL_Except_ok (xx0, st')` >- (qpat_x_assum `CL_nestCtors_CheckM _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >> simp [CL_grpNews_def, CL_grpHoles_def, ELIM_UNCURRY])) >>
  (strip_tac >> qpat_x_assum `CL_nestCtors_CheckM _ _ _ _ _ _ _ _ _ _ _ _ = _ ==> _` mp_tac >> impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac) >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  (qexists_tac `ts` >> rpt conj_tac) >| [
    (irule CL_PosD_frame >> qpat_x_assum `CL_NestCtx_hiAt _ _ = _` (fn th => assume_tac th >> rpt conj_tac >> simp [th]) >> qpat_x_assum `CL_PosD _ _ _ (CL_PosJ_ctors _ _ _ _ _ _ _) _` mp_tac >> qpat_x_assum `MAP _ grp = _ :: _` (fn th => REWRITE_TAC [th]) >> simp []),
    first_assum ACCEPT_TAC,
    (simp [CL_FrameRec_def] >> rpt strip_tac >> qpat_x_assum `CL_CtorsRec _ _ _ _ _ _ _ _ _ _ _` mp_tac >> qpat_x_assum `MAP _ grp = _ :: _` (fn th => REWRITE_TAC [th]) >> simp [])]
QED

(* Lean: ConLeche.nestAcceptGroup_mem  Verify_Inductives_PosDerivInv.lean:576 *)
Theorem CL_nestAcceptGroup_mem:
  !(us:CL_Level list) (ds:CL_Expr list) (grp:(CL_Name # CL_Expr) list) (keys:CL_NestKey list) (k:CL_NestKey).
    MEM k (CL_nestAcceptGroup us ds grp keys) ==>
    MEM k keys \/
    (?(p:CL_Name # CL_Expr). MEM p grp /\ k = (<| cname := FST p ; lvls := us ; ds := ds |> : CL_NestKey))
Proof
  gen_tac >> gen_tac >> Induct_on `grp` >- simp [CL_nestAcceptGroup_def] >>
  rpt gen_tac >> rename1 `CL_nestAcceptGroup us ds (p :: grp) keys` >> PairCases_on `p` >>
  simp [CL_nestAcceptGroup_def] >> IF_CASES_TAC >> strip_tac >>
  first_x_assum drule >> simp [MEM_SNOC] >> metis_tac [FST]
QED

(* Lean: ConLeche.nestContNew_deriv  Verify_Inductives_PosDerivInv.lean:593 *)
Theorem CL_nestContNew_deriv:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    CL_NestCtxOk ctx ==>
    (!(dep:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env dep e = CL_Except_ok w ==> CL_Expr_WScoped dep e ==> CL_Expr_WScoped dep w) ==>
    CL_RunDeriv ops env ctx rec ==>
    (!(prog:CL_NestHole list).
       CL_ProgScoped ctx prog ==>
       (!(kb:num) (n:CL_Name) (us:CL_Level list).
          ~MEM n ctx.names ==>
          n <> CL_quotName ==>
          (!(ds:CL_Expr list).
             (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH prog)) x) ==>
             (!(nPc:num).
                LENGTH ds = nPc ==>
                (?(L:(CL_ConstantVal # num) list). CL_nestContainer ctx n = SOME (nPc, L)) ==>
                (!(nI:num) (cty:CL_Expr).
                   CL_nestInstType_CheckM ctx ops env (CL_NestCtx_hiAt ctx (LENGTH prog))
                     (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey) =
                     CL_Except_ok (nI, cty) ==>
                   (!(st:CL_NestState) (k:CL_NestFieldKind) (st':CL_NestState).
                      CL_nestContNew_CheckM ctx ops env rec prog kb n us ds nPc cty st =
                        CL_Except_ok (k, st') ==>
                      CL_DerivCache ops env ctx st ==>
                      CL_DerivCache ops env ctx st' /\
                      k = CL_NestFieldKind_nested (kb <> 0) /\
                      (?(nI1:num) (cty1:CL_Expr) (grp:(CL_Name # CL_Expr) list).
                         CL_nestInstType_CheckM ctx ops env
                           (CL_NestCtx_hiAt ctx (LENGTH (CL_nestWalkStack ctx prog ds)))
                           (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey) =
                           CL_Except_ok (nI1, cty1) /\
                         CL_List_headQ grp = SOME (n, cty1) /\
                         (?(ts:CL_PosTree list).
                            CL_PosD ops env ctx (CL_PosJ_frame (CL_nestWalkStack ctx prog ds) us ds grp) ts /\
                            CL_NodesIn ops env ctx st st'
                              [CL_PosTree_node prog (CL_nestWalkStack ctx prog ds)
                                 (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey)
                                 grp
                                 ts]))))))))
Proof
  (rpt (gen_tac ORELSE DISCH_TAC) >> fs [] >>
   qpat_x_assum `CL_nestContNew_CheckM _ _ _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
   simp [CL_nestContNew_CheckM_def, CL_Except_bind_ok] >> strip_tac) >>
  (qpat_x_assum `LENGTH ds = nPc` (SUBST_ALL_TAC o SYM) >> qpat_x_assum `_ = k` (SUBST_ALL_TAC o SYM) >> qpat_x_assum `_ = st'` (SUBST_ALL_TAC o SYM)) >>
  (`CL_ProgScoped ctx (CL_nestWalkStack ctx prog ds)` by (rw [CL_nestWalkStack_def, CL_ProgScoped_nil])) >>
  (sg `!x. MEM x ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH (CL_nestWalkStack ctx prog ds))) x` >- (simp [CL_nestWalkStack_def] >> IF_CASES_TAC >> fs [EVERY_MEM] >> rpt strip_tac >>
     irule CL_WScoped_of_fvarsBelow >> conj_tac >- metis_tac [] >> irule CL_Expr_fvarB_le >> fs [])) >>
  (  sg `CL_nestInstType_CheckM ctx ops env (CL_NestCtx_hiAt ctx (LENGTH (CL_nestWalkStack ctx prog ds))) <|cname := n; lvls := us; ds := ds|> = CL_Except_ok (nI,cty)` >-
    (irule CL_nestInstType_mono_hi >> qexists_tac `CL_NestCtx_hiAt ctx (LENGTH prog)` >>
     simp [] >> rw [CL_nestWalkStack_def, CL_NestCtx_hiAt_def])) >>
  (  drule CL_nestGrowGroup_inv' >> strip_tac >> BasicProvers.VAR_EQ_TAC >>
  mp_tac (Q.SPECL [`ops`,`env`,`ctx`,`rec`] CL_nestFrame_deriv) >>
  rpt (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`CL_nestWalkStack ctx prog ds`,`CL_NestCtx_hiAt ctx (LENGTH (CL_nestWalkStack ctx prog ds))`,`us`,`ds`] mp_tac) >>
  simp [] >>
  disch_then (qspecl_then [`(n,cty)::ext`] mp_tac) >> simp [CL_List_headD_def]) >>
  (disch_then (qspecl_then [`<|keys := st.keys; active := MAP (\p. <|cname := FST p; lvls := us; ds := ds|>) ((n,cty)::ext) ++ st.active; ctorNfs := st.ctorNfs|>`, `st2`] mp_tac)) >>
  (impl_tac >- (mp_tac (Q.SPECL [`ctx`,`n`] CL_nestFrameMates_nodup) >> simp [ALL_DISTINCT])) >>
  (impl_tac >- (rw [] >> simp [] >> metis_tac [])) >>
  (impl_tac >- (rpt strip_tac >>
     `MEM (FST p) (CL_nestFrameMates ctx n)` by (qpat_x_assum `MAP _ ext = _` (SUBST1_TAC o SYM) >> simp [MEM_MAP] >> metis_tac []) >>
     drule CL_mem_nestFrameMates >> simp [])) >>
  (impl_tac >- (fs [])) >>
  (impl_tac >- (fs [CL_DerivCache_def])) >>
  strip_tac >> conj_tac >- ((simp [CL_DerivCache_def] >> rpt gen_tac >> IF_CASES_TAC >> simp []) >- ((strip_tac >> drule CL_nestAcceptGroup_mem >> strip_tac) >- (fs [CL_DerivCache_def]) >> (strip_tac >> BasicProvers.VAR_EQ_TAC >> simp [CL_KeyDR_def] >>
   `CL_nestWalkStack ctx prog ds = []` by simp [CL_nestWalkStack_def] >> fs [] >>
   qexistsl_tac [`(n,cty)::ext`, `ts`] >> fs [CL_NodesIn_def]) >> (disj2_tac >> qpat_x_assum `MAP _ ext = _` (SUBST1_TAC o SYM) >> simp [MEM_MAP] >> qexists_tac `p` >> simp [])) >> (fs [CL_DerivCache_def])) >>
  (qexists_tac `(n,cty)::ext` >> simp [CL_List_headQ_def] >> qexists_tac `ts` >> simp [] >>
  irule CL_NodesIn_of_eq_right >> qexists_tac `st2` >> simp [] >>
  irule CL_NodesIn_walked >> simp [] >>
  irule CL_NodesIn_of_eq_left >> qexists_tac `<|keys := st.keys; active := MAP (\p. <|cname := FST p; lvls := us; ds := ds|>) ((n,cty)::ext) ++ st.active; ctorNfs := st.ctorNfs|>` >> simp [])
QED
