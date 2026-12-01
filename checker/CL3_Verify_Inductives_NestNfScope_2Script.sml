Theory CL3_Verify_Inductives_NestNfScope_2
Ancestors
  list indexedLists rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_ExprOps CL_Verify_Shift_1
  CL_Verify_Abstract_1 CLT_Verify_Shift CLT3_Kernel_Level CLT_Kernel_Name CL_Verify_InstLevels_1
  CLT_Kernel_Level CLT_Kernel_Env CLT3_Kernel_CheckerBase CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_FieldTele
  CLT3_Kernel_ExprOps CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2
  CL3_Verify_Inductives_DirectInv_3 CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2
  CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2 CL3_Verify_Cached_Erase_3
  CL3_Verify_Inductives_NestNfScope_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem nestFields_open_scope:
  !d a b. CL_ScB d (CL_Expr_forallE a b) ==>
    CL_ScB (d + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar d a) 0)
Proof
  rw [CL_ScB_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def]
  >- (irule CL_Expr_WScoped_instantiate1 >> simp []) >>
  irule CL_looseBVarsBounded_instantiate1 >> simp []
QED

(* Lean: ConLeche.nestFields_nfScoped  Verify_Inductives_NestNfScope.lean:276 *)
Theorem CL_nestFields_nfScoped:
  !(ctx:CL_NestCtx) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    CL_RecNf ctx rec ==>
    (!(prog:CL_NestHole list).
       CL_ProgScB ctx prog ==>
       (!(base:num) (err:CL_CheckError) (nF:num) (j:num) (cur:CL_Expr) (st:CL_NestState) (ks:CL_NestFieldKind list) (nds:CL_Expr list) (res:CL_Expr) (st':CL_NestState).
          CL_nestFields_CheckM rec prog base err nF j cur st = CL_Except_ok (ks, (nds, (res, st'))) ==>
          CL_ScB (base + j) cur ==>
          CL_NfStScoped ctx.nP st ==>
          CL_NfStScoped ctx.nP st' /\
          (!(i:num) (nd:CL_Expr). oEL i nds = SOME nd ==> CL_ScB (base + j + i) nd) /\
          CL_ScB (base + j + LENGTH nds) res))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> strip_tac >>
  ntac 2 gen_tac >> Induct_on `nF` >-
    rw [CL_nestFields_CheckM_def, oEL_def] >>
  rpt gen_tac >> rpt disch_tac >> Cases_on `cur` >>
  fs [Once CL_nestFields_CheckM_def, CL_Except_bind_ok] >>
  rename1 `rec _ _ _ _ _ = CL_Except_ok r` >>
  PairCases_on `r` >> fs [CL_Except_bind_ok] >>
  rename1 `CL_nestFields_CheckM _ _ _ _ _ _ _ _ = CL_Except_ok rs` >>
  PairCases_on `rs` >> fs [] >>
  `CL_ScB (base + j) C` by
    fs [CL_ScB_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def] >>
  `CL_ScB (base + (j + 1)) (CL_Expr_instantiate1 C0 (CL_Expr_fvar (base+j) C) 0)` by
    (REWRITE_TAC [ADD_ASSOC] >> irule nestFields_open_scope >> simp []) >>
  fs [CL_RecNf_def] >>
  qpat_x_assum `!p d k e s fk nd s'. rec _ _ _ _ _ = _ ==> _`
    (qspecl_then [`prog`, `base+j`, `0`, `C`, `st`, `r0`, `r1`, `r2`] mp_tac) >>
  simp [] >> strip_tac >>
  qpat_x_assum `!j cur st ks nds res st'. CL_nestFields_CheckM _ _ _ _ _ _ _ _ = _ ==> _`
    (qspecl_then [`j+1`, `CL_Expr_instantiate1 C0 (CL_Expr_fvar (base+j) C) 0`,
       `r2`, `rs0`, `rs1`, `res`, `st'`] mp_tac) >>
  simp [] >> strip_tac >> gvs [] >>
  conj_tac >-
    (Cases >> simp [oEL_def] >> rpt strip_tac >>
     qpat_x_assum `!i nd. oEL i rs1 = SOME nd ==> _` (drule_then mp_tac) >>
     `j + SUC n = n + (j + 1)` by decide_tac >>
     pop_assum (fn th => REWRITE_TAC [th]) >> simp []) >>
  `SUC (LENGTH rs1) = LENGTH rs1 + 1` by decide_tac >>
  pop_assum (fn th => REWRITE_TAC [th]) >> FIRST_ASSUM ACCEPT_TAC
QED

(* Lean: ConLeche.nestCtors_nfScoped  Verify_Inductives_NestNfScope.lean:334 *)
Theorem CL_nestCtors_nfScoped:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (recC:CL_Expr -> CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    (!(x:CL_Expr). CL_RecNf ctx (recC x)) ==>
    (!(prog:CL_NestHole list) (hi:num) (us:CL_Level list) (ds:CL_Expr list) (names:CL_Name list) (holes:CL_Expr list).
       (!(x:CL_Expr). MEM x ctx.params ==> CL_ScB ctx.nP x) ==>
       CL_ProgScB ctx prog ==>
       hi = CL_NestCtx_hiAt ctx (LENGTH prog) ==>
       (!(x:CL_Expr). MEM x ds ==> CL_ScB hi x) ==>
       (!(x:CL_Expr). MEM x holes ==> CL_ScB hi x) ==>
       LENGTH names <= LENGTH holes ==>
       (!(cs:(CL_ConstantVal # num) list) (st:CL_NestState) (os:(CL_NestFieldKind list # CL_Expr) list) (st':CL_NestState).
          CL_nestCtors_CheckM ctx ops env recC prog hi us ds names holes cs st = CL_Except_ok (os, st') ==>
          (!(x:CL_ConstantVal # num). MEM x cs ==> CL_ScB 0 (FST x).type) ==>
          CL_NfStScoped ctx.nP st ==>
          CL_NfStScoped ctx.nP st' /\
          (!(oo:CL_NestFieldKind list # CL_Expr). MEM oo os ==> CL_ScB hi (SND oo))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt (disch_tac) >>
  Induct_on `cs` >- rw [CL_nestCtors_CheckM_def] >>
  gen_tac >> PairCases_on `h` >> rpt gen_tac >> rpt disch_tac >>
  Cases_on `CL_Name_nodup h0.levelParams` >>
  fs [Once CL_nestCtors_CheckM_def, CL_Except_bind_ok, CL_Except_bind_simps] >>
  rename1 `CL_unwrapOr_CheckM _ _ = CL_Except_ok crest` >>
  rename1 `CL_nestFields_CheckM _ _ _ _ _ _ _ _ = CL_Except_ok r` >>
  PairCases_on `r` >> fs [CL_Except_bind_ok, CL_Except_bind_simps, AllCaseEqs()] >>
  rename1 `CL_nestCtors_CheckM _ _ _ _ _ _ _ _ _ _ _ _ = CL_Except_ok rr` >>
  PairCases_on `rr` >> fs [] >>
  `CL_ScB 0 h0.type` by
    (qpat_x_assum `!x. x = (h0,h1) \/ MEM x cs ==> _`
       (qspec_then `(h0,h1)` mp_tac) >> simp []) >>
  `CL_ScB 0 (CL_Expr_instantiateLevelParams h0.levelParams us h0.type)` by
    (drule_then strip_assume_tac CL_ScB_closed >>
     irule CL_ScB_of_closed >> simp [CL_Expr_hasFvar_instantiateLevelParams,
       CL_Expr_looseBVarsBounded_instantiateLevelParams]) >>
  `CL_ScB hi crest` by
    (drule_then assume_tac CL_unwrapOr_ok >>
     qspecl_then [`names`, `us`, `ds`, `holes`, `hi`,
       `CL_Expr_instantiateLevelParams h0.levelParams us h0.type`, `crest`]
       mp_tac CL_ScB_of_nestCrest >> simp [MEM_APPEND] >> metis_tac []) >>
  qmatch_asmsub_abbrev_tac `CL_nestFields_CheckM (recC crest) prog hi ferr h1 0 crest st` >>
  `CL_NfStScoped ctx.nP r3 /\
     (!i nd. oEL i r1 = SOME nd ==> CL_ScB (hi+i) nd) /\
     CL_ScB (hi + LENGTH r1) r2` by
    (mp_tac (Q.SPECL [`ctx`, `recC (crest:CL_Expr)`] CL_nestFields_nfScoped) >>
     simp [] >> disch_then (qspec_then `prog` mp_tac) >> simp [] >>
     disch_then (qspecl_then [`hi`, `ferr`, `h1`, `0`, `crest`, `st`,
       `r0`, `r1`, `r2`, `r3`] mp_tac) >> gvs []) >>
  `CL_ScB hi (CL_closeTelescope r1 hi r2)` by
    (irule CL_ScB_of_closeTelescope >> gvs []) >>
  `CL_ScB ctx.nP (CL_Expr_replaceFVars (CL_nestHoleImg ctx prog) (CL_closeTelescope r1 hi r2))` by
    (qspec_then `ctx` (drule_then mp_tac) CL_nestHoleImg_scb >>
     disch_then (qspec_then `prog` (drule_then (mp_tac o CONJUNCT2))) >>
     disch_then (qspec_then `CL_closeTelescope r1 hi r2` mp_tac) >> gvs []) >>
  `CL_NfStScoped ctx.nP <| keys := r3.keys; active := r3.active;
      ctorNfs := SNOC (CL_nestCtorNf ctx prog hi us ds h0 r1 r2) r3.ctorNfs |>` by
    (rw [CL_NfStScoped_def, SNOC_APPEND, MEM_APPEND] >>
     fs [CL_NfStScoped_def, CL_nestCtorNf_def]) >>
  qpat_x_assum `!st os st'. CL_nestCtors_CheckM _ _ _ _ _ _ _ _ _ _ _ _ = _ ==> _`
    (drule_then mp_tac) >> gvs [] >> strip_tac >> rw [] >> fs []
QED

(* Lean: ConLeche.frameHole_scb  Verify_Inductives_NestNfScope.lean:415 *)
Theorem CL_frameHole_scb:
  !(grp:(CL_Name # CL_Expr) list) (hi:num).
    (!(x:CL_Name # CL_Expr). MEM x grp ==> CL_ScB hi (SND x)) ==>
    (!(e:CL_Expr).
       MEM e (MAPi (\(i:num) (x:CL_Name # CL_Expr). CL_Expr_fvar (hi + i) (SND x)) grp) ==>
       CL_ScB (hi + LENGTH grp) e)
Proof
  rw [MEM_MAPi] >> Cases_on `EL n grp` >> gvs [] >>
  irule CL_ScB_fvar >> conj_tac >- decide_tac >>
  irule CL_ScB_mono >> qexists_tac `hi` >> simp [] >>
  metis_tac [EL_MEM, SND]
QED

(* Discharge an instantiated premise without re-generalizing the remaining parameters. *)
fun nest_mp_hyp ttac th = first_assum (fn hyp => ttac (MP th hyp));

(* Lean: ConLeche.nestFrame_nfScoped  Verify_Inductives_NestNfScope.lean:425 *)
Theorem CL_nestFrame_nfScoped:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    CL_NestCtxOk ctx ==>
    CL_NestCtxB ctx ==>
    CL_RecNf ctx rec ==>
    (!(x:CL_Expr). MEM x ctx.params ==> CL_ScB ctx.nP x) ==>
    (!(prog:CL_NestHole list).
       CL_ProgScB ctx prog ==>
       (!(hi:num) (us:CL_Level list) (ds:CL_Expr list) (nPc:num).
          hi = CL_NestCtx_hiAt ctx (LENGTH prog) ==>
          (!(x:CL_Expr). MEM x ds ==> CL_ScB hi x) ==>
          (!(grp:(CL_Name # CL_Expr) list).
             (!(x:CL_Name # CL_Expr). MEM x grp ==> CL_ScB hi (SND x)) ==>
             (!(st:CL_NestState) (st':CL_NestState).
                CL_nestFrame_CheckM ctx ops env rec prog hi us ds nPc grp st = CL_Except_ok st' ==>
                CL_NfStScoped ctx.nP st ==>
                CL_NfStScoped ctx.nP st'))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  fs [CL_nestFrame_CheckM_def, CL_Except_bind_ok] >>
  rename1 `CL_nestGroupCtors_CheckM _ _ _ = CL_Except_ok ctors` >>
  rename1 `CL_nestCtors_CheckM _ _ _ _ _ _ _ _ _ _ _ _ = CL_Except_ok r` >>
  PairCases_on `r` >> fs [] >>
  qabbrev_tac `new = REVERSE (MAP (\p:CL_Name # CL_Expr.
    <| key := <| cname := FST p; lvls := us; ds := ds |>;
       base := hi; nIdx := LENGTH (FST (CL_Expr_piBinders (SND p))) |>) grp)` >>
  `!h. MEM h new ==> h.key.ds = ds` by
    (rw [Abbr `new`, MEM_REVERSE, MEM_MAP] >> simp []) >>
  `!x. MEM x ds ==> CL_ScB (CL_NestCtx_hiAt ctx (LENGTH prog)) x` by gvs [] >>
  `CL_ProgScB ctx (new ++ prog)` by
    (mp_tac (Q.SPECL [`ctx`, `prog`] CL_ProgScB_push) >> simp [] >>
     disch_then (qspec_then `ds` (drule_then mp_tac)) >>
     disch_then (qspec_then `new` (drule_then ACCEPT_TAC))) >>
  `hi + LENGTH grp = CL_NestCtx_hiAt ctx (LENGTH (new ++ prog))` by
    (fs [Abbr `new`, CL_NestCtx_hiAt_def] >> decide_tac) >>
  `!x. MEM x ds ==> CL_ScB (hi + LENGTH grp) x` by
    (rpt strip_tac >> irule CL_ScB_mono >> qexists_tac `hi` >> simp []) >>
  `!x. MEM x ctors ==> CL_ScB 0 (FST x).type` by
    (drule_then (drule_then (drule_then ACCEPT_TAC)) CL_nestGroupCtors_scb) >>
  `!x. MEM x (MAPi (\i (c,ty). CL_Expr_fvar (hi+i) ty) grp) ==>
        CL_ScB (hi + LENGTH grp) x` by
    (qspecl_then [`grp`,`hi`] (drule_then mp_tac) CL_frameHole_scb >>
     simp [ELIM_UNCURRY]) >>
  `!x:CL_Expr. CL_RecNf ctx ((\y:CL_Expr. rec) x)` by simp [] >>
  `LENGTH (MAP FST grp) <= LENGTH (MAPi (\i (c,ty). CL_Expr_fvar (hi+i) ty) grp)` by simp [] >>
  mp_tac (Q.SPECL [`ops`, `env`, `ctx`, `\x:CL_Expr. rec`] CL_nestCtors_nfScoped) >>
  disch_then (nest_mp_hyp mp_tac) >>
  disch_then (qspecl_then [`new ++ prog`, `hi + LENGTH grp`, `us`, `ds`,
    `MAP FST grp`, `MAPi (\i (c,ty). CL_Expr_fvar (hi+i) ty) grp`]
    (nest_mp_hyp (nest_mp_hyp (nest_mp_hyp (nest_mp_hyp (nest_mp_hyp (nest_mp_hyp mp_tac))))))) >>
  disch_then (qspecl_then [`ctors`, `st`, `r0`, `st'`] mp_tac) >>
  gvs [Abbr `new`, ELIM_UNCURRY, ETA_THM, CL_NestCtx_hiAt_def]
QED

(* Lean: ConLeche.nestContNew_nfScoped  Verify_Inductives_NestNfScope.lean:455 *)
Theorem CL_nestContNew_nfScoped:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    CL_NestCtxOk ctx ==>
    CL_NestCtxB ctx ==>
    (!(d:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env d e = CL_Except_ok w ==> CL_Expr_WScoped d e ==> CL_Expr_WScoped d w) ==>
    (!(d:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env d e = CL_Except_ok w ==> CL_Expr_looseBVarsBounded 0 e ==> CL_Expr_looseBVarsBounded 0 w) ==>
    CL_RecNf ctx rec ==>
    (!(x:CL_Expr). MEM x ctx.params ==> CL_ScB ctx.nP x) ==>
    (!(prog:CL_NestHole list).
       CL_ProgScB ctx prog ==>
       (!(kb:num) (n:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (nPc:num).
          (!(x:CL_Expr). MEM x ds ==> CL_ScB (CL_NestCtx_hiAt ctx (LENGTH prog)) x) ==>
          (!(cty:CL_Expr).
             (!(d:num). (!(x:CL_Expr). MEM x ds ==> CL_ScB d x) ==> CL_ScB d cty) ==>
             (!(st:CL_NestState) (k:CL_NestFieldKind) (st':CL_NestState).
                CL_nestContNew_CheckM ctx ops env rec prog kb n us ds nPc cty st = CL_Except_ok (k, st') ==>
                CL_NfStScoped ctx.nP st ==>
                CL_NfStScoped ctx.nP st'))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qabbrev_tac `wp = CL_nestWalkStack ctx prog ds` >>
  `CL_ProgScB ctx wp /\ (!x. MEM x ds ==> CL_ScB (CL_NestCtx_hiAt ctx (LENGTH wp)) x)` by
    (rw [Abbr `wp`, CL_nestWalkStack_def, CL_ProgScB_def] >>
     fs [EVERY_MEM, CL_ScB_def] >> metis_tac [CL_WScoped_of_fvarsBelow, CL_Expr_fvarB_le]) >>
  qpat_x_assum `Abbrev (wp = _)` (fn th => fs [CL_nestContNew_CheckM_def,
    GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th), CL_Except_bind_ok]) >>
  rename1 `CL_nestGrowGroup_CheckM _ _ _ _ _ _ _ _ = CL_Except_ok grp` >>
  `CL_ScB (CL_NestCtx_hiAt ctx (LENGTH wp)) cty` by
    (qpat_x_assum `!d. (!x. MEM x ds ==> CL_ScB d x) ==> CL_ScB d cty`
       (qspec_then `CL_NestCtx_hiAt ctx (LENGTH wp)` mp_tac) >> simp []) >>
  `!x. MEM x grp ==> CL_ScB (CL_NestCtx_hiAt ctx (LENGTH wp)) (SND x)` by
    (qspec_then `ctx` mp_tac CL_nestGrowGroup_scb >> simp [] >>
     disch_then (qspecl_then [`ops`, `env`] (drule_then (drule_then mp_tac))) >>
     disch_then (qspecl_then [`CL_NestCtx_hiAt ctx (LENGTH wp)`,
       `CL_NestCtx_hiAt ctx (LENGTH wp)`, `us`, `ds`, `CL_nestFrameMates ctx n`,
       `[(n,cty)]`, `grp`] mp_tac) >> simp []) >>
  rename1 `CL_nestFrame_CheckM _ _ _ _ _ _ _ _ _ _ _ = CL_Except_ok st2` >>
  qmatch_asmsub_abbrev_tac `CL_nestFrame_CheckM ctx ops env rec wp _ us ds nPc grp ins` >>
  `CL_NfStScoped ctx.nP ins` by fs [Abbr `ins`, CL_NfStScoped_def] >>
  `CL_NfStScoped ctx.nP st2` by
    (mp_tac (Q.SPECL [`ops`, `env`, `ctx`, `rec`] CL_nestFrame_nfScoped) >>
     disch_then (nest_mp_hyp (nest_mp_hyp (nest_mp_hyp (nest_mp_hyp mp_tac)))) >>
     disch_then (qspec_then `wp` (nest_mp_hyp mp_tac)) >>
     disch_then (qspecl_then [`CL_NestCtx_hiAt ctx (LENGTH (wp:CL_NestHole list))`, `us`, `ds`, `nPc`]
       (fn th => nest_mp_hyp mp_tac (MP th (REFL ``CL_NestCtx_hiAt ctx (LENGTH (wp:CL_NestHole list))``)))) >>
     disch_then (qspec_then `grp` (nest_mp_hyp mp_tac)) >>
     disch_then (qspecl_then [`ins`, `st2`] mp_tac) >> simp []) >>
  gvs [CL_NfStScoped_def]
QED
