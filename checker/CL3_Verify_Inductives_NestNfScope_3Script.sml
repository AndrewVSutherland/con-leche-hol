Theory CL3_Verify_Inductives_NestNfScope_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps
  CLT_Kernel_Env CLT3_Kernel_ExprOps CLT3_Kernel_CheckerBase CLT_Verify_Shift CLT_Kernel_Basis_Names
  CL_Verify_Abstract_1 CL_Verify_Shift_1 CLT_Verify_Inductives_NestedRead CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_BlockInstall CLT_Verify_EnvWF CL_Verify_EnvWF_1 CLT_Kernel_Level
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2
  CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4
  CL3_Verify_Inductives_NestContInv_1 CL3_Verify_Inductives_NestContInv_2 CL3_Verify_Cached_Erase_1
  CL3_Verify_Cached_Erase_2 CL3_Verify_Cached_Erase_3 CL3_Verify_Inductives_NestNfScope_1
  CL3_Verify_Inductives_NestNfScope_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.nestContKey_nfScoped  Verify_Inductives_NestNfScope.lean:493 *)
Theorem CL_nestContKey_nfScoped:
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
                CL_nestContKey_CheckM ctx ops env rec prog kb n us ds nPc cty st = CL_Except_ok (k, st') ==>
                CL_NfStScoped ctx.nP st ==>
                CL_NfStScoped ctx.nP st'))))
Proof
  rpt strip_tac >>
  gvs [CL_nestContKey_CheckM_def, AllCaseEqs()] >>
  irule CL_nestContNew_nfScoped >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  qexistsl_tac [‘cty’, ‘ds’, ‘env’, ‘k’, ‘kb’, ‘n’, ‘nPc’, ‘ops’, ‘prog’, ‘rec’, ‘st’, ‘us’] >>
  simp [] >> conj_tac >> first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.nestCont_nfScoped  Verify_Inductives_NestNfScope.lean:515 *)
Theorem CL_nestCont_nfScoped:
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
       (!(kb:num) (n:CL_Name) (us:CL_Level list) (args:CL_Expr list) (dep:num).
          (!(a:CL_Expr). MEM a args ==> CL_ScB dep a) ==>
          (!(st:CL_NestState) (k:CL_NestFieldKind) (st':CL_NestState).
             CL_nestCont_CheckM ctx ops env rec prog kb n us args st = CL_Except_ok (k, st') ==>
             CL_NfStScoped ctx.nP st ==>
             CL_NfStScoped ctx.nP st')))
Proof
  rpt strip_tac >> drule CL_nestCont_inv >> strip_tac >>
  qspecl_then [‘ops’, ‘env’, ‘ctx’, ‘rec’] mp_tac CL_nestContKey_nfScoped >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then ‘prog’ mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [‘kb’, ‘n’, ‘us’, ‘TAKE nPc args’, ‘nPc’] mp_tac) >>
  impl_tac
  >- (fs [EVERY_MEM, CL_ScB_def] >>
      metis_tac [MEM_TAKE, CL_WScoped_of_fvarsBelow, CL_Expr_fvarB_le]) >>
  disch_then (qspec_then ‘cty’ mp_tac) >>
  impl_tac
  >- (rpt strip_tac >> qspec_then ‘ctx’ mp_tac CL_nestInstType_scb >>
      impl_tac >- first_assum ACCEPT_TAC >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [‘ops’, ‘env’] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [‘CL_NestCtx_hiAt ctx (LENGTH prog)’, ‘d’,
        ‘<|cname := n; lvls := us; ds := TAKE nPc args|> : CL_NestKey’, ‘nI’, ‘cty’] mp_tac) >>
      simp []) >>
  disch_then (qspecl_then [‘st’, ‘k’, ‘st'’] mp_tac) >> simp []
QED

Theorem nf_nonforall[local]:
  !w (f:CL_Expr -> CL_Expr -> 'a) z.
    (~(?a b. w = CL_Expr_forallE a b)) ==>
    (case w of CL_Expr_forallE a b => f a b | _ => z) = z
Proof
  Cases_on ‘w’ >> simp []
QED

(* Lean: ConLeche.nestPos_nfScoped  Verify_Inductives_NestNfScope.lean:534 *)
Theorem CL_nestPos_nfScoped:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx).
    CL_NestCtxOk ctx ==>
    CL_NestCtxB ctx ==>
    (!(x:CL_Expr). MEM x ctx.params ==> CL_ScB ctx.nP x) ==>
    (!(d:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env d e = CL_Except_ok w ==> CL_Expr_WScoped d e ==> CL_Expr_WScoped d w) ==>
    (!(d:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env d e = CL_Except_ok w ==> CL_Expr_looseBVarsBounded 0 e ==> CL_Expr_looseBVarsBounded 0 w) ==>
    (!(fuel:num). CL_RecNf ctx (CL_nestPos_CheckM ops env ctx fuel))
Proof
  rpt gen_tac >> rpt disch_tac >> Induct_on ‘fuel’
  >- simp [CL_RecNf_def, CL_nestPos_CheckM_def] >>
  simp [CL_RecNf_def, Once CL_nestPos_CheckM_def, Once CL_Except_bind_ok] >>
  rpt gen_tac >> disch_then strip_assume_tac >> rpt disch_tac >>
  rename1 ‘ops.whnf env dep e = CL_Except_ok w’ >>
  ‘CL_ScB dep w’ by (fs [CL_ScB_def] >> metis_tac []) >>
  Cases_on ‘CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) w’
  >- (Cases_on ‘?a b. w = CL_Expr_forallE a b’
      >- (gvs [] >>
          Cases_on ‘CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) a’ >>
          gvs [CL_Except_bind_ok, EXISTS_PROD] >>
          ‘CL_ScB (dep + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar dep a) 0)’ by
            (fs [CL_ScB_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def] >>
             metis_tac [CL_Expr_WScoped_instantiate1, CL_looseBVarsBounded_instantiate1,
                        numLib.DECIDE “0 + 1 = (1:num)”]) >>
          qpat_x_assum ‘CL_RecNf _ _’
            (fn th => drule_all_then strip_assume_tac (REWRITE_RULE [CL_RecNf_def] th)) >>
          fs [CL_ScB_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def] >>
          metis_tac [CL_WScoped_abstract1, CL_looseBVarsBounded_abstract1,
                     numLib.DECIDE “0 + 1 = (1:num)”]) >>
      fs [nf_nonforall] >>
      Cases_on ‘CL_Expr_getAppFn w’ >> gvs [CL_Except_bind_ok, EXISTS_PROD, AllCaseEqs()] >>
      rename1 ‘CL_nestCont_CheckM ctx ops env _ prog kb n us _ st = CL_Except_ok (k,st')’ >>
      qspecl_then [‘ops’, ‘env’, ‘ctx’, ‘CL_nestPos_CheckM ops env ctx fuel’] mp_tac CL_nestCont_nfScoped >>
      impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
      impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
      impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspec_then ‘prog’ mp_tac) >> simp [] >>
      disch_then (qspecl_then [‘kb’, ‘n’, ‘us’, ‘CL_Expr_getAppArgs nff’, ‘dep’] mp_tac) >>
      impl_tac >- metis_tac [CL_ScB_getAppArgs] >>
      disch_then (qspecl_then [‘st’, ‘k’, ‘st'’] mp_tac) >> simp []) >>
  Cases_on ‘CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) e’ >> gvs []
QED

(* Lean: ConLeche.nestRoot_nfScoped  Verify_Inductives_NestNfScope.lean:607 *)
Theorem CL_nestRoot_nfScoped:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx).
    CL_NestCtxOk ctx ==>
    CL_NestCtxB ctx ==>
    (!(d:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env d e = CL_Except_ok w ==> CL_Expr_WScoped d e ==> CL_Expr_WScoped d w) ==>
    (!(d:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env d e = CL_Except_ok w ==> CL_Expr_looseBVarsBounded 0 e ==> CL_Expr_looseBVarsBounded 0 w) ==>
    (!(holes:CL_Expr list).
       CL_nestHoles ctx = SOME holes ==>
       (!(x:CL_Expr). MEM x ctx.params ==> CL_ScB ctx.nP x) ==>
       (!(css:(CL_ConstantVal # num) list list) (st:CL_NestState) (outs:(CL_NestFieldKind list # CL_Expr) list list) (st':CL_NestState).
          CL_nestRoot_CheckM ops env ctx holes css st = CL_Except_ok (outs, st') ==>
          (!(cs:(CL_ConstantVal # num) list).
             MEM cs css ==> (!(x:CL_ConstantVal # num). MEM x cs ==> CL_ScB 0 (FST x).type)) ==>
          CL_NfStScoped ctx.nP st ==>
          CL_NfStScoped ctx.nP st'))
Proof
  rpt gen_tac >> rpt disch_tac >> gen_tac >> rpt disch_tac >>
  ‘!x. MEM x holes ==> CL_ScB (CL_NestCtx_hiAt ctx 0) x’ by
    (rpt strip_tac >>
     qspec_then ‘ctx’ mp_tac CL_nestHoles_ok >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- metis_tac [CL_ScB_def] >>
     disch_then (qspec_then ‘holes’ mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then ‘x’ mp_tac) >>
     simp [CL_ScB_def] >> strip_tac >> gvs [CL_Expr_looseBVarsBounded_def]) >>
  ‘LENGTH holes = LENGTH ctx.names’ by metis_tac [CL_nestHoles_length] >>
  ‘!x. MEM x ctx.params ==> CL_ScB (CL_NestCtx_hiAt ctx 0) x’ by
    (rpt strip_tac >> irule CL_ScB_mono >> qexists_tac ‘ctx.nP’ >>
     simp [CL_NestCtx_hiAt_def]) >>
  ‘!x. CL_RecNf ctx (CL_nestPos_CheckM ops env ctx (CL_whnfWalkFuel x))’ by
    (gen_tac >> qspecl_then [‘ops’, ‘env’, ‘ctx’] mp_tac CL_nestPos_nfScoped >>
     impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then ‘CL_whnfWalkFuel x’ ACCEPT_TAC)) >>
  Induct_on ‘css’ >>
  simp [CL_nestRoot_CheckM_def, CL_Except_bind_ok, EXISTS_PROD] >>
  rpt strip_tac >>
  rename1 ‘CL_nestCtors_CheckM _ _ _ _ _ _ _ _ _ _ cs st = CL_Except_ok (oo,st1)’ >>
  ‘CL_NfStScoped ctx.nP st1’ suffices_by metis_tac [] >>
  qspecl_then [‘ops’, ‘env’, ‘ctx’, ‘\x. CL_nestPos_CheckM ops env ctx (CL_whnfWalkFuel x)’]
    mp_tac CL_nestCtors_nfScoped >>
  impl_tac >- (BETA_TAC >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [‘[]’, ‘CL_NestCtx_hiAt ctx 0’, ‘MAP CL_Level_param ctx.lps’,
                           ‘ctx.params’, ‘ctx.names’, ‘holes’] mp_tac) >>
  simp [CL_ProgScB_def] >>
  disch_then (qspecl_then [‘cs’, ‘st’, ‘oo’, ‘st1’] mp_tac) >> simp []
QED

(* Lean: ConLeche.nestSeeds_nfScoped  Verify_Inductives_NestNfScope.lean:648 *)
Theorem CL_nestSeeds_nfScoped:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx).
    CL_NestCtxOk ctx ==>
    CL_NestCtxB ctx ==>
    (!(x:CL_Expr). MEM x ctx.params ==> CL_ScB ctx.nP x) ==>
    (!(d:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env d e = CL_Except_ok w ==> CL_Expr_WScoped d e ==> CL_Expr_WScoped d w) ==>
    (!(d:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env d e = CL_Except_ok w ==> CL_Expr_looseBVarsBounded 0 e ==> CL_Expr_looseBVarsBounded 0 w) ==>
    (!(ks:(CL_NestKey # num) list) (st:CL_NestState) (st':CL_NestState).
       CL_nestSeeds_CheckM ops env ctx ks st = CL_Except_ok st' ==>
       (!(s:CL_NestKey # num).
          MEM s ks ==> (!(x:CL_Expr). MEM x (FST s).ds ==> CL_ScB (CL_NestCtx_hiAt ctx 0) x)) ==>
       CL_NfStScoped ctx.nP st ==>
       CL_NfStScoped ctx.nP st')
Proof
  rpt gen_tac >> rpt disch_tac >> Induct_on ‘ks’
  >- simp [CL_nestSeeds_CheckM_def] >>
  Cases_on ‘h’ >>
  simp [CL_nestSeeds_CheckM_def, CL_Except_bind_ok, EXISTS_PROD] >>
  rpt strip_tac >>
  rename1 ‘CL_nestInstType_CheckM ctx ops env _ key = CL_Except_ok (nI,cty)’ >>
  rename1 ‘CL_nestContKey_CheckM _ _ _ (CL_nestPos_CheckM _ _ _ fuel) _ _ _ _ _ nPc _ st =
           CL_Except_ok (k,st1)’ >>
  ‘CL_NfStScoped ctx.nP st1’ suffices_by metis_tac [] >>
  qspecl_then [‘ops’, ‘env’, ‘ctx’, ‘CL_nestPos_CheckM ops env ctx fuel’] mp_tac CL_nestContKey_nfScoped >>
  impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- (qspecl_then [‘ops’, ‘env’, ‘ctx’] mp_tac CL_nestPos_nfScoped >>
     impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then ‘fuel’ ACCEPT_TAC)) >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then ‘[]’ mp_tac) >> simp [CL_ProgScB_def] >>
  disch_then (qspecl_then [‘0’, ‘key.cname’, ‘key.lvls’, ‘key.ds’, ‘nPc’] mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspec_then ‘cty’ mp_tac) >>
  impl_tac
  >- (rpt strip_tac >> qspec_then ‘ctx’ mp_tac CL_nestInstType_scb >>
      impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [‘ops’, ‘env’] mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [‘CL_NestCtx_hiAt ctx 0’, ‘d’, ‘key’, ‘nI’, ‘cty’] mp_tac) >>
      simp []) >>
  disch_then (qspecl_then [‘st’, ‘k’, ‘st1’] mp_tac) >> simp []
QED

(* Lean: ConLeche.nestCtx_ok_of_envWF  Verify_Inductives_NestNfScope.lean:682 *)
Theorem CL_nestCtx_ok_of_envWF:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(p:CL_BlockShape) (fvsP:CL_Expr list).
       (!(ms:CL_MemberShape). MEM ms p.members ==> ~CL_Expr_hasFvar ms.cvT.type) ==>
       CL_NestCtxOk (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)) /\
       CL_NestCtxB (CL_BlockShape_nestCtx p fvsP (CL_Env_findQ env)))
Proof
  rw [CL_NestCtxOk_def, CL_NestCtxB_def, CL_BlockShape_nestCtx_def, MEM_MAP] >>
  fs [CL_EnvWF_def, CL_ConstWF_def] >> metis_tac [CL_Env_findQ_mem]
QED

(* Lean: ConLeche.nestCtx_params_scb  Verify_Inductives_NestNfScope.lean:693 *)
Theorem CL_nestCtx_params_scb:
  !(p:CL_BlockShape) (TT:CL_Expr) (rest:CL_Expr) (fvsP:CL_Expr list) (findQ:CL_Name -> CL_ConstantInfo option).
    CL_ScB 0 TT ==>
    CL_openPisAtFvars p.nP TT 0 = SOME (fvsP, rest) ==>
    (!(x:CL_Expr).
       MEM x (CL_BlockShape_nestCtx p fvsP findQ).params ==>
       CL_ScB (CL_BlockShape_nestCtx p fvsP findQ).nP x)
Proof
  simp [CL_BlockShape_nestCtx_def] >>
  rpt strip_tac >> drule_then drule CL_ScB_openPis >> simp [] >> strip_tac >>
  fs [MEM_EL] >>
  ‘oEL n fvsP = SOME (EL n fvsP)’ by simp [oEL_THM] >>
  res_tac >> gvs [] >> irule CL_ScB_fvar >> simp []
QED
