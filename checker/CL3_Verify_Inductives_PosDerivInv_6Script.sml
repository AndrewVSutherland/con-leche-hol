Theory CL3_Verify_Inductives_PosDerivInv_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps
  CLT_Kernel_Basis_Names CL_Verify_InferLemmas_1 CLT_Kernel_Env CLT3_Kernel_ExprOps CL_Verify_Shift_1
  CLT3_Kernel_CheckerBase CL_Kernel_Name_1 CLT_Verify_Shift CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2 CL3_Verify_Inductives_NestContInv_1
  CL3_Verify_Inductives_NestContInv_2 CL3_Verify_Cached_Erase_1 CL3_Verify_Cached_Erase_2
  CL3_Verify_Cached_Erase_3 CL3_Verify_Inductives_PosDerivInv_1 CL3_Verify_Inductives_PosDerivInv_2
  CL3_Verify_Inductives_PosDerivInv_3 CL3_Verify_Inductives_PosDerivInv_4 CL3_Verify_Inductives_PosDerivInv_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem CL_nestPos_cont_step[local]:
  CL_NestCtxOk ctx /\
  (!dep e w. ops.whnf env dep e = CL_Except_ok w ==>
             CL_Expr_WScoped dep e ==> CL_Expr_WScoped dep w) /\
  CL_RunDeriv ops env ctx rec /\
  CL_ProgScoped ctx prog /\ CL_DerivCache ops env ctx st /\
  ops.whnf env dep e = CL_Except_ok w /\ CL_Expr_WScoped dep w /\
  CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) w /\
  CL_Expr_getAppFn w = CL_Expr_const n us /\ ~MEM n ctx.names /\
  CL_nestCont_CheckM ctx ops env rec prog kb n us (CL_Expr_getAppArgs w) st =
    CL_Except_ok (k, st') ==>
  CL_DerivCache ops env ctx st' /\
  ?ts. CL_PosD ops env ctx (CL_PosJ_field prog dep kb e k w) ts /\
       CL_NodesIn ops env ctx st st' ts
Proof
  strip_tac >> drule CL_nestCont_inv >> strip_tac >>
  fs [EVERY_MEM] >>
  qabbrev_tac `ds = TAKE nPc (CL_Expr_getAppArgs w)` >>
  `LENGTH ds = nPc` by simp [Abbr `ds`, LENGTH_TAKE] >>
  `!x. MEM x ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH prog)) x`
    by (fs [Abbr `ds`] >> rpt strip_tac >>
        metis_tac [CL_WScoped_of_fvarsBelow, CL_Expr_fvarB_le,
                   CL_Expr_WScoped_getAppArgs, MEM_TAKE]) >>
  qspecl_then [`ops`,`env`,`ctx`,`rec`] mp_tac CL_nestContKey_deriv >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `prog` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`kb`,`n`,`us`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `ds` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `nPc` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- (qexists_tac `L` >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`nI`,`cty`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`st`,`k`,`st'`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `LENGTH ds = nPc` (K ALL_TAC) >>
  strip_tac >> gvs [] >>
  qunabbrev_tac `ds`
  >- (qexists_tac `[CL_PosTree_node prog prog
         (<| cname := n; lvls := us; ds := TAKE nPc (CL_Expr_getAppArgs w) |>) grp ts]` >>
      conj_tac >- (match_mp_tac (Q.SPECL
        [`ops`,`env`,`ctx`,`prog`,`dep`,`kb`,`e`,`w`,`n`,`us`,`L`,`nPc`,`nI`,`cty`,`grp`,`ts`] CL_PosD_contNew) >>
        fs [ADD_COMM]) >> first_assum ACCEPT_TAC)
  >- (qexists_tac `[CL_PosTree_node prog []
         (<| cname := n; lvls := us; ds := TAKE nPc (CL_Expr_getAppArgs w) |>) grp ts]` >>

      `!x. MEM x (TAKE nPc (CL_Expr_getAppArgs w)) ==>
           CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0) x`
        by (rpt strip_tac >> metis_tac [CL_WScoped_of_fvarsBelow, CL_Expr_fvarB_le]) >>
      conj_tac >- (match_mp_tac (Q.SPECL
        [`ops`,`env`,`ctx`,`prog`,`dep`,`kb`,`e`,`w`,`n`,`us`,`L`,`nPc`,`nI`,`cty`,`grp`,`ts`] CL_PosD_contHit) >>
        fs [ADD_COMM] >> metis_tac []) >> first_assum ACCEPT_TAC)
QED

Theorem CL_nestPos_head_step[local]:
  CL_NestCtxOk ctx /\
  (!dep e w. ops.whnf env dep e = CL_Except_ok w ==>
             CL_Expr_WScoped dep e ==> CL_Expr_WScoped dep w) /\
  CL_RunDeriv ops env ctx rec /\
  CL_ProgScoped ctx prog /\ CL_DerivCache ops env ctx st /\
  ops.whnf env dep e = CL_Except_ok w /\ CL_Expr_WScoped dep w /\
  CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) w /\
  (case CL_Expr_getAppFn w of
     CL_Expr_fvar i ty =>
       (case CL_nestHoleAt ctx prog i of
          NONE => CL_Except_error CL_nestNonValid
        | SOME h =>
          if EVERY (\x. ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) x)
                 (CL_Expr_getAppArgs w) /\ LENGTH (CL_Expr_getAppArgs w) = h.nIdx then
             CL_Except_ok
               (if i < CL_NestCtx_hiAt ctx 0 then
                  if kb = 0 then CL_NestFieldKind_recursive (i - ctx.nP)
                  else CL_NestFieldKind_reflexive (i - ctx.nP)
                else CL_NestFieldKind_inProgress, (w, st))
          else CL_Except_error CL_nestNonValid)
   | CL_Expr_const n us =>
       if MEM n ctx.names then CL_Except_error CL_nestNonValid
       else CL_Except_bind
         (CL_nestCont_CheckM ctx ops env rec prog kb n us (CL_Expr_getAppArgs w) st)
         (\(kk,ss). CL_Except_ok (kk,(w,ss)))
   | _ => CL_Except_error CL_nestNonValid) = CL_Except_ok (k,(nff,st')) ==>
  CL_DerivCache ops env ctx st' /\
  ?ts. CL_PosD ops env ctx (CL_PosJ_field prog dep kb e k nff) ts /\
       CL_NodesIn ops env ctx st st' ts
Proof
  strip_tac >> Cases_on `CL_Expr_getAppFn w` >> fs []
  >~ [`CL_Expr_getAppFn w = CL_Expr_fvar i ty`] >-
   (Cases_on `CL_nestHoleAt ctx prog i` >> fs [] >>
    rename1 `CL_nestHoleAt ctx prog i = SOME h` >>
    Cases_on `EVERY (\x. ~CL_Expr_nestOcc ctx.names ctx.nP
                         (CL_NestCtx_hiAt ctx (LENGTH prog)) x) (CL_Expr_getAppArgs w) /\
               LENGTH (CL_Expr_getAppArgs w) = h.nIdx` >> gvs [EVERY_MEM] >>
    qexists_tac `[]` >> simp [CL_NodesIn_nil] >>
    drule CL_nestHoleAt_some >> strip_tac >>
    Cases_on `i < CL_NestCtx_hiAt ctx 0` >> simp []
    >- (drule_all CL_nestHoleAt_root >> strip_tac >> gvs [] >>
        irule CL_PosD_hole >> metis_tac [])
    >- (`CL_NestCtx_hiAt ctx 0 <= i` by decide_tac >>
        drule_all CL_nestHoleAt_frame >> strip_tac >>
        irule CL_PosD_frameHole >> metis_tac []))
  >~ [`CL_Expr_getAppFn w = CL_Expr_const n us`] >-
   (Cases_on `MEM n ctx.names` >> gvs [CL_Except_bind_ok, pairTheory.EXISTS_PROD] >>
    irule CL_nestPos_cont_step >> metis_tac [])
QED

(* Lean: ConLeche.nestPos_deriv  Verify_Inductives_PosDerivInv.lean:750 *)
Theorem CL_nestPos_deriv:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx).
    CL_NestCtxOk ctx ==>
    CL_NestRootOk ctx ==>
    (!(dep:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env dep e = CL_Except_ok w ==> CL_Expr_WScoped dep e ==> CL_Expr_WScoped dep w) ==>
    (!(fuel:num). CL_RunDeriv ops env ctx (CL_nestPos_CheckM ops env ctx fuel))
Proof
  rpt gen_tac >> rpt disch_tac >> Induct_on `fuel`
  >- simp [CL_RunDeriv_def, CL_nestPos_CheckM_def] >>
  ONCE_REWRITE_TAC [CL_RunDeriv_def] >> rpt gen_tac >> rpt disch_tac >>
  rename1 `CL_nestPos_CheckM ops env ctx (SUC fuel) prog dep kb e st = CL_Except_ok (k,(nff,st'))` >>
  fs [Once CL_nestPos_CheckM_def] >>
  Cases_on `ops.whnf env dep e` >> fs [CL_Except_bind_simps] >>
  rename1 `ops.whnf env dep e = CL_Except_ok w` >>
  `CL_Expr_WScoped dep w` by metis_tac [] >>
  Cases_on `CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) w`
  >- (Cases_on `w` >> fs [CL_Except_bind_simps, ETA_AX]
      >~ [`ops.whnf env dep e = CL_Except_ok (CL_Expr_forallE a b)`] >-
       (Cases_on `CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) a` >>
        gvs [CL_Except_bind_simps, CL_Except_bind_ok, pairTheory.EXISTS_PROD, CL_Expr_WScoped_def] >>
        rename1 `CL_nestPos_CheckM ops env ctx fuel prog (dep + 1) (kb + 1)
          (CL_Expr_instantiate1 b (CL_Expr_fvar dep a) 0) st = CL_Except_ok (k,(nb,st'))` >>
        `CL_Expr_WScoped (dep + 1) (CL_Expr_instantiate1 b (CL_Expr_fvar dep a) 0)`
          by metis_tac [CL_Expr_WScoped_instantiate1] >>
        `CL_NestCtx_hiAt ctx (LENGTH prog) <= dep + 1` by decide_tac >>
        qpat_x_assum `CL_RunDeriv _ _ _ _` (mp_tac o REWRITE_RULE [CL_RunDeriv_def]) >>
        disch_then (qspecl_then [`prog`,`dep + 1`,`kb + 1`,
          `CL_Expr_instantiate1 b (CL_Expr_fvar dep a) 0`,`st`,`k`,`nb`,`st'`] mp_tac) >>
        simp [] >> strip_tac >> simp [] >> qexists_tac `ts` >> simp [] >>
        irule CL_PosD_pi >> metis_tac []) >>
      irule CL_nestPos_head_step >> metis_tac [])
  >- (gvs [] >> qexists_tac `[]` >> simp [CL_NodesIn_nil] >>
      irule CL_PosD_const >> metis_tac [])
QED
