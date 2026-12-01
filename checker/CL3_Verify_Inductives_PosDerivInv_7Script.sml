Theory CL3_Verify_Inductives_PosDerivInv_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT3_Prelude CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env
  CLT_Kernel_ExprOps CLT3_Kernel_CheckerBase CLT_Verify_Shift CLT_Kernel_Basis_Names CLT3_Kernel_ExprOps
  CLT_Kernel_CoreDefs CL_Verify_Denote_IndFrame_1 CLT_Kernel_Level CL3_Verify_Inductives_PosDerivFun_1
  CL3_Verify_Inductives_PosDerivFun_2 CL3_Verify_Inductives_PosDerivFun_3 CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2 CL3_Verify_Inductives_PosNodes_1
  CL3_Verify_Inductives_HoleImg_1 CL3_Verify_Inductives_PositivityInv_1 CL3_Verify_Inductives_PositivityInv_2
  CL3_Verify_Inductives_PositivityInv_3 CL3_Verify_Inductives_PosDerivInv_1 CL3_Verify_Inductives_PosDerivInv_2
  CL3_Verify_Inductives_PosDerivInv_3 CL3_Verify_Inductives_PosDerivInv_4 CL3_Verify_Inductives_PosDerivInv_5
  CL3_Verify_Inductives_PosDerivInv_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem CL_root_oEL_cons[local]:
  (!h t. oEL 0 (h::t) = SOME h) /\
  (!c h t. oEL (SUC c) (h::t) = oEL c t)
Proof
  simp [oEL_def]
QED

(* Lean: ConLeche.nestRoot_deriv  Verify_Inductives_PosDerivInv.lean:870 *)
Theorem CL_nestRoot_deriv:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx).
    CL_NestCtxOk ctx ==>
    CL_NestRootOk ctx ==>
    (!(dep:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env dep e = CL_Except_ok w ==> CL_Expr_WScoped dep e ==> CL_Expr_WScoped dep w) ==>
    (!(holes:CL_Expr list).
       CL_nestHoles ctx = SOME holes ==>
       (!(x:CL_Expr). MEM x ctx.params ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0) x) ==>
       (!(css:(CL_ConstantVal # num) list list) (st:CL_NestState) (outs:(CL_NestFieldKind list # CL_Expr) list list) (st':CL_NestState).
          CL_nestRoot_CheckM ops env ctx holes css st = CL_Except_ok (outs, st') ==>
          (!(cs:(CL_ConstantVal # num) list).
             MEM cs css ==> (!(x:CL_ConstantVal # num). MEM x cs ==> ~CL_Expr_hasFvar (FST x).type)) ==>
          CL_DerivCache ops env ctx st ==>
          CL_DerivCache ops env ctx st' /\
          (?(l:CL_NestCtorNf list). st'.ctorNfs = st.ctorNfs ++ l) /\
          (!(c:num) (cs:(CL_ConstantVal # num) list).
             oEL c css = SOME cs ==>
             (?(os:(CL_NestFieldKind list # CL_Expr) list) (ts:CL_PosTree list).
                oEL c outs = SOME os /\
                CL_PosD ops env ctx
                  (CL_PosJ_ctors [] (CL_NestCtx_hiAt ctx 0) (MAP CL_Level_param ctx.lps) ctx.params ctx.names
                     holes
                     cs)
                  ts /\
                CL_TreeRec ops env ctx st'.ctorNfs ts /\
                CL_CtorsRec ops env ctx st'.ctorNfs [] (CL_NestCtx_hiAt ctx 0) (MAP CL_Level_param ctx.lps)
                  ctx.params
                  ctx.names
                  holes
                  cs /\
                (!(j:num) (ctor:CL_ConstantVal # num).
                   oEL j cs = SOME ctor ==>
                   (?(oo:CL_NestFieldKind list # CL_Expr).
                      oEL j os = SOME oo /\
                      CL_CtorOut ops env ctx st'.ctorNfs [] (CL_NestCtx_hiAt ctx 0)
                        (MAP CL_Level_param ctx.lps)
                        ctx.params
                        ctx.names
                        holes
                        ctor
                        oo))))))
Proof
  rpt gen_tac >> ntac 3 disch_tac >> gen_tac >> ntac 2 disch_tac >>
  `!x. MEM x ctx.params ==> CL_Expr_WScoped ctx.nP x` by
    (fs [CL_NestRootOk_def] >> metis_tac [CONJUNCT1 CL_Expr_WScoped_def]) >>
  `!x. MEM x holes ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0) x` by
    (rpt strip_tac >> drule CL_nestHoles_ok >> simp [] >> metis_tac []) >>
  `LENGTH ctx.names <= LENGTH holes` by metis_tac [CL_nestHoles_length, LESS_EQ_REFL] >>
  `!x. CL_RunDeriv ops env ctx (CL_nestPos_CheckM ops env ctx (CL_whnfWalkFuel x))` by
    (metis_tac [CL_nestPos_deriv]) >>
  (mp_tac (Q.SPECL [`ops`,`env`,`ctx`,
         `\x. CL_nestPos_CheckM ops env ctx (CL_whnfWalkFuel x)`] CL_nestCtors_deriv) >>
   impl_tac >- simp [] >>
   disch_then (mp_tac o Q.SPECL [`[]`,`CL_NestCtx_hiAt ctx 0`,
         `MAP CL_Level_param (ctx:CL_NestCtx).lps`,`(ctx:CL_NestCtx).params`,`(ctx:CL_NestCtx).names`,`holes`]) >>
   simp [CL_ProgScoped_def,oEL_def] >> disch_tac) >>
  Induct_on `css` >-
    (simp [Once CL_nestRoot_CheckM_def, oEL_def] >> metis_tac [APPEND_NIL]) >>
  rpt gen_tac >> rename1 `CL_nestRoot_CheckM _ _ _ _ (cs0 :: css) st = CL_Except_ok (outs,st2)` >>
  simp [Once CL_nestRoot_CheckM_def, Once CL_Except_bind_ok, pairTheory.EXISTS_PROD] >>
  strip_tac >>
  qpat_x_assum `CL_Except_bind _ _ = CL_Except_ok _` mp_tac >>
  simp [Once CL_Except_bind_ok, pairTheory.EXISTS_PROD] >> strip_tac >>
  gvs [] >> rpt disch_tac >>
  qmatch_asmsub_rename_tac `CL_nestRoot_CheckM ops env ctx holes css st1 = CL_Except_ok (os2,st2)` >>
  qmatch_asmsub_rename_tac `CL_nestCtors_CheckM _ _ _ _ _ _ _ _ _ _ _ st = CL_Except_ok (oo,st1)` >>
  `!x. MEM x cs0 ==> ~CL_Expr_hasFvar (FST x).type` by metis_tac [MEM] >>
  `!cs. MEM cs css ==> !x. MEM x cs ==> ~CL_Expr_hasFvar (FST x).type` by metis_tac [MEM] >>
  qpat_x_assum `!cs st os st'. _` (qspecl_then [`cs0`,`st`,`oo`,`st1`] mp_tac) >>
  simp [] >> strip_tac >>
  qpat_x_assum `!st outs st'. _` (qspecl_then [`st1`,`os2`,`st2`] mp_tac) >>
  impl_tac >- simp [] >> impl_tac >- (first_assum ACCEPT_TAC) >>
  impl_tac >- simp [] >> strip_tac >>
  qpat_x_assum `CL_NodesIn _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_NodesIn_def]) >>
  `!e. MEM e (st1:CL_NestState).ctorNfs ==> MEM e (st2:CL_NestState).ctorNfs` by simp [MEM_APPEND] >>
  conj_tac >- (first_assum ACCEPT_TAC) >>
  conj_tac >- (qexists_tac `newC ++ l` >> simp [APPEND_ASSOC]) >>
  Cases >-
    (PURE_REWRITE_TAC [CL_root_oEL_cons, SOME_11] >> gen_tac >>
     disch_then (SUBST_ALL_TAC o SYM) >> qexistsl_tac [`oo`,`ts`] >>
     conj_tac >- REFL_TAC >> conj_tac >- (first_assum ACCEPT_TAC) >>
     conj_tac >- metis_tac [CL_TreeRec_mono] >>
     conj_tac >- metis_tac [CL_CtorsRec_mono] >>
     rpt gen_tac >> strip_tac >>
     qpat_x_assum `!j ctor. oEL j cs0 = SOME ctor ==> _` (drule_then strip_assume_tac) >>
     qmatch_asmsub_rename_tac `oEL j oo = SOME out` >>
     qexistsl_tac [`FST out`,`SND out`] >> PURE_REWRITE_TAC [pairTheory.PAIR] >>
     metis_tac [CL_CtorOut_mono]) >>
  PURE_REWRITE_TAC [CL_root_oEL_cons] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!c cs. oEL c css = SOME cs ==> _`
    (fn th => drule_then mp_tac th) >> simp [pairTheory.EXISTS_PROD]
QED

(* Lean: ConLeche.SeedOk  Verify_Inductives_PosDerivInv.lean:946 *)
Definition CL_SeedOk_def:
  (CL_SeedOk : CL_NestCtx -> CL_NestKey # num -> bool) (ctx:CL_NestCtx) (s:CL_NestKey # num) <=>
    ~MEM (FST s).cname ctx.names /\
    (FST s).cname <> CL_quotName /\
    (?(L:(CL_ConstantVal # num) list). CL_nestContainer ctx (FST s).cname = SOME (SND s, L)) /\
    LENGTH (FST s).ds = SND s /\
    (!(x:CL_Expr). MEM x (FST s).ds ==> CL_SeedLeaves ctx x /\ CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0) x) /\
    (!(x:CL_Expr). MEM x (FST s).ds ==> CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx 0)
End

Theorem CL_nestSeed_head_mem[local]:
  !grp n ty. CL_List_headQ grp = SOME (n,ty) ==>
    MEM n (MAP (\(x:CL_Name # CL_Expr). FST x) grp)
Proof
  Cases >> simp [CL_List_headQ_def] >> metis_tac [FST]
QED

Theorem CL_nestSeed_step[local]:
  !ops env ctx key nPc st st1 nI cty k fuel.
    CL_NestCtxOk ctx ==>
    CL_NestRootOk ctx ==>
    (!dep e w. ops.whnf env dep e = CL_Except_ok w ==>
      CL_Expr_WScoped dep e ==> CL_Expr_WScoped dep w) ==>
    CL_SeedOk ctx (key,nPc) ==>
    CL_nestInstType_CheckM ctx ops env (CL_NestCtx_hiAt ctx 0) key = CL_Except_ok (nI,cty) ==>
    CL_nestContKey_CheckM ctx ops env (CL_nestPos_CheckM ops env ctx fuel)
      [] 0 key.cname key.lvls key.ds nPc cty st = CL_Except_ok (k,st1) ==>
    CL_DerivCache ops env ctx st ==>
    CL_DerivCache ops env ctx st1 /\
    ?grp ts. CL_PosD ops env ctx (CL_PosJ_seed key) [CL_PosTree_node [] [] key grp ts] /\
      MEM key.cname (MAP (\(x:CL_Name # CL_Expr). FST x) grp) /\
      CL_NodesIn ops env ctx st st1 [CL_PosTree_node [] [] key grp ts]
Proof
  rpt gen_tac >> Cases_on `key` >>
  rename1 `CL_NestKey n us ds` >>
  simp [CL_SeedOk_def] >> rpt (gen_tac ORELSE DISCH_THEN STRIP_ASSUME_TAC) >>
  `(<|cname := n; lvls := us; ds := ds|> : CL_NestKey) = CL_NestKey n us ds` by
    simp [CL_NestKey_component_equality] >>
  `CL_RunDeriv ops env ctx (CL_nestPos_CheckM ops env ctx fuel)` by
    (metis_tac [CL_nestPos_deriv]) >>
  `!x. MEM x ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0) x` by metis_tac [] >>
  `!x. MEM x ds ==> CL_SeedLeaves ctx x` by metis_tac [] >>
  (mp_tac (Q.SPECL [`ops`,`env`,`ctx`,`CL_nestPos_CheckM ops env ctx fuel`] CL_nestContKey_deriv) >>
   impl_tac >- simp [] >> impl_tac >- (metis_tac []) >> impl_tac >- simp [] >>
   disch_then (qspec_then `[]` mp_tac) >>
   impl_tac >- simp [CL_ProgScoped_def,oEL_def] >>
   disch_then (qspecl_then [`0`,`n`,`us`] mp_tac) >>
   impl_tac >- simp [] >> impl_tac >- simp [] >>
   disch_then (qspec_then `ds` mp_tac) >>
   impl_tac >- simp [] >>
   disch_then (qspec_then `nPc` mp_tac) >>
   impl_tac >- simp [] >> impl_tac >- metis_tac [] >>
   disch_then (qspecl_then [`nI`,`cty`] mp_tac) >>
   impl_tac >- simp [] >>
   disch_then (qspecl_then [`st`,`k`,`st1`] mp_tac) >>
   simp [] >> strip_tac) >>
  `MEM n (MAP (\(x:CL_Name # CL_Expr). FST x) grp)` by
    (first_assum ACCEPT_TAC ORELSE metis_tac [CL_nestSeed_head_mem]) >>
  qexistsl_tac [`grp`,`ts`] >> simp [] >>
  qpat_x_assum `_ = CL_NestKey n us ds` (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
  irule CL_PosD_seed >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  simp [] >> TRY (qexists_tac `L` >> simp [])
QED

(* Lean: ConLeche.nestSeeds_deriv  Verify_Inductives_PosDerivInv.lean:956 *)
Theorem CL_nestSeeds_deriv:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx).
    CL_NestCtxOk ctx ==>
    CL_NestRootOk ctx ==>
    (!(dep:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env dep e = CL_Except_ok w ==> CL_Expr_WScoped dep e ==> CL_Expr_WScoped dep w) ==>
    (!(ks:(CL_NestKey # num) list) (st:CL_NestState) (st':CL_NestState).
       CL_nestSeeds_CheckM ops env ctx ks st = CL_Except_ok st' ==>
       (!(s:CL_NestKey # num). MEM s ks ==> CL_SeedOk ctx s) ==>
       CL_DerivCache ops env ctx st ==>
       CL_DerivCache ops env ctx st' /\
       (!(s:CL_NestKey # num).
          MEM s ks ==>
          (?(grp:(CL_Name # CL_Expr) list) (ts:CL_PosTree list).
             CL_PosD ops env ctx (CL_PosJ_seed (FST s)) [CL_PosTree_node [] [] (FST s) grp ts] /\
             MEM (FST s).cname (MAP (\(x:CL_Name # CL_Expr). FST x) grp) /\
             CL_TreeRec ops env ctx st'.ctorNfs [CL_PosTree_node [] [] (FST s) grp ts])) /\
       (?(l:CL_NestCtorNf list). st'.ctorNfs = st.ctorNfs ++ l))
Proof
  rpt gen_tac >> ntac 3 disch_tac >> Induct_on `ks` >-
    (simp [Once CL_nestSeeds_CheckM_def] >> metis_tac [APPEND_NIL]) >>
  gen_tac >> rename1 `CL_nestSeeds_CheckM _ _ _ (arg :: ks) _ = _` >>
  Cases_on `arg` >> rpt gen_tac >>
  rename1 `CL_nestSeeds_CheckM _ _ _ ((key,nPc) :: ks) st = CL_Except_ok st2` >>
  simp [Once CL_nestSeeds_CheckM_def, Once CL_Except_bind_ok, pairTheory.EXISTS_PROD] >>
  strip_tac >>
  qpat_x_assum `CL_Except_bind _ _ = CL_Except_ok _` mp_tac >>
  simp [Once CL_Except_bind_ok, pairTheory.EXISTS_PROD] >> strip_tac >>
  rpt disch_tac >>
  qmatch_asmsub_rename_tac `CL_nestInstType_CheckM ctx ops env _ key = CL_Except_ok (nI,cty)` >>
  qmatch_asmsub_rename_tac `CL_nestContKey_CheckM ctx ops env _ [] 0 _ _ _ nPc cty st = CL_Except_ok (k,st1)` >>
  `!s. MEM s ks ==> CL_SeedOk ctx s` by metis_tac [MEM] >>
  (mp_tac (Q.SPECL [`ops`,`env`,`ctx`,`key`,`nPc`,`st`,`st1`,`nI`,`cty`,`k`,
       `FOLDL (\a d. MAX a (CL_whnfWalkFuel d)) CL_fuelSlack (key:CL_NestKey).ds`] CL_nestSeed_step) >>
   simp [] >> impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac) >>
  qpat_x_assum `!st st'. _` (qspecl_then [`st1`,`st2`] mp_tac) >>
  impl_tac >- simp [] >> impl_tac >- (first_assum ACCEPT_TAC) >>
  impl_tac >- simp [] >> strip_tac >>
  qpat_x_assum `CL_NodesIn _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_NodesIn_def]) >>
  `!e. MEM e (st1:CL_NestState).ctorNfs ==> MEM e (st2:CL_NestState).ctorNfs` by simp [MEM_APPEND] >>
  conj_tac >- (first_assum ACCEPT_TAC) >> conj_tac >-
    (gen_tac >> strip_tac >-
      (qpat_x_assum `s = (key,nPc)` SUBST_ALL_TAC >> PURE_REWRITE_TAC [FST] >>
       qexistsl_tac [`grp`,`ts`] >> rpt conj_tac >>
       TRY (first_assum ACCEPT_TAC) >> metis_tac [CL_TreeRec_mono]) >>
     metis_tac []) >>
  qexists_tac `newC ++ l` >> simp [APPEND_ASSOC]
QED

(* Lean: ConLeche.nestRootOk_of_open  Verify_Inductives_PosDerivInv.lean:1011 *)
Theorem CL_nestRootOk_of_open:
  !(ctx:CL_NestCtx) (TT:CL_Expr) (rest:CL_Expr).
    CL_openPisAtFvars ctx.nP TT 0 = SOME (ctx.params, rest) ==> CL_NestRootOk ctx
Proof
  rpt strip_tac >>
  drule CL_Verify_openPisAtFvars_length >> strip_tac >>
  drule CL_openPisAtFvars_index >> strip_tac >>
  simp [CL_NestRootOk_def, MEM_EL] >> rpt strip_tac >>
  qexists_tac `n` >>
  first_x_assum (qspecl_then [`n`,`x`] mp_tac) >>
  gvs [oEL_EQ_EL] >> metis_tac []
QED

(* Lean: ConLeche.CtorsRecRoot  Verify_Inductives_PosDerivInv.lean:1023 *)
Definition CL_CtorsRecRoot_def:
  (CL_CtorsRecRoot : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> CL_Expr list -> CL_NestCtorNf list -> (CL_ConstantVal # num) list list -> bool)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (holes:CL_Expr list)
    (tbl:CL_NestCtorNf list)
    (css:(CL_ConstantVal # num) list list) <=>
    !(c:num) (cs:(CL_ConstantVal # num) list).
      oEL c css = SOME cs ==>
      CL_CtorsRec ops env ctx tbl [] (CL_NestCtx_hiAt ctx 0) (MAP CL_Level_param ctx.lps) ctx.params
        ctx.names
        holes
        cs
End

(* Lean: ConLeche.params_readback  Verify_Inductives_PosDerivInv.lean:1029 *)
Theorem CL_params_readback:
  !(ctx:CL_NestCtx).
    CL_NestRootOk ctx ==>
    (!(prog:CL_NestHole list).
       MAP (\(x:CL_Expr). CL_Expr_replaceFVars (CL_nestHoleImg ctx prog) x) ctx.params = ctx.params)
Proof
  rw [CL_NestRootOk_def] >>
  `MAP (\x:CL_Expr. CL_Expr_replaceFVars (CL_nestHoleImg ctx prog) x) ctx.params =
   MAP (\x:CL_Expr. x) ctx.params` suffices_by simp [] >>
  irule MAP_CONG >> simp [] >> rpt strip_tac >>
  first_x_assum drule >> strip_tac >>
  gvs [CL_Expr_replaceFVars_def, CL_Option_getD_def, CL_nestHoleImg_lt_nP]
QED

(* Lean: ConLeche.rootEntry_mem  Verify_Inductives_PosDerivInv.lean:1039 *)
Theorem CL_rootEntry_mem:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (holes:CL_Expr list) (tbl:CL_NestCtorNf list) (css:(CL_ConstantVal # num) list list).
    CL_NestRootOk ctx ==>
    CL_CtorsRecRoot ops env ctx holes tbl css ==>
    (!(c:num) (cs:(CL_ConstantVal # num) list).
       oEL c css = SOME cs ==>
       (!(ctor:CL_ConstantVal # num).
          MEM ctor cs ==>
          (FST ctor).levelParams = ctx.lps ==>
          (!(crest:CL_Expr).
             CL_nestCrest ctx.names (MAP CL_Level_param ctx.lps) ctx.params holes (FST ctor).type =
               SOME crest ==>
             (!(ks:CL_NestFieldKind list) (tyN:CL_Expr) (ts:CL_PosTree list).
                CL_MemberCtorD ops env ctx (SND ctor) crest ks tyN ts ==>
                MEM
                  (<| ctor := (FST ctor).name ; lvls := MAP CL_Level_param ctx.lps ; ds := ctx.params ; ty := CL_Expr_replaceFVars (CL_nestHoleImg ctx []) tyN |> : CL_NestCtorNf)
                  tbl))))
Proof
  rw [CL_CtorsRecRoot_def, CL_MemberCtorD_def] >>
  `CL_nestCrest ctx.names (MAP CL_Level_param ctx.lps) ctx.params holes
       (CL_Expr_instantiateLevelParams (FST ctor).levelParams (MAP CL_Level_param ctx.lps) (FST ctor).type) = SOME crest`
    by metis_tac [CL_rootCrest_eq] >>
  qpat_x_assum `!c cs. _` drule >>
  REWRITE_TAC [CL_CtorsRec_def] >>
  disch_then (qspec_then `ctor` mp_tac) >> impl_tac >- simp [] >>
  disch_then (qspecl_then [`crest`,`ks`,`nds`,`cur`,`ts`] mp_tac) >>
  simp [CL_nestCtorNf_def, CL_params_readback]
QED
