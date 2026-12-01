Theory CL3_Verify_Inductives_PosDerivInv_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_CoreDefs CLT_Kernel_Name CLT_Kernel_Level CLT3_Kernel_Inductives_BlockInstall
  CLT_Kernel_ExprOps CLT3_Kernel_CheckerBase CLT_Verify_Shift CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2 CL3_Verify_Inductives_PosDerivFun_1
  CL3_Verify_Inductives_PosDerivFun_2 CL3_Verify_Inductives_PosDerivFun_3 CL3_Verify_Inductives_PositivityInv_1
  CL3_Verify_Inductives_PositivityInv_2 CL3_Verify_Inductives_PositivityInv_3
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_Inductives_PosDerivInv_1 CL3_Verify_Inductives_PosDerivInv_2
  CL3_Verify_Inductives_PosDerivInv_3 CL3_Verify_Inductives_PosDerivInv_4 CL3_Verify_Inductives_PosDerivInv_5
  CL3_Verify_Inductives_PosDerivInv_6 CL3_Verify_Inductives_PosDerivInv_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem pos8_mem_oEL[local]:
  !xs (x:'a). MEM x xs <=> ?i. oEL i xs = SOME x
Proof
  Induct >> simp[oEL_def] >> rpt gen_tac >> eq_tac
  >- (strip_tac >- (qexists_tac `0` >> simp[oEL_def]) >>
      qexists_tac `SUC i` >> simp[oEL_def]) >>
  strip_tac >> Cases_on `i` >> fs[oEL_def] >> metis_tac[]
QED

(* Lean: ConLeche.checkBlockPositivity_deriv  Verify_Inductives_PosDerivInv.lean:1062 *)
Theorem CL_checkBlockPositivity_deriv:
  !(ops:CL_CheckerOps_CheckM) (env1:CL_Env) (findQ:CL_Name -> CL_ConstantInfo option) (p:CL_BlockShape) (kinds:CL_NestFieldKind list list list) (nfs:CL_Expr list list) (pos:CL_NestState).
    (!(dep:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env1 dep e = CL_Except_ok w ==> CL_Expr_WScoped dep e ==> CL_Expr_WScoped dep w) ==>
    CL_PositivityRun ops env1 findQ p kinds nfs pos ==>
    (?(cvTa0:CL_ConstantVal) (fvsP:CL_Expr list) (rest:CL_Expr) (holes:CL_Expr list).
       CL_List_headQ (CL_BlockShape_formers p) = SOME cvTa0 /\
       CL_openPisAtFvars p.nP cvTa0.type 0 = SOME (fvsP, rest) /\
       CL_nestHoles (CL_BlockShape_nestCtx p fvsP findQ) = SOME holes /\
       (CL_NestCtxOk (CL_BlockShape_nestCtx p fvsP findQ) ==>
        (!(x:CL_Expr).
           MEM x fvsP ==> CL_Expr_WScoped (CL_NestCtx_hiAt (CL_BlockShape_nestCtx p fvsP findQ) 0) x) ==>
        (!(c:num) (cs:(CL_ConstantVal # num) list).
           oEL c (CL_BlockShape_memberCtors p) = SOME cs ==>
           (!(j:num) (ctor:CL_ConstantVal # num). oEL j cs = SOME ctor ==> ~CL_Expr_hasFvar (FST ctor).type)) ==>
        (!(c:num) (cs:(CL_ConstantVal # num) list).
           oEL c (CL_BlockShape_memberCtors p) = SOME cs ==>
           (!(ctor:CL_ConstantVal # num). MEM ctor cs ==> (FST ctor).levelParams = CL_BlockShape_lps p)) ==>
        (!(c:num) (cs:(CL_ConstantVal # num) list).
           oEL c (CL_BlockShape_memberCtors p) = SOME cs ==>
           (!(j:num) (ctor:CL_ConstantVal # num).
              oEL j cs = SOME ctor ==>
              (?(crest:CL_Expr) (ks:CL_NestFieldKind list) (ts:CL_PosTree list).
                 CL_nestCrest (CL_BlockShape_nestCtx p fvsP findQ).names
                   (MAP CL_Level_param (CL_BlockShape_lps p))
                   fvsP
                   holes
                   (FST ctor).type =
                   SOME crest /\
                 CL_MemberCtorD ops env1 (CL_BlockShape_nestCtx p fvsP findQ) (SND ctor) crest ks
                   (CL_List_getD (CL_List_getD nfs c []) j CL_instInhabitedExpr)
                   ts /\
                 CL_List_getD (CL_List_getD kinds c []) j [] = ks /\
                 CL_TreeRec ops env1 (CL_BlockShape_nestCtx p fvsP findQ) pos.ctorNfs ts))) /\
        CL_CtorsRecRoot ops env1 (CL_BlockShape_nestCtx p fvsP findQ) holes pos.ctorNfs
          (CL_BlockShape_memberCtors p) /\
        CL_DerivCache ops env1 (CL_BlockShape_nestCtx p fvsP findQ) pos))
Proof
  rpt gen_tac >> disch_tac >> disch_then (mp_tac o MATCH_MP CL_checkBlockPositivity_inv) >>
  strip_tac >> qpat_x_assum `kinds = _` SUBST_ALL_TAC >>
  qpat_x_assum `nfs = _` SUBST_ALL_TAC >>
  qexistsl_tac [`cvTa0`,`fvsP`,`rest`,`holes`] >> simp[] >>
  qabbrev_tac `ctx = CL_BlockShape_nestCtx p fvsP findQ` >>
  `ctx.params = fvsP /\ ctx.nP = p.nP /\ ctx.lps = CL_BlockShape_lps p` by
    simp[Abbr`ctx`, CL_BlockShape_nestCtx_def] >>
  rpt disch_tac >>
  `CL_NestRootOk ctx` by (irule CL_nestRootOk_of_open >> simp[] >> metis_tac[]) >>
  `!cs. MEM cs (CL_BlockShape_memberCtors p) ==> !x. MEM x cs ==> ~CL_Expr_hasFvar (FST x).type` by
    metis_tac[pos8_mem_oEL] >>
  qspecl_then [`ops`,`env1`,`ctx`] mp_tac CL_nestRoot_deriv >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `holes` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- simp[] >>
  disch_then (qspecl_then [`CL_BlockShape_memberCtors p`,
    `<| keys := []; active := []; ctorNfs := [] |>`, `outs`,`pos`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- simp[CL_derivCache_empty] >>
  disch_then (CONJUNCTS_THEN2 assume_tac (assume_tac o CONJUNCT2)) >>
  conj_tac >- (
    rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
    qpat_x_assum `!c cs. _ ==> ?os ts. _` (drule_then strip_assume_tac) >>
    qpat_x_assum `!j ctor. _ ==> ?oo. _` (drule_then strip_assume_tac) >>
    `(FST (ctor:CL_ConstantVal # num)).levelParams = CL_BlockShape_lps p` by
      metis_tac[pos8_mem_oEL] >>
    qspecl_then [`ctx`,`holes`,`FST (ctor:CL_ConstantVal # num)`] mp_tac CL_rootCrest_eq >>
    impl_tac >- simp[] >> disch_tac >>
    qpat_x_assum `CL_CtorOut _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
    simp[CL_CtorOut_def] >> strip_tac >>
    qexistsl_tac [`crest`,`ts'`] >>
    `CL_List_getD (CL_List_getD (MAP (\xs. MAP (\x. FST x) xs) outs) c []) j [] = FST oo` by
      (qspecl_then [`outs`,`\x. FST x`,`c`,`j`,`os`,`oo`] mp_tac CL_outs_getD >> simp[]) >>
    `CL_List_getD (CL_List_getD (MAP (\xs. MAP (\x. SND x) xs) outs) c []) j CL_instInhabitedExpr = SND oo` by
      (qspecl_then [`outs`,`\x. SND x`,`c`,`j`,`os`,`oo`] mp_tac CL_outs_getD >> simp[]) >>
    fs[CL_MemberCtorD_def] >>
    qexistsl_tac [`nds`,`cur`] >> fs[]) >>
  simp[CL_CtorsRecRoot_def] >> rpt gen_tac >> disch_tac >>
  qpat_x_assum `!c cs. _ ==> ?os ts. _` (drule_then strip_assume_tac) >>
  qpat_x_assum `CL_CtorsRec _ _ _ _ _ _ _ _ _ _ _` mp_tac >> simp[]
QED
