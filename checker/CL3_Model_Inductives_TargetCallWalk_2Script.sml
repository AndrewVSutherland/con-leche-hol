Theory CL3_Model_Inductives_TargetCallWalk_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT3_Kernel_Error CLT_Kernel_Expr CL_Verify_Shift_1 CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_ExprOps CL_Verify_InferLemmas_1 CLT_Kernel_Env CLT3_Kernel_ExprOps CLT_Verify_Shift
  CLT3_Kernel_CheckerBase CL_Verify_Subst_1 CL3_Model_Inductives_NestPosOut_1 CL3_Verify_SubstFvars_1
  CL3_Verify_SubstFvars_2 CL3_Verify_SubstFvars_3 CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Subst_1
  CL3_Verify_Subst_2 CL3_Verify_Subst_3 CL3_Verify_Subst_4 CL3_Verify_Subst_5 CL3_Verify_Subst_6
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Verify_Inductives_HoleImg_1 CL3_Model_Inductives_PosFieldLeaf_1 CL3_Model_Inductives_PosFieldLeaf_2
  CL3_Model_Inductives_PosFieldLeaf_3 CL3_Verify_Inductives_NestCallSyn_1 CL3_Verify_Inductives_NestCallSyn_2
  CL3_Model_Inductives_TargetNodeRead_1 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2
  CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6
  CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10
  CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14
  CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18
  CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20 CL3_Kernel_Inductives_RecCheck_1
  CL3_Verify_Inductives_PosNodes_1 CL3_Model_Inductives_TargetRecRead_1 CL3_Model_Inductives_TargetRecRead_2
  CL3_Model_Inductives_TargetRecRead_3 CL3_Verify_Inductives_NestNfScope_1 CL3_Verify_Inductives_NestNfScope_2
  CL3_Verify_Inductives_NestNfScope_3 CL3_Verify_Inductives_NestNfScope_4 CL3_Model_Inductives_TargetCallRead_1
  CL3_Model_Inductives_TargetCallTie_1 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Kernel_Inductives_FieldTele_1 CL3_Kernel_Inductives_FieldTele_2
  CL3_Kernel_Inductives_FieldTele_3 CL3_Model_Inductives_TargetCallWalk_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem callWalk_oEL_MEM[local]:
  !i xs x. oEL i xs = SOME x ==> MEM x xs
Proof
  simp [oEL_THM, MEM_EL] >> rpt strip_tac >> qexists_tac `i` >> simp []
QED

Theorem callWalk_MEM_oEL[local]:
  !xs x. MEM x xs ==> ?i. oEL i xs = SOME x
Proof
  simp [MEM_EL, oEL_THM] >> metis_tac []
QED

Theorem callWalk_AppNotPi[local]:
  !f xs. (!a b. f <> CL_Expr_forallE a b) ==>
    CL_Model_NotPi (CL_Expr_mkAppN f xs)
Proof
  metis_tac [CL_Model_notPi_mkAppN, CL_Model_NotPi_def]
QED

Theorem callWalk_head_NotPi[local]:
  !w. (!a b. CL_Expr_getAppFn w <> CL_Expr_forallE a b) ==> CL_Model_NotPi w
Proof
  rpt strip_tac >> ONCE_REWRITE_TAC [GSYM CL_Expr_mkAppN_getApp] >>
  irule callWalk_AppNotPi >> simp []
QED

Theorem callWalk_argSlices[local]:
  !xs pre ws (f:CL_Expr -> CL_Expr).
    (!q x y. oEL q xs = SOME x ==> oEL q (pre ++ MAP f ws) = SOME y ==>
             CL_Expr_ErasedEq x y) ==>
    (!q x y. oEL q xs = SOME x ==> oEL q pre = SOME y ==> CL_Expr_ErasedEq x y) /\
    (!q x y. oEL (LENGTH pre + q) xs = SOME x ==> oEL q ws = SOME y ==>
             CL_Expr_ErasedEq x (f y))
Proof
  rpt gen_tac >> disch_tac >> conj_tac >> rpt strip_tac
  >- (`oEL q (pre ++ MAP f ws) = SOME y` by
        (fs [oEL_EQ_EL, EL_APPEND_EQN] >> decide_tac) >>
      metis_tac [])
  >- (`oEL (LENGTH pre + q) (pre ++ MAP f ws) = SOME (f y)` by
        (fs [oEL_EQ_EL, EL_APPEND_EQN, EL_MAP, ADD_SUB2] >> decide_tac) >>
      metis_tac [])
QED

(* Lean: ConLeche.Model.callWalkSyn  Model_Inductives_TargetCallWalk.lean:220 *)
Theorem CL_Model_callWalkSyn:
  !(ops:CL_CheckerOps_CheckM) (envW:CL_Env).
    (!(d:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf envW d e = CL_Except_ok w ==>
       CL_Expr_looseBVarsBounded 0 e ==>
       CL_Expr_looseBVarsBounded 0 w) ==>
    (!(ctx:CL_NestCtx) (prog:CL_NestHole list).
       (!(x:CL_Expr). MEM x ctx.params ==> CL_ScB ctx.nP x) ==>
       CL_ProgScB ctx prog ==>
       (!(nds:CL_Expr list) (cur:CL_Expr).
          (!(l:num) (p:CL_Expr).
             oEL l nds = SOME p ==>
             CL_Expr_looseBVarsBounded 0 p /\ CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH prog) + l) p) ==>
          CL_Expr_looseBVarsBounded 0 cur ==>
          (!(rP:num) (fvsF:CL_Expr list).
             (!(l:num). l < LENGTH fvsF ==> (?(ty:CL_Expr). oEL l fvsF = SOME (CL_Expr_fvar (rP + l) ty))) ==>
             LENGTH fvsF = LENGTH nds ==>
             (!(i:num).
                i < LENGTH nds ==>
                (!(nd:CL_Expr).
                   oEL i nds = SOME nd ==>
                   (!(e:CL_Expr) (k:CL_NestFieldKind) (tsi:CL_PosTree list).
                      CL_PosD ops envW ctx
                        (CL_PosJ_field prog (CL_NestCtx_hiAt ctx (LENGTH prog) + i) 0 e k nd)
                        tsi ==>
                      CL_Expr_looseBVarsBounded 0 e ==>
                      (!(tele:CL_Expr list) (majDom:CL_Expr).
                         OPTION_MAP CL_Expr_eraseFVarTys
                           (oEL i
                              (CL_Option_getD
                                 (CL_targetPiDomsWith fvsF
                                    (CL_Expr_replaceFVars (CL_nestHoleImg ctx prog)
                                       (CL_closeTelescope nds (CL_NestCtx_hiAt ctx (LENGTH prog)) cur)))
                                 [])) =
                           SOME (CL_Expr_eraseFVarTys (CL_Expr_mkPisOf tele majDom)) ==>
                         (!(II:CL_Name) (us:CL_Level list) (P:CL_Expr list) (idxR:CL_Expr list).
                            CL_Expr_instantiateList majDom
                              (CL_Model_locOpen (rP + LENGTH fvsF) (LENGTH tele))
                              0 =
                              CL_Expr_mkAppN (CL_Expr_const II us) (P ++ idxR) ==>
                            CL_Expr_nestOcc ctx.names 0 0 (CL_Expr_mkAppN (CL_Expr_const II us) P) ==>
                            (?(teleW:CL_Expr list) (leafC:CL_Expr) (w:CL_Expr) (pre:CL_Expr list).
                               nd = CL_Expr_mkPisOf teleW leafC /\
                               LENGTH tele = LENGTH teleW /\
                               (!(l:num) (p:CL_Expr) (p':CL_Expr).
                                  oEL l tele = SOME p ==>
                                  oEL l teleW = SOME p' ==>
                                  CL_Expr_ErasedEq p
                                    (CL_Expr_substFvars (CL_NestCtx_hiAt ctx (LENGTH prog) + i)
                                       (rP + LENGTH fvsF)
                                       (CL_Model_callSubst ctx prog fvsF)
                                       p')) /\
                               (!(p:CL_Expr).
                                  MEM p teleW ==>
                                  ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) p /\
                                  CL_Expr_fvarsBelow (CL_NestCtx_hiAt ctx (LENGTH prog) + i) p) /\
                               (!(os:CL_Expr list).
                                  CL_Model_LocList (CL_NestCtx_hiAt ctx (LENGTH prog) + i) (LENGTH teleW) os ==>
                                  CL_Expr_ErasedEq (CL_Expr_instantiateList leafC os 0) w) /\
                               CL_Expr_fvarsBelow (CL_NestCtx_hiAt ctx (LENGTH prog) + i + LENGTH teleW) w /\
                               LENGTH pre + LENGTH (CL_Expr_getAppArgs w) = LENGTH P + LENGTH idxR /\
                               (!(q:num) (xM:CL_Expr) (xP:CL_Expr).
                                  oEL q (P ++ idxR) = SOME xM ==>
                                  oEL q pre = SOME xP ==>
                                  CL_Expr_ErasedEq xM xP) /\
                               (!(q:num) (xM:CL_Expr) (xW:CL_Expr).
                                  oEL (LENGTH pre + q) (P ++ idxR) = SOME xM ==>
                                  oEL q (CL_Expr_getAppArgs w) = SOME xW ==>
                                  CL_Expr_ErasedEq xM
                                    (CL_Expr_substFvars (CL_NestCtx_hiAt ctx (LENGTH prog) + i)
                                       (rP + LENGTH fvsF)
                                       (CL_Model_callSubst ctx prog fvsF)
                                       xW)) /\
                               ((?(t:num) (ty:CL_Expr).
                                   t < LENGTH ctx.names /\
                                   CL_Expr_getAppFn w = CL_Expr_fvar (ctx.nP + t) ty /\
                                   II = CL_List_getD ctx.names t CL_Name_anonymous /\
                                   us = MAP CL_Level_param ctx.lps /\
                                   LENGTH (CL_Expr_getAppArgs w) = CL_List_getD ctx.nIdxs t 0 /\
                                   pre = ctx.params /\
                                   (!(y:CL_Expr).
                                      MEM y (CL_Expr_getAppArgs w) ==>
                                      ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog))
                                         y)) \/
                                (?(v:num) (ty:CL_Expr) (h:CL_NestHole).
                                   CL_NestCtx_hiAt ctx 0 <= v /\
                                   v < CL_NestCtx_hiAt ctx (LENGTH prog) /\
                                   CL_Expr_getAppFn w = CL_Expr_fvar v ty /\
                                   oEL (v - CL_NestCtx_hiAt ctx 0) (REVERSE prog) = SOME h /\
                                   II = h.key.cname /\
                                   us = h.key.lvls /\
                                   pre =
                                     MAP
                                       (\(x:CL_Expr).
                                          CL_Expr_replaceFVars
                                            (CL_nestHoleImg ctx
                                               (DROP (LENGTH prog - (v - CL_NestCtx_hiAt ctx 0)) prog))
                                            x)
                                       h.key.ds /\
                                   (!(y:CL_Expr).
                                      MEM y (CL_Expr_getAppArgs w) ==>
                                      ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog))
                                         y) /\
                                   LENGTH (CL_Expr_getAppArgs w) = h.nIdx) \/
                                (?(u:CL_PosTree) (nPc:num) (L:(CL_ConstantVal # num) list).
                                   pre = [] /\
                                   MEM u tsi /\
                                   CL_PosTree_occ u = prog /\
                                   CL_Expr_getAppFn w = CL_Expr_const II us /\
                                   CL_nestContainer ctx II = SOME (nPc, L) /\
                                   nPc <= LENGTH (CL_Expr_getAppArgs w) /\
                                   CL_PosTree_key u =
                                     (<| cname := II ; lvls := us ; ds := TAKE nPc (CL_Expr_getAppArgs w) |> : CL_NestKey) /\
                                   (!(y:CL_Expr).
                                      MEM y (DROP nPc (CL_Expr_getAppArgs w)) ==>
                                      ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog))
                                         y) /\
                                   (?(nI:num) (cty:CL_Expr).
                                      LENGTH (CL_Expr_getAppArgs w) = nPc + nI /\
                                      CL_nestInstType_CheckM ctx ops envW
                                        (CL_NestCtx_hiAt ctx (LENGTH prog))
                                        (<| cname := II ; lvls := us ; ds := TAKE nPc (CL_Expr_getAppArgs w) |> : CL_NestKey) =
                                        CL_Except_ok (nI, cty)))))))))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `!v r. CL_nestHoleImg ctx prog v = SOME r ==> CL_Expr_looseBVarsBounded 0 r` by
    (qspecl_then [`ctx`] mp_tac CL_nestHoleImg_scb >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `prog` mp_tac) >>
     simp [CL_ScB_def] >> metis_tac []) >>
  `i <= LENGTH fvsF` by decide_tac >>
  `!v. v < CL_NestCtx_hiAt ctx (LENGTH prog) + i ==>
       CL_Expr_looseBVarsBounded 0 (CL_Model_callSubst ctx prog fvsF v)` by
    (rpt strip_tac >> rw [CL_Model_callSubst_def, CL_Expr_looseBVarsBounded_def]
     >- (`?r. CL_nestHoleImg ctx prog v = SOME r` by
           (irule CL_nestHoleImg_hole >> decide_tac) >>
         fs [CL_Option_getD_def] >> metis_tac []) >>
     `v - CL_NestCtx_hiAt ctx (LENGTH prog) < LENGTH fvsF` by decide_tac >>
     qpat_x_assum `!l. l < LENGTH fvsF ==> _`
       (qspec_then `v - CL_NestCtx_hiAt ctx (LENGTH prog)` mp_tac) >>
     simp [] >> strip_tac >>
     simp [CL_Option_getD_def, CL_Expr_looseBVarsBounded_def]) >>
  `!x. MEM x fvsF ==> ?j ty. x = CL_Expr_fvar j ty` by
    metis_tac [CL_Model_fvars_of_locList] >>
  `CL_Expr_fvarsBelow (CL_NestCtx_hiAt ctx (LENGTH prog) + i) nd` by
    metis_tac [CL_Expr_WScoped_fvarsBelow] >>
  (* Read back the recorded domain at field i. *)
  `CL_Expr_ErasedEq
     (CL_Expr_replaceFVars
        (CL_extendF (CL_nestHoleImg ctx prog) (CL_NestCtx_hiAt ctx (LENGTH prog)) (TAKE i fvsF)) nd)
     (CL_Expr_mkPisOf tele majDom)` by
    (Cases_on `CL_targetPiDomsWith fvsF
         (CL_Expr_replaceFVars (CL_nestHoleImg ctx prog)
           (CL_closeTelescope nds (CL_NestCtx_hiAt ctx (LENGTH prog)) cur))`
     >- fs [CL_Option_getD_def, oEL_THM] >>
     Cases_on `oEL i x` >> fs [CL_Option_getD_def] >>
     `!v. CL_NestCtx_hiAt ctx (LENGTH prog) <= v ==> CL_nestHoleImg ctx prog v = NONE` by
       simp [CL_nestHoleImg_ge] >>
     `!y. MEM y fvsF ==> CL_Expr_looseBVarsBounded 0 y` by
       metis_tac [CL_Expr_looseBVarsBounded_def] >>
     `!p. MEM p nds ==> CL_Expr_looseBVarsBounded 0 p` by
       metis_tac [callWalk_MEM_oEL] >>
     qspecl_then [`nds`, `CL_NestCtx_hiAt ctx (LENGTH prog)`, `cur`,
        `CL_nestHoleImg ctx prog`, `fvsF`, `x`, `i`, `x'`] mp_tac
       (SIMP_RULE bool_ss [GSYM RIGHT_FORALL_IMP_THM] CL_targetPiDomsWith_close) >>
     simp [] >> impl_tac >- first_assum ACCEPT_TAC >>
     strip_tac >> gvs [GSYM CL_Expr_eraseFVarTys_eq_iff] >> metis_tac []) >>
  (qspecl_then [`ops`, `envW`, `ctx`] mp_tac CL_Model_posD_field_leaf) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then
     [`CL_PosJ_field prog (CL_NestCtx_hiAt ctx (LENGTH prog) + i) 0 e k nd`, `tsi`] mp_tac) >>
  simp [] >> strip_tac >>
  rename1 `nd = CL_Expr_mkPisOf tele' leafC` >>
  rename1 `CL_Model_FieldLeaf ops envW ctx prog w tsi` >>
  `(!p. MEM p tele' ==> CL_Expr_fvarsBelow (CL_NestCtx_hiAt ctx (LENGTH prog) + i) p) /\
   CL_Expr_fvarsBelow (CL_NestCtx_hiAt ctx (LENGTH prog) + i) leafC` by
    metis_tac [CL_Model_fvarsBelow_mkPisOf] >>
  qabbrev_tac `hi = CL_NestCtx_hiAt ctx (LENGTH prog)` >>
  qabbrev_tac `B = rP + LENGTH fvsF` >>
  `B = rP + LENGTH nds` by simp [Abbr`B`] >>
  qpat_x_assum `B = rP + LENGTH nds` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  qabbrev_tac `S0 = CL_Model_callSubst ctx prog fvsF` >>
  `i + hi = hi + i` by decide_tac >>
  qpat_x_assum `i + hi = hi + i` (fn th => PURE_REWRITE_TAC [th]) >>
  `CL_Model_LocList (hi + i) (LENGTH tele') (CL_Model_locOpen (hi + i) (LENGTH tele'))` by
    simp [CL_Model_locOpen_locList] >>
  `CL_Expr_ErasedEq
     (CL_Expr_instantiateList leafC (CL_Model_locOpen (hi + i) (LENGTH tele')) 0) w` by
    (qpat_x_assum `!os. CL_Model_LocList _ _ os ==> _`
       (qspec_then `CL_Model_locOpen (hi + i) (LENGTH tele')` mp_tac) >> simp []) >>
  `CL_Expr_fvarsBelow (hi + i + LENGTH tele') w` by
    (irule CL_Model_fvarsBelow_of_erasedEq >>
     qexists_tac `CL_Expr_instantiateList leafC (CL_Model_locOpen (hi + i) (LENGTH tele')) 0` >>
     conj_tac >- metis_tac [CL_Expr_ErasedEq_symm] >>
     irule CL_Model_fvarsBelow_instantiateList >>
     conj_tac >- metis_tac [CL_Model_LocList_fvarsBelow] >>
     irule CL_Expr_fvarsBelow_mono >> qexists_tac `hi + i` >> simp []) >>
  `CL_Expr_nestOcc ctx.names 0 0 majDom` by
    (qspecl_then [`ctx.names`, `0`, `0`, `B`, `LENGTH tele`, `CL_Model_locOpen B (LENGTH tele)`,
         `majDom`, `0`] mp_tac (SIMP_RULE bool_ss [GSYM RIGHT_FORALL_IMP_THM] CL_Model_nestOcc_instantiateList_locList) >>
     simp [CL_Model_locOpen_locList, CL_Model_nestOcc_mkAppN, EXISTS_APPEND] >>
     fs [CL_Model_nestOcc_mkAppN] >> metis_tac []) >>
  (* Once the substituted head is known, tie the telescopes and split the arguments. *)
  `!c us' pre.
     CL_Expr_substFvars (hi + i) B S0 (CL_Expr_getAppFn w) =
       CL_Expr_mkAppN (CL_Expr_const c us') pre ==>
     CL_Model_NotPi w ==>
     LENGTH tele = LENGTH tele' /\
     (!l p p'. oEL l tele = SOME p ==> oEL l tele' = SOME p' ==>
        CL_Expr_ErasedEq p (CL_Expr_substFvars (hi + i) B S0 p')) /\
     II = c /\ us = us' /\
     LENGTH pre + LENGTH (CL_Expr_getAppArgs w) = LENGTH P + LENGTH idxR /\
     (!q xM xP. oEL q (P ++ idxR) = SOME xM ==> oEL q pre = SOME xP ==>
        CL_Expr_ErasedEq xM xP) /\
     (!q xM xW. oEL (LENGTH pre + q) (P ++ idxR) = SOME xM ==>
        oEL q (CL_Expr_getAppArgs w) = SOME xW ==>
        CL_Expr_ErasedEq xM (CL_Expr_substFvars (hi + i) B S0 xW))` by
    (rpt (gen_tac ORELSE disch_tac) >>
     `CL_Model_NotPi leafC` by
       (irule CL_Model_notPi_of_instantiateList >>
        qexistsl_tac [`0`, `CL_Model_locOpen (hi + i) (LENGTH tele')`] >>
        metis_tac [CL_Model_ErasedEq_notPi]) >>
     `CL_Model_NotPi majDom` by
       (irule CL_Model_notPi_of_instantiateList >>
        qexistsl_tac [`0`, `CL_Model_locOpen B (LENGTH tele)`] >>
        simp [callWalk_AppNotPi]) >>
     qspecl_then [`ctx`, `prog`, `fvsF`, `i`, `B`, `tele`, `tele'`,
         `majDom`, `leafC`] mp_tac
       (SIMP_RULE bool_ss [GSYM RIGHT_FORALL_IMP_THM] CL_Model_callTie) >>
     map_every (fn q => qpat_x_assum q (fn th =>
       PURE_REWRITE_TAC [GSYM (PURE_REWRITE_RULE [markerTheory.Abbrev_def] th)] >>
       assume_tac th)) [`Abbrev (hi = _)`, `Abbrev (S0 = _)`] >>
     fs [] >> strip_tac >>
     `CL_Expr_ErasedEq
         (CL_Expr_instantiateList majDom (CL_Model_locOpen B (LENGTH tele')) 0)
         (CL_Expr_substFvars (hi + i) B S0 w)` by
       (irule CL_Expr_ErasedEq_trans >>
        qexists_tac `CL_Expr_instantiateList (CL_Expr_substFvars (hi + i) B S0 leafC)
                                        (CL_Model_locOpen B (LENGTH tele')) 0` >>
        conj_tac >- (irule CL_Model_erasedEq_instantiateList >> simp []) >>
        irule CL_Expr_ErasedEq_trans >>
        qexists_tac `CL_Expr_substFvars (hi + i) B S0
            (CL_Expr_instantiateList leafC (CL_Model_locOpen (hi + i) (LENGTH tele')) 0)` >>
        conj_tac >- (irule CL_Expr_substFvars_instantiateList >>
          rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
          `CL_Model_LocList B (LENGTH tele') (CL_Model_locOpen B (LENGTH tele'))` by
            simp [CL_Model_locOpen_locList] >>
          fs [CL_Model_LocList_def] >> metis_tac []) >>
        irule CL_Expr_ErasedEq_substFvars >> simp []) >>
     `CL_Expr_substFvars (hi + i) B S0 w =
       CL_Expr_mkAppN (CL_Expr_mkAppN (CL_Expr_const c us') pre)
          (MAP (CL_Expr_substFvars (hi + i) B S0) (CL_Expr_getAppArgs w))` by
       (qspec_then `w` (fn th => CONV_TAC (LHS_CONV (RAND_CONV (REWR_CONV (GSYM th)))))
          CL_Expr_mkAppN_getApp >> simp [CL_Model_substFvars_mkAppN]) >>
     qpat_x_assum `LENGTH tele = LENGTH tele'` (fn th =>
       qpat_x_assum `CL_Expr_ErasedEq (CL_Expr_instantiateList majDom _ _) _`
         (mp_tac o REWRITE_RULE [GSYM th]) >> assume_tac th) >>
     simp [] >>
     disch_then (mp_tac o MATCH_MP CL_Model_erasedEq_getApp) >>
     simp [CL_Expr_getAppFn_mkAppN, CL_Expr_getAppArgs_mkAppN,
           CL_Expr_getAppFn_def, CL_Expr_getAppArgs_def, CL_Expr_ErasedEq_def] >>
     strip_tac >>
     qspecl_then [`P ++ idxR`, `pre`, `CL_Expr_getAppArgs w`,
                 `CL_Expr_substFvars (hi + i) B S0`] mp_tac callWalk_argSlices >>
     impl_tac >- first_assum ACCEPT_TAC >> simp [] >>
     strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  (* The callee mentions a member, so the leaf cannot be hole-free. *)
  `CL_Expr_nestOcc ctx.names ctx.nP hi w` by
    (CCONTR_TAC >>
     `~CL_Expr_nestOcc ctx.names ctx.nP hi leafC` by
       (qspecl_then [`ctx.names`, `ctx.nP`, `hi`, `hi + i`, `LENGTH tele'`,
          `CL_Model_locOpen (hi + i) (LENGTH tele')`, `leafC`, `0`] mp_tac
          (SIMP_RULE bool_ss [GSYM RIGHT_FORALL_IMP_THM] CL_Model_nestOcc_instantiateList_locList) >>
        simp [] >> metis_tac [CL_Model_erasedEq_nestOcc]) >>
     `~CL_Expr_nestOcc ctx.names ctx.nP hi nd` by
       (qpat_x_assum `nd = CL_Expr_mkPisOf _ _` SUBST1_TAC >>
        simp [CL_Model_nestOcc_mkPisOf, EXISTS_MEM] >> metis_tac []) >>
     qspecl_then [`ctx.names`, `ctx.nP`, `hi`, `CL_extendF (CL_nestHoleImg ctx prog) hi (TAKE i fvsF)`]
       mp_tac CL_Model_nestOcc_replaceFVars_zero >>
     impl_tac >-
       (rpt gen_tac >> rw [CL_extendF_def]
        >- (TRY disj2_tac >>
          `MEM y fvsF` by metis_tac [callWalk_oEL_MEM, MEM_TAKE] >>
          qpat_x_assum `!x. MEM x fvsF ==> _` drule >>
          strip_tac >> simp [CL_Expr_nestOcc_def]) >>
        `ctx.nP <= v` by
          (CCONTR_TAC >> qspecl_then [`ctx`, `prog`, `v`] mp_tac CL_nestHoleImg_lt_nP >>
           impl_tac >- decide_tac >> simp []) >>
        `v < hi` by
          (qunabbrev_tac `hi` >> CCONTR_TAC >>
           qspecl_then [`ctx`, `prog`, `v`] mp_tac CL_nestHoleImg_ge >>
           impl_tac >- decide_tac >> simp []) >>
        simp []) >>
     disch_then (qspec_then `nd` mp_tac) >> simp [] >>
     qspecl_then [`ctx.names`, `0`, `0`,
       `CL_Expr_replaceFVars (CL_extendF (CL_nestHoleImg ctx prog) hi (TAKE i fvsF)) nd`,
       `CL_Expr_mkPisOf tele majDom`] mp_tac CL_Model_erasedEq_nestOcc >>
     simp [CL_Model_nestOcc_mkPisOf]) >>
  `!p. MEM p tele' ==> ~CL_Expr_nestOcc ctx.names ctx.nP hi p /\
                          CL_Expr_fvarsBelow (hi + i) p` by metis_tac [] >>
  (* Member, frame, and container heads supply the prefix in different ways. *)
  qpat_x_assum `CL_Model_FieldLeaf _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_FieldLeaf_def])
  >- (rename1 `CL_Expr_getAppFn w = CL_Expr_fvar v ty` >>
      `v < hi` by (qunabbrev_tac `hi` >> fs [CL_NestCtx_hiAt_def] >> decide_tac) >>
      `CL_Expr_substFvars (hi + i) B S0 (CL_Expr_getAppFn w) =
        CL_Expr_mkAppN (CL_Expr_const (CL_List_getD ctx.names (v - ctx.nP) CL_Name_anonymous)
           (MAP CL_Level_param ctx.lps)) ctx.params` by
        (`CL_nestHoleImg ctx prog v = CL_nestHoleImg ctx [] v` by
           (qspecl_then [`ctx`, `prog`, `[]`, `v`] mp_tac CL_nestHoleImg_suffix >> simp []) >>
         `v < hi + i` by (fs [Abbr`hi`] >> decide_tac) >>
         simp [CL_Expr_substFvars_fvar_lt, Abbr`S0`, CL_Model_callSubst_def,
               Abbr`hi`, CL_nestHoleImg_def, CL_Option_getD_def]) >>
      `CL_Model_NotPi w` by (irule callWalk_head_NotPi >> simp []) >>
      qpat_x_assum `!c us' pre. _` (qspecl_then
         [`CL_List_getD ctx.names (v - ctx.nP) CL_Name_anonymous`, `MAP CL_Level_param ctx.lps`,
          `ctx.params`] mp_tac) >>
      impl_tac >- (first_assum ACCEPT_TAC ORELSE simp [Abbr`pre`]) >>
      impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      qexistsl_tac [`tele'`, `leafC`, `w`, `ctx.params`] >> rpt conj_tac >>
      TRY (first_assum ACCEPT_TAC ORELSE (fs [] >> NO_TAC)) >>
      disj1_tac >> qexistsl_tac [`v - ctx.nP`, `ty`] >>
      fs [Abbr`hi`, CL_NestCtx_hiAt_def] >> decide_tac)
  >- (rename1 `CL_Expr_getAppFn w = CL_Expr_fvar v ty` >>
      rename1 `oEL (v - CL_NestCtx_hiAt ctx 0) (REVERSE prog) = SOME h` >>
      `CL_Expr_substFvars (hi + i) B S0 (CL_Expr_getAppFn w) =
        CL_Expr_mkAppN (CL_Expr_const h.key.cname h.key.lvls)
           (MAP (CL_Expr_replaceFVars (CL_nestHoleImg ctx
                (DROP (LENGTH prog - (v - CL_NestCtx_hiAt ctx 0)) prog))) h.key.ds)` by
        (`CL_NestCtx_hiAt ctx (v - CL_NestCtx_hiAt ctx 0) = v` by
           (fs [CL_NestCtx_hiAt_def] >> decide_tac) >>
         `ctx.nP <= v` by (fs [CL_NestCtx_hiAt_def] >> decide_tac) >>
         `v < hi + i` by (fs [Abbr`hi`] >> decide_tac) >>
         qspecl_then [`ctx`, `prog`, `v - CL_NestCtx_hiAt ctx 0`, `h`]
           (mp_tac o CONV_RULE (DEPTH_CONV ETA_CONV)) CL_nestHoleImg_frame >>
         simp [CL_Expr_substFvars_fvar_lt, Abbr`S0`, CL_Model_callSubst_def,
               Abbr`hi`, CL_Option_getD_def]) >>
      `CL_Model_NotPi w` by (irule callWalk_head_NotPi >> simp []) >>
      qabbrev_tac `pre = MAP (CL_Expr_replaceFVars (CL_nestHoleImg ctx
          (DROP (LENGTH prog - (v - CL_NestCtx_hiAt ctx 0)) prog))) h.key.ds` >>
      qpat_x_assum `!c us' pre. _` (qspecl_then [`h.key.cname`, `h.key.lvls`, `pre`] mp_tac) >>
      impl_tac >- (first_assum ACCEPT_TAC ORELSE simp [Abbr`pre`]) >>
      impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      qexistsl_tac [`tele'`, `leafC`, `w`, `pre`] >> rpt conj_tac >>
      TRY (first_assum ACCEPT_TAC ORELSE (fs [] >> NO_TAC)) >>
      disj2_tac >> disj1_tac >> qexistsl_tac [`v`, `ty`, `h`] >>
      CONV_TAC (DEPTH_CONV ETA_CONV) >> fs [Abbr`pre`, Abbr`hi`])
  >- (rename1 `CL_Expr_getAppFn w = CL_Expr_const n us'` >>
      rename1 `CL_nestContainer ctx n = SOME (nPc,L)` >>
      rename1 `MEM u tsi` >>
      `CL_Expr_substFvars (hi + i) B S0 (CL_Expr_getAppFn w) =
        CL_Expr_mkAppN (CL_Expr_const n us') []` by
          simp [CL_Expr_substFvars_def, CL_Expr_mkAppN_def] >>
      `CL_Model_NotPi w` by (irule callWalk_head_NotPi >> simp []) >>
      qpat_x_assum `!c us' pre. _` (qspecl_then [`n`, `us'`, `[]:CL_Expr list`] mp_tac) >>
      impl_tac >- (first_assum ACCEPT_TAC ORELSE simp [Abbr`pre`]) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (strip_assume_tac o PURE_REWRITE_RULE [LENGTH, ADD_CLAUSES]) >>
      qexistsl_tac [`tele'`, `leafC`, `w`, `[]`] >>
      PURE_REWRITE_TAC [LENGTH, ADD_CLAUSES] >> rpt conj_tac >>
      TRY (first_assum ACCEPT_TAC ORELSE (fs [] >> NO_TAC)) >>
      disj2_tac >> disj2_tac >> qexistsl_tac [`u`, `nPc`, `L`] >> fs [Abbr`hi`] >>
      metis_tac []) >>
  fs [Abbr`hi`]
QED
