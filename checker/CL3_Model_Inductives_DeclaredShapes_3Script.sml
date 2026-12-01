Theory CL3_Model_Inductives_DeclaredShapes_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT3_Kernel_ExprOps
  CLT3_Kernel_Inductives_BlockTail CLT3_Kernel_Inductives_Positivity CLT_Kernel_Basis_Names CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Env_EnvModel
  CLT_Model_Rules_Motive CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote
  CLT_Verify_Denote_Lemmas CLT_Verify_EnvWF CLT_Verify_Shift CL_Verify_Subst_1 CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CL_Verify_Denote_1 CL_Verify_InferLemmas_1 CL_Verify_Denote_Lemmas_1
  CL_Verify_Denote_TeleOpen_1 CL_Verify_LooseBVar_1 CL_Kernel_CoreDefs_1 CL_Verify_Denote_IndFrame_2
  CL_Kernel_ExprOps_1 CL_Verify_Shift_2 CL_Verify_Denote_IndFrame_1 CL3_Kernel_CheckerBase_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_BlockData_1 CL3_Model_Inductives_BlockData_2
  CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_SumKit_1
  CL3_Model_Inductives_SumKit_2 CL3_Model_Inductives_SumKit_3 CL3_Model_Inductives_SumKit_4
  CL3_Model_Inductives_SumKit_5 CL3_Model_Inductives_SumKit_6 CL3_Model_Inductives_SumKit_7
  CL3_Model_Inductives_SumKit_8 CL3_Model_Inductives_SumKit_9 CL3_Semantics_Inductives_FieldsEqOn_1
  CL3_Semantics_NoBVar_1 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Inductives_StructEntryKit_1
  CL3_Model_Inductives_StructEntryKit_2 CL3_Model_Inductives_StructEntryKit_3
  CL3_Model_Inductives_StructEntryKit_4 CL3_Model_Inductives_StructEntryKit_5
  CL3_Model_Inductives_StructEntryKit_6 CL3_Model_Inductives_StructEntryKit_7
  CL3_Model_Inductives_StructEntryKit_8 CL3_Model_Inductives_StructEntryKit_9
  CL3_Model_Inductives_DeclaredShapes_1 CL3_Model_Inductives_DeclaredShapes_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.DenoteSpine.mem_vals  Model_Inductives_DeclaredShapes.lean:294 *)
Theorem CL_Model_DenoteSpine_mem_vals:
  !(env:CL_Env) (psi:CL_Name -> num) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (d:num) (ass:CL_Expr list) (vs:CL_Term_Term list).
    CL_Verify_DenoteSpine acval env psi d ass vs ==>
    (!(v:CL_Term_Term).
       MEM v vs ==> (?(a:CL_Expr). MEM a ass /\ CL_Verify_denote acval env psi d a = SOME v))
Proof
  rpt gen_tac >> MAP_EVERY qid_spec_tac [`vs`,`ass`] >>
  ho_match_mp_tac CL_Verify_DenoteSpine_ind >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.noBVar_holeSlots_of_holeP  Model_Inductives_DeclaredShapes.lean:305 *)
Theorem CL_Model_noBVar_holeSlots_of_holeP:
  !(ctx:CL_NestCtx) (l:num) (e:CL_Term_Term).
    CL_Semantics_NoBVar (CL_Model_holeP (CL_NestCtx_hiAt ctx 0 + l) ctx.nP (CL_NestCtx_hiAt ctx 0)) e ==>
    CL_Semantics_NoBVar (CL_Model_LfpDatum_holeSlots (LENGTH ctx.names) l) e
Proof
  rpt strip_tac >> irule CL_Semantics_NoBVar_mono >>
  qexists_tac `CL_Model_holeP (CL_NestCtx_hiAt ctx 0 + l) ctx.nP (CL_NestCtx_hiAt ctx 0)` >>
  simp [CL_Model_LfpDatum_holeSlots_def, CL_Model_holeP_def, CL_NestCtx_hiAt_def] >>
  rpt strip_tac >> intLib.ARITH_TAC
QED

(* Lean: ConLeche.Model.noBVar_holeSlots_of_nestOcc  Model_Inductives_DeclaredShapes.lean:315 *)
Theorem CL_Model_noBVar_holeSlots_of_nestOcc:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (ctx:CL_NestCtx) (l:num) (e:CL_Expr) (ea:CL_Term_Term).
          CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0 + l) e ==>
          ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx 0) e ==>
          CL_Verify_denote m env psi (CL_NestCtx_hiAt ctx 0 + l) e = SOME ea ==>
          CL_Semantics_NoBVar (CL_Model_LfpDatum_holeSlots (LENGTH ctx.names) l) ea))
Proof
  rpt strip_tac >> irule CL_Model_noBVar_holeSlots_of_holeP >>
  `CL_NestCtx_hiAt ctx 0 <= CL_NestCtx_hiAt ctx 0 + l` by simp [] >>
  metis_tac [CL_Model_denote_noBVar_of_nestOcc]
QED

(* Lean: ConLeche.Model.denote_holeHead  Model_Inductives_DeclaredShapes.lean:323 *)
Theorem CL_Model_denote_holeHead:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (ctx:CL_NestCtx) (t:num) (l:num) (e:CL_Expr) (ea:CL_Term_Term).
          (?(ty:CL_Expr). CL_Expr_getAppFn e = CL_Expr_fvar (ctx.nP + t) ty) ==>
          t < LENGTH ctx.names ==>
          (!(x:CL_Expr).
             MEM x (CL_Expr_getAppArgs e) ==> ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx 0) x) ==>
          CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0 + l) e ==>
          CL_Verify_denote m env psi (CL_NestCtx_hiAt ctx 0 + l) e = SOME ea ==>
          (?(es:CL_Term_Term list).
             ea = CL_Term_Term_mkAppN (CL_Term_Term_bvar (l + (LENGTH ctx.names - 1 - t))) es /\
             (!(x:CL_Term_Term).
                MEM x es ==> CL_Semantics_NoBVar (CL_Model_LfpDatum_holeSlots (LENGTH ctx.names) l) x) /\
             LENGTH es = LENGTH (CL_Expr_getAppArgs e) /\
             CL_Verify_DenoteSpine m env psi (CL_NestCtx_hiAt ctx 0 + l) (CL_Expr_getAppArgs e) es)))
Proof
  rpt strip_tac >>
  `CL_Expr_mkAppN (CL_Expr_fvar (ctx.nP + t) ty) (CL_Expr_getAppArgs e) = e` by
    metis_tac [CL_Expr_mkAppN_getApp] >>
  `CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0 + l)
      (CL_Expr_mkAppN (CL_Expr_fvar (ctx.nP + t) ty) (CL_Expr_getAppArgs e))` by
    (qpat_x_assum `CL_Expr_mkAppN _ _ = e` (fn th => PURE_ONCE_REWRITE_TAC [th]) >> first_assum ACCEPT_TAC) >>
  drule CL_Model_wScoped_mkAppN >> strip_tac >>
  `CL_Verify_denote m env psi (CL_NestCtx_hiAt ctx 0 + l)
     (CL_Expr_mkAppN (CL_Expr_fvar (ctx.nP + t) ty) (CL_Expr_getAppArgs e)) = SOME ea` by
    (qpat_x_assum `CL_Expr_mkAppN _ _ = e` (fn th => PURE_ONCE_REWRITE_TAC [th]) >> first_assum ACCEPT_TAC) >>
  drule CL_Verify_denote_mkAppN_inv >>
  SIMP_TAC bool_ss [CL_Verify_denote_fvar, SOME_11] >> strip_tac >>
  qpat_x_assum `CL_Expr_mkAppN _ _ = e` kall_tac >>
  qexists_tac `vs` >>
  conj_tac
  >- (`CL_NestCtx_hiAt ctx 0 + l - 1 - (ctx.nP + t) = l + (LENGTH ctx.names - 1 - t)` by
        (simp [CL_NestCtx_hiAt_def] >> intLib.ARITH_TAC) >>
      qpat_x_assum `ea = CL_Term_Term_mkAppN _ _` (fn reading =>
        qpat_x_assum `CL_NestCtx_hiAt _ 0 + l - 1 - _ = _` (fn cut =>
          ACCEPT_TAC (PURE_REWRITE_RULE [cut] reading)))) >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `CL_Verify_DenoteSpine _ _ _ _ _ vs`
        (mp_tac o Q.SPEC `x:CL_Term_Term` o MATCH_MP CL_Model_DenoteSpine_mem_vals) >>
      impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      metis_tac [CL_Model_noBVar_holeSlots_of_nestOcc]) >>
  conj_tac >- drule_then (ACCEPT_TAC o SYM) CL_Model_DenoteSpine_length_eq >>
  first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.Model.stripPis_of_openPis  Model_Inductives_DeclaredShapes.lean:356 *)
Theorem CL_Model_stripPis_of_openPis:
  !(n:num) (e:CL_Expr) (d:num) (fvs:CL_Expr list) (body:CL_Expr).
    CL_openPisAtFvars n e d = SOME (fvs, body) ==> (!(j:num). j <= n ==> IS_SOME (CL_Expr_stripPis j e))
Proof
  Induct_on `n` >- simp [LESS_EQ_0, CL_Expr_stripPis_def, IS_SOME_MAP] >>
  rpt gen_tac >> disch_tac >> gen_tac >> Cases_on `j` >> simp [CL_Expr_stripPis_def, IS_SOME_MAP] >>
  Cases_on `e` >> fs [CL_openPisAtFvars_def, CL_Expr_stripPis_def, IS_SOME_MAP] >>
  gvs [AllCaseEqs()] >>
  metis_tac [CL_Verify_stripPis_instantiate1_fvar_isSome_rev]
QED

(* Lean: ConLeche.Model.noBVar_liftN_one  Model_Inductives_DeclaredShapes.lean:373 *)
Theorem CL_Model_noBVar_liftN_one:
  !(X:CL_Term_Term) (c:num). CL_Semantics_NoBVar (\(i:num). i = c) (CL_Term_Term_liftN 1 X c)
Proof
  `!c. CL_Semantics_shiftP (\i. i = c) = (\i. i = SUC c)` by
    (simp [FUN_EQ_THM] >> rpt gen_tac >> Cases_on `i` >> simp [CL_Semantics_shiftP_def]) >>
  Induct_on `X` >> simp [CL_Term_Term_liftN_def, CL_Semantics_NoBVar_def, GSYM ADD1] >>
  rpt gen_tac >> IF_CASES_TAC >> intLib.ARITH_TAC
QED

(* Lean: ConLeche.Model.erasedEq_fvarsBelow  Model_Inductives_DeclaredShapes.lean:407 *)
Theorem CL_Model_erasedEq_fvarsBelow:
  !(d:num) (a:CL_Expr) (b:CL_Expr).
    CL_Expr_ErasedEq a b ==> CL_Expr_fvarsBelow d a ==> CL_Expr_fvarsBelow d b
Proof
  gen_tac >> Induct_on `a` >> gen_tac >> Cases_on `b` >>
  gvs [CL_Expr_ErasedEq_def, CL_Expr_fvarsBelow_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.u4_fieldSlotAt  Model_Inductives_DeclaredShapes.lean:447 *)
Theorem CL_Model_u4_fieldSlotAt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (b:num) (nF:num) (l:num) (l':num) (crest:CL_Expr) (rest:CL_Expr) (xs:CL_Expr list) (x:CL_Expr) (ea:CL_Term_Term).
          CL_openPisAtFvars nF crest b = SOME (xs, rest) ==>
          CL_Expr_WScoped b crest ==>
          ~CL_structUsedLater crest 0 l ==>
          l < nF ==>
          l < l' ==>
          oEL l' xs = SOME x ==>
          CL_Verify_denote m env psi (b + l') (CL_Expr_fvarTypeD x) = SOME ea ==>
          CL_Semantics_NoBVar (CL_Model_LfpDatum_fieldSlot l l') ea))
Proof
  rpt strip_tac >>
  `l + 1 <= nF` by intLib.ARITH_TAC >>
  `IS_SOME (CL_Expr_stripPis (l + 1) crest)` by metis_tac [CL_Model_stripPis_of_openPis] >>
  `?bs r. CL_Expr_stripPis (l + 1) crest = SOME (bs,r)` by
    metis_tac [IS_SOME_EXISTS, pairTheory.pair_CASES] >>
  `~CL_Expr_hasLooseBVar 0 r` by
    fs [CL_structUsedLater_def, CL_Expr_hasLooseBVarB_eq] >>
  `!z. MEM z (CL_Expr_fvarLeaves crest) ==> FST z <> b + l` by
    (drule CL_Expr_fvarLeaves_lt_of_wscoped >> rpt strip_tac >> res_tac >> intLib.ARITH_TAC) >>
  `!z. MEM z (CL_Expr_fvarLeaves x) ==> FST z <> b + l` by
    (mp_tac (Q.SPECL [`nF`,`crest`,`b`,`xs`,`rest`,`l`,`bs`,`r`] CL_Model_openPisAtFvars_leaf_free) >>
     asm_simp_tac (srw_ss()) [] >> metis_tac []) >>
  `?ty. x = CL_Expr_fvar (b + l') ty` by metis_tac [CL_openPisAtFvars_index] >>
  `!z. MEM z (CL_Expr_fvarLeaves (CL_Expr_fvarTypeD x)) ==> FST z <> b + l` by
    (fs [CL_Expr_fvarLeaves_def, CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def,
          CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def]) >>
  `CL_Expr_WScoped (b + l') (CL_Expr_fvarTypeD x)` by metis_tac [CL_openPisAtFvars_typeWScoped] >>
  `b + l < b + l'` by intLib.ARITH_TAC >>
  `?X. ea = CL_Term_Term_liftN 1 X (b + l' - 1 - (b + l))` by
    (mp_tac (Q.SPECL [`env`,`m`] (MP (Q.SPEC `L` CL_Model_denote_liftN_of_leaf_free)
       (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`psi`,`b + l'`,`CL_Expr_fvarTypeD x`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `b + l` mp_tac) >>
     asm_simp_tac (srw_ss()) [] >> metis_tac []) >>
  `b + l' - 1 - (b + l) = l' - 1 - l` by intLib.ARITH_TAC >>
  `CL_Model_LfpDatum_fieldSlot l l' = (\i. i = l' - 1 - l)` by
    simp [FUN_EQ_THM, CL_Model_LfpDatum_fieldSlot_def] >>
  asm_simp_tac (srw_ss()) [CL_Model_noBVar_liftN_one]
QED

(* Lean: ConLeche.Model.u4_fieldSlot  Model_Inductives_DeclaredShapes.lean:477 *)
Theorem CL_Model_u4_fieldSlot:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(psi:CL_Name -> num) (ctx:CL_NestCtx) (nF:num) (l:num) (l':num) (crest:CL_Expr) (rest:CL_Expr) (xs:CL_Expr list) (x:CL_Expr) (ea:CL_Term_Term).
          CL_openPisAtFvars nF crest (CL_NestCtx_hiAt ctx 0) = SOME (xs, rest) ==>
          CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0) crest ==>
          ~CL_structUsedLater crest 0 l ==>
          l < nF ==>
          l < l' ==>
          oEL l' xs = SOME x ==>
          CL_Verify_denote m env psi (CL_NestCtx_hiAt ctx 0 + l') (CL_Expr_fvarTypeD x) = SOME ea ==>
          CL_Semantics_NoBVar (CL_Model_LfpDatum_fieldSlot l l') ea))
Proof
  rpt strip_tac >> metis_tac [CL_Model_u4_fieldSlotAt]
QED

(* Lean: ConLeche.Model.StoredCtorFacts  Model_Inductives_DeclaredShapes.lean:492 *)
Definition CL_Model_StoredCtorFacts_def:
  CL_Model_StoredCtorFacts (L:'V CL_SetTheory_ops) (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (TT:CL_Name)
    (lps:CL_Name list)
    (cvC:CL_ConstantVal)
    (nP:num)
    (nF:num)
    (fvsP:CL_Expr list)
    (xFvs:CL_Expr list)
    (xrest:CL_Expr)
    (idxArgs:CL_Expr list)
    (ds:(CL_Name -> num) -> CL_Term_Term list)
    (Es:(CL_Name -> num) -> CL_Term_Term list) <=>
    (!(psi:CL_Name -> num).
       CL_Verify_denote m env psi 0 cvC.type =
         SOME (CL_Semantics_mkPisAV (ds psi) (CL_Model_ctorBodyAVI L env m TT nP nF psi (Es psi)))) /\
    (!(psi:CL_Name -> num). LENGTH (ds psi) = nP + nF) /\
    (!(psi:CL_Name -> num). LENGTH (Es psi) = LENGTH idxArgs) /\
    (?(crest:CL_Expr).
       CL_openPisAtFvars nP cvC.type 0 = SOME (fvsP, crest) /\
       CL_openPisAtFvars nF crest nP = SOME (xFvs, xrest)) /\
    LENGTH fvsP = nP /\
    (!(k:num) (x:CL_Expr). oEL k fvsP = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar k ty)) /\
    xrest = CL_Expr_mkAppN (CL_Expr_const TT (MAP CL_Level_param lps)) (fvsP ++ idxArgs) /\
    ~CL_Expr_hasFvar cvC.type /\
    CL_Expr_looseBVarsBounded 0 cvC.type
End

(* Lean: ConLeche.Model.BlockCtorDataI.storedCtorFacts  Model_Inductives_DeclaredShapes.lean:515 *)
Theorem CL_Model_BlockCtorDataI_storedCtorFacts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(TT:CL_Name) (lps:CL_Name list) (cvC:CL_ConstantVal) (nP:num) (nF:num) (nIdx:num) (resSort:CL_Level) (isProp:bool) (large:bool) (idxArgs:CL_Expr list) (ds:(CL_Name -> num) -> CL_Term_Term list) (Es:(CL_Name -> num) -> CL_Term_Term list) (srcs:num option list) (fvsP:CL_Expr list) (xFvs:CL_Expr list) (xrest:CL_Expr).
          CL_Model_BlockCtorDataI L env m TT lps cvC nP nF nIdx resSort isProp large idxArgs ds Es srcs fvsP
            xFvs
            xrest ==>
          ~CL_Expr_hasFvar cvC.type ==>
          CL_Expr_looseBVarsBounded 0 cvC.type ==>
          CL_Model_StoredCtorFacts L env m TT lps cvC nP nF fvsP xFvs xrest idxArgs ds Es))
Proof
  PURE_REWRITE_TAC [CL_Model_BlockCtorDataI_def, CL_Model_CtorDataI_def] >>
  rpt strip_tac >> PURE_REWRITE_TAC [CL_Model_StoredCtorFacts_def] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (gen_tac >>
      qpat_x_assum `!psi. LENGTH (Es psi) = nIdx`
        (qspec_then `psi` (fn lenE =>
           qpat_x_assum `LENGTH idxArgs = nIdx`
             (fn idxLen => ACCEPT_TAC (TRANS lenE (SYM idxLen))))))
  >- (qexists_tac `crest` >> conj_tac >> first_assum ACCEPT_TAC)
QED

(* Lean: ConLeche.Model.erasedEq_mkAppN_congr  Model_Inductives_DeclaredShapes.lean:527 *)
Theorem CL_Model__erasedEq_mkAppN_congr:
  !(ass:CL_Expr list) (bs:CL_Expr list) (f:CL_Expr) (g:CL_Expr).
    CL_Expr_ErasedEq f g ==>
    LENGTH ass = LENGTH bs ==>
    (!(q:num). q < LENGTH ass ==> q < LENGTH bs ==> CL_Expr_ErasedEq (EL q ass) (EL q bs)) ==>
    CL_Expr_ErasedEq (CL_Expr_mkAppN f ass) (CL_Expr_mkAppN g bs)
Proof
  Induct_on `ass` >> Cases_on `bs` >> simp [CL_Expr_mkAppN_def] >>
  rpt strip_tac >> first_x_assum irule >> simp [CL_Expr_ErasedEq_def] >>
  rpt conj_tac
  >- (rpt strip_tac >> qpat_x_assum `!q. _` (qspec_then `SUC q` mp_tac) >> asm_simp_tac (srw_ss()) [])
  >- (qpat_x_assum `!q. _` (qspec_then `0` mp_tac) >> simp [])
QED
