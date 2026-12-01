Theory CL3_Model_Inductives_GenRecStage_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CLT3_Kernel_ExprOps CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_ClassRead CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_ExprOps CLT3_Kernel_Error CL_Verify_Leaves_1 CLT3_Kernel_Env
  CL_Kernel_ExprOps_1 CL_Verify_Denote_IndFrame_1 CL_Verify_Subst_1 CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_Inductives_RecCheck CL_Kernel_Expr_2 CL3_Verify_Inductives_NestScope_1
  CL3_Verify_Inductives_NestScope_2 CL3_Kernel_Inductives_ClassRead_1 CL3_Verify_Inductives_ClassGenSyntax_1
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10
  CL3_Model_Inductives_NestPosOut_1 CL3_Model_Inductives_ClassGenRead_1 CL3_Kernel_TypeChecker_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Rules_InferBridge_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4 CL3_Kernel_Core_1
  CL3_Kernel_Core_2 CL3_Kernel_CoreDefs_1 CL3_Verify_Knot_1 CL3_Verify_Knot_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem findIdxQ_go_upper_local:
  !p xs i c. CL_List_findIdxQ_go p xs i = SOME c ==> c < i + LENGTH xs
Proof
  gen_tac >> Induct >> simp [CL_List_findIdxQ_go_def] >>
  rpt gen_tac >> IF_CASES_TAC >> simp [] >> strip_tac >>
  first_x_assum drule >> decide_tac
QED

Theorem classOfMotiveVar_lt_local:
  !nP ps k c. CL_classOfMotiveVar nP ps k = SOME c ==> c < LENGTH ps
Proof
  rw [CL_classOfMotiveVar_def, CL_List_findIdxQ_def] >>
  drule findIdxQ_go_upper_local >> simp []
QED

(* Lean: ConLeche.classRead_recCls_motive  Model_Inductives_GenRecStage.lean:52 *)
Theorem CL_classRead_recCls_motive:
  !(nP:num) (nPc:CL_Name -> num) (recs:CL_RecShape list) (rd:CL_ClassRead).
    CL_classRead nP nPc recs = SOME rd ==>
    (!(c:num).
       MEM c rd.recCls ==>
       (?(s:num).
          CL_ClassRead_motiveSlot (<| slots := rd.slots ; recCls := [] |> : CL_ClassRead) c = SOME s))
Proof
  rpt gen_tac >> simp [CL_classRead_def] >>
  BasicProvers.TOP_CASE_TAC >> simp [] >> BasicProvers.TOP_CASE_TAC >> simp [] >>
  rename1 `CL_openPisAtFvars _ _ _ = SOME opened` >>
  PairCases_on `opened` >> simp [] >> BasicProvers.TOP_CASE_TAC >> simp [] >>
  BasicProvers.TOP_CASE_TAC >> simp [CL_ClassRead_motiveSlot_def] >> rpt strip_tac >>
  gvs [] >> drule_then (drule_then strip_assume_tac) CL_option_mapM_mem >>
  qpat_x_assum `(\rc. _) _ = SOME _` mp_tac >> BETA_TAC >>
  BasicProvers.TOP_CASE_TAC >> simp [] >>
  rename1 `CL_openPisAtFvars (_ + 1) _ _ = SOME result` >> PairCases_on `result` >> simp [] >>
  Cases_on `CL_Expr_getAppFn result1` >> simp [] >>
  strip_tac >> drule classOfMotiveVar_lt_local >> simp [oEL_THM]
QED

(* Lean: ConLeche.Model.genConclSort_core  Model_Inductives_GenRecStage.lean:90 *)
Theorem CL_Model_genConclSort_core:
  !(envK:CL_Env) (nds:CL_Expr list) (k:num) (T0:CL_Expr) (Tm:CL_Expr) (ass:CL_Expr list) (u:CL_Level) (FF:num) (SS:CL_Expr).
    (!(p:CL_Expr). MEM p nds ==> CL_Expr_looseBVarsBounded 0 p) ==>
    CL_Expr_looseBVarsBounded 0 (CL_Expr_mkAppN (CL_Expr_fvar k T0) ass) ==>
    oEL k nds = SOME Tm ==>
    CL_EndsInSort (LENGTH ass) u Tm ==>
    ~CL_Expr_hasFvar (CL_closeTelescope nds 0 (CL_Expr_mkAppN (CL_Expr_fvar k T0) ass)) ==>
    CL_inferTypeCore CL_CheckMode_verified F envK FF 0
      (CL_closeTelescope nds 0 (CL_Expr_mkAppN (CL_Expr_fvar k T0) ass)) =
      CL_Except_ok SS ==>
    (?(fvs:CL_Expr list) (oo:CL_Expr).
       CL_openPisAtFvars (LENGTH nds) (CL_closeTelescope nds 0 (CL_Expr_mkAppN (CL_Expr_fvar k T0) ass)) 0 =
         SOME (fvs, oo) /\
       CL_inferTypeCore CL_CheckMode_verified F envK FF (LENGTH nds) oo = CL_Except_ok (CL_Expr_sort u) /\
       CL_ensureSortCore CL_CheckMode_verified F envK FF (LENGTH nds) (CL_Expr_sort u) = CL_Except_ok u)
Proof
  rpt strip_tac >>
  `?n. LENGTH nds = n + 1` by (fs [oEL_EQ_EL] >> qexists_tac `LENGTH nds - 1` >> decide_tac) >>
  qspecl_then [`nds`, `0`, `CL_Expr_mkAppN (CL_Expr_fvar k T0) ass`,
      `CL_closeTelescope nds 0 (CL_Expr_mkAppN (CL_Expr_fvar k T0) ass)`]
      mp_tac CL_Model_open_of_erasedEq_closeTelescope >>
  simp [CL_Expr_ErasedEq_rfl] >> strip_tac >>
  `?bt v. CL_inferTypeCore CL_CheckMode_verified F envK FF (LENGTH nds) rest = CL_Except_ok bt /\
          CL_ensureSortCore CL_CheckMode_verified F envK FF (LENGTH nds) bt = CL_Except_ok v`
    by (drule CL_Model_inferTypeCore_openPis_body >> disch_then drule >> simp []) >>
  drule_then strip_assume_tac CL_Model_erasedEq_mkAppN_inv >>
  `?T1. f' = CL_Expr_fvar k T1` by
    (Cases_on `f'` >> gvs [CL_Expr_ErasedEq_def]) >>
  gvs [] >>
  `MEM (k,T1) (CL_Expr_fvarLeaves (CL_Expr_mkAppN (CL_Expr_fvar k T1) as'))` by
    (irule CL_Model_fvarLeaves_mkAppN_head >> simp [CL_Expr_fvarLeaves_def]) >>
  `MEM (CL_Expr_fvar k T1) xs` by
    (drule CL_Verify_openPisAtFvars_leaves >>
     disch_then (qspec_then `(k,T1)` mp_tac) >>
     simp [] >> metis_tac [CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar, MEM]) >>
  `?j. oEL j xs = SOME (CL_Expr_fvar k T1)` by metis_tac [MEM_EL, oEL_EQ_EL] >>
  `j = k` by
    (drule CL_openPisAtFvars_index >> disch_then drule >> simp []) >>
  `CL_EndsInSort (LENGTH as') u T1` by
    (irule CL_EndsInSort_of_erasedEq >> qexists_tac `Tm` >>
     simp [] >> metis_tac [CL_Expr_fvarTypeD_def]) >>
  drule_then strip_assume_tac CL_EndsInSort_stripPis >>
  `?FF0. FF = FF0 + 1` by
    (drule CL_Model_inferTypeCore_pos >> strip_tac >> qexists_tac `FF - 1` >> decide_tac) >>
  `CL_inferTypeCore CL_CheckMode_verified F envK FF (LENGTH nds) (CL_Expr_fvar k T1) = CL_Except_ok T1`
    by (drule_then strip_assume_tac CL_Model_inferTypeCore_mkAppN_fn_inv >>
        gvs [] >> drule_then strip_assume_tac CL_Rules_inferTypeCore_fvar_inv >> gvs []) >>
  qspecl_then [`CL_CheckMode_verified`, `envK`, `FF`, `n + 1`, `as'`,
    `CL_Expr_fvar k T1`, `T1`, `bs`, `u`, `bt`] mp_tac CL_Model_inferTypeCore_mkAppN_sort >>
  gvs [] >> strip_tac >> gvs [] >> drule CL_Model_ensureSortCore_sort_eq >> simp []
QED

(* Lean: ConLeche.Model.classGenRecTy_prefix_plain  Model_Inductives_GenRecStage.lean:149 *)
Theorem CL_Model_classGenRecTy_prefix_plain:
  !(g:CL_ClassGen).
    CL_ClassGenScoped g ==>
    (!(c:num) (gty:CL_Expr).
       CL_classGenRecTy g c = SOME gty ==>
       (?(Y:CL_Expr list) (B:CL_Expr). gty = CL_closeTelescope (g.pre ++ Y) 0 B))
Proof
  rpt strip_tac >> drule CL_classGenRecTy_spec >>
  disch_then (drule_then strip_assume_tac) >> gvs [] >>
  metis_tac [APPEND_ASSOC]
QED

(* Lean: ConLeche.Model.classGenRecTy_conclSort_plain  Model_Inductives_GenRecStage.lean:159 *)
Theorem CL_Model_classGenRecTy_conclSort_plain:
  !(envK:CL_Env) (g:CL_ClassGen).
    CL_ClassGenScoped g ==>
    (!(c:num) (s:num).
       CL_ClassRead_motiveSlot (<| slots := g.slots ; recCls := [] |> : CL_ClassRead) c = SOME s ==>
       (!(FF:num) (gty:CL_Expr) (SS:CL_Expr).
          CL_classGenRecTy g c = SOME gty ==>
          ~CL_Expr_hasFvar gty ==>
          CL_inferTypeCore CL_CheckMode_verified F envK FF 0 gty = CL_Except_ok SS ==>
          (?(fvs:CL_Expr list) (oo:CL_Expr).
             CL_openPisAtFvars (LENGTH g.pre + (CL_List_getD g.cls c CL_instInhabitedTargetMajor).nIdx + 1)
               gty
               0 =
               SOME (fvs, oo) /\
             CL_inferTypeCore CL_CheckMode_verified F envK FF
               (LENGTH g.pre + (CL_List_getD g.cls c CL_instInhabitedTargetMajor).nIdx + 1)
               oo =
               CL_Except_ok (CL_Expr_sort g.elim) /\
             CL_ensureSortCore CL_CheckMode_verified F envK FF
               (LENGTH g.pre + (CL_List_getD g.cls c CL_instInhabitedTargetMajor).nIdx + 1)
               (CL_Expr_sort g.elim) =
               CL_Except_ok g.elim)))
Proof
  rpt strip_tac >>
  `CL_ClassGen_prefixBinders g = SOME g.pre` by fs [CL_ClassGenScoped_def] >>
  drule CL_classGenRecTy_spec >>
  disch_then (drule_then strip_assume_tac) >> gvs [] >>
  drule_then assume_tac CL_ClassGen_motVar_eq >>
  drule_then strip_assume_tac CL_Model_motiveSlot_count >>
  `?Tm. CL_ClassGen_motiveTy g c (g.nP + s) = SOME Tm /\
        oEL (g.nP + s) g.pre = SOME Tm` by
    (qspec_then `g` mp_tac CL_ClassGen_prefixBinders_motive >> simp [] >> metis_tac []) >>
  drule_then assume_tac CL_Model_ClassGen_motiveTy_endsInSort >>
  `oEL (g.nP + s) (g.pre ++ MAP (CL_ClassGen_binder g) ifs ++ [maj]) = SOME Tm` by
    (fs [oEL_EQ_EL] >> simp [EL_APPEND_EQN]) >>
  qspecl_then [`envK`, `g.pre ++ MAP (CL_ClassGen_binder g) ifs ++ [maj]`, `g.nP + s`,
    `CL_Expr_sort CL_Level_zero`, `Tm`, `ifs ++ [CL_Expr_fvar (LENGTH g.pre + LENGTH ifs) maj]`,
    `g.elim`, `FF`, `SS`] mp_tac CL_Model_genConclSort_core >>
  gvs [LENGTH_APPEND] >>
  disch_then (fn th => first_assum (mp_tac o MATCH_MP th)) >> simp []
QED

(* Lean: ConLeche.Model.isDefEqCore_self  Model_Inductives_GenRecStage.lean:198 *)
Theorem CL_Model_isDefEqCore_self:
  !(envK:CL_Env) (FF:num) (d:num) (a:CL_Expr).
    CL_isDefEqCore CL_CheckMode_verified F envK (FF + 1) d a a = CL_Except_ok T
Proof
  simp [CL_isDefEqCore_succ, CL_defeqBody_CheckM_def]
QED

(* Lean: ConLeche.Model.genCvRus  Model_Inductives_GenRecStage.lean:220 *)
Definition CL_Model_genCvRus_def:
  (CL_Model_genCvRus : CL_ConstantVal list -> num list -> CL_TargetMajor list -> CL_Level -> (CL_ConstantVal # (num # CL_Level)) list)
    (cvGs:CL_ConstantVal list)
    (recCls:num list)
    (Ms:CL_TargetMajor list)
    (elim:CL_Level) =
    MAP
      (\(q:CL_ConstantVal # num).
         (FST q, ((CL_List_getD Ms (SND q) CL_instInhabitedTargetMajor).nIdx, elim)))
      (ZIP (cvGs, recCls))
End
