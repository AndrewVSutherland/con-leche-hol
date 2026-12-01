Theory CL3_Model_Inductives_GenRecRules_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CL_Verify_Shift_1 CL_Verify_Abstract_1 CLT_Verify_Shift CLT_Term_Syntax
  CLT_Verify_Denote_VClosed CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Denote
  CL_Verify_Denote_VClosed_1 CL3_Model_Inductives_GenRuleSyn_1 CL3_Model_Inductives_GenRuleSyn_3
  CL3_Model_Inductives_GenRuleSyn_5 CL3_Model_Inductives_GenRuleSyn_6 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_ClassRecKit_1 CL3_Model_Inductives_ClassRecKit_2
  CL3_Model_Inductives_ClassRecKit_3 CL3_Model_Inductives_ClassRecKit_4 CL3_Model_Inductives_ClassRecKit_5
  CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3
  CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6
  CL3_Model_Inductives_GenRecRules_1 CLT_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.openLamsM_scoped  Model_Inductives_GenRecRules.lean:207 *)
Theorem CL_Model_openLamsM_scoped:
  !(n:num) (e:CL_Expr) (j:num) (bs:CL_Expr list) (r:CL_Expr).
    CL_Model_openLamsM n e j = SOME (bs, r) ==>
    CL_ScB j e ==>
    (!(k:num) (b:CL_Expr). oEL k bs = SOME b ==> CL_ScB (j + k) b) /\ CL_ScB (j + n) r
Proof
  ho_match_mp_tac CL_Model_openLamsM_ind >> simp [CL_Model_openLamsM_def, oEL_def] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  rename1 `CL_Expr_instantiate1 body (CL_Expr_fvar j dom) 0` >>
  Cases_on `CL_Model_openLamsM n (CL_Expr_instantiate1 body (CL_Expr_fvar j dom) 0) (j + 1)` >>
  simp [] >> PairCases_on `x` >> simp [] >> strip_tac >> strip_tac >> gvs [] >>
  `CL_ScB j dom /\ CL_ScB (j + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar j dom) 0)` by
    (fs [CL_ScB_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def] >> conj_tac
     >- metis_tac [CL_Expr_WScoped_instantiate1]
     >> irule CL_looseBVarsBounded_instantiate1 >> simp []) >>
  res_tac >> conj_tac
  >- (Cases_on `k` >> simp [oEL_def, ADD1] >> metis_tac [])
  >> simp [ADD1]
QED

(* Lean: ConLeche.Model.readD_below'  Model_Inductives_GenRecRules.lean:246 *)
Theorem CL_Model_readD_below':
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (D:num) (e:CL_Expr).
          CL_ScB D e \/ e = CL_instInhabitedExpr ==>
          0 < D ==>
          CL_Term_Term_bvarsBelow D
            (CL_Option_getD (CL_Verify_denote m env phi D e) CL_Term_instInhabitedTerm)))
Proof
  rpt strip_tac >>
  Cases_on `CL_Verify_denote m env phi D e` >>
  gvs [CL_Option_getD_def, CL_Term_instInhabitedTerm_def, CL_Term_Term_bvarsBelow_def,
      CL_instInhabitedExpr_def, Once CL_Verify_denote_def, CL_ScB_def] >>
  metis_tac [CL_Model_bvarsBelow_of_reading]
QED

(* Lean: ConLeche.Model.readLamBs_below  Model_Inductives_GenRecRules.lean:260 *)
Theorem CL_Model_readLamBs_below:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (j:num) (bs:CL_Expr list).
          (!(k:num) (b:CL_Expr). oEL k bs = SOME b ==> CL_ScB (j + k) b) ==>
          0 < j ==>
          CL_Semantics_DomsBelow j (CL_Model_readLamBs m env phi j bs)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> qid_spec_tac `j` >> Induct_on `bs` >>
  simp [CL_Model_readLamBs_def, CL_Semantics_DomsBelow_def] >>
  rpt strip_tac
  >- (`CL_ScB j h` by
        (qpat_x_assum `!k b. oEL k (h::bs) = SOME b ==> _`
           (qspecl_then [`0`, `h`] mp_tac) >> simp [oEL_def]) >>
      metis_tac [CL_Model_readD_below'])
  >> first_x_assum irule >> simp [] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!k b. oEL k (h::bs) = SOME b ==> _`
    (qspecl_then [`SUC k`, `b`] mp_tac) >> simp [oEL_def] >>
  `j + SUC k = j + 1 + k` by decide_tac >> simp []
QED

(* Lean: ConLeche.Model.DomsBelow.mono  Model_Inductives_GenRecRules.lean:271 *)
Theorem CL_Model_DomsBelow_mono:
  !(ds:CL_Term_Term list) (k:num) (k':num).
    k <= k' ==> CL_Semantics_DomsBelow k ds ==> CL_Semantics_DomsBelow k' ds
Proof
  Induct_on `ds` >> simp [CL_Semantics_DomsBelow_def] >> rpt strip_tac
  >- metis_tac [CL_Term_Term_bvarsBelow_mono]
  >> `k + 1 <= k' + 1` by decide_tac >> metis_tac []
QED

(* Lean: ConLeche.Model.genIhAV_below  Model_Inductives_GenRecRules.lean:276 *)
Theorem CL_Model_genIhAV_below:
  !(KK:num) (rP:num) (D:num) (q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))).
    0 < KK ==>
    rP <= D ==>
    CL_Semantics_DomsBelow D (FST (SND q)) ==>
    (!(e:CL_Term_Term).
       MEM e (FST (SND (SND q)) ++ [SND (SND (SND q))]) ==>
       CL_Term_Term_bvarsBelow (D + LENGTH (FST (SND q))) e) ==>
    CL_Term_Term_bvarsBelow (KK + D) (CL_Model_genIhAV KK rP D q)
Proof
  rpt strip_tac >> simp [CL_Model_genIhAV_def] >>
  irule CL_Semantics_mkLamsAV_below >> conj_tac
  >- (irule CL_Model_DomsBelow_mono >> qexists_tac `D` >> simp []) >>
  irule CL_Semantics_VExprAux_bvarsBelow_mkAppN >>
  simp [CL_Term_Term_bvarsBelow_def, MEM_APPEND] >>
  rpt gen_tac >> strip_tac
  >- (gvs [CL_Semantics_prefVarsAV_def, MEM_MAP, MEM_COUNT_LIST, CL_Term_Term_bvarsBelow_def] >>
      decide_tac) >>
  irule CL_Term_Term_bvarsBelow_mono >> qexists_tac `D + LENGTH (FST (SND q))` >> simp [] >> fs [MEM_APPEND]
QED
