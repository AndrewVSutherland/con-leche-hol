Theory CL3_Model_Inductives_BlockData_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Env CLT_SetTheory_Core
  CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel CLT_Verify_Denote CLT_Verify_Denote_Lemmas
  CLT_Verify_Denote_VClosed CLT_Semantics_Tower_TowerKit CL3_Model_Inductives_SumKit_1
  CL3_Model_Inductives_SumKit_2 CL3_Model_Inductives_SumKit_3 CL3_Model_Inductives_SumKit_4
  CL3_Model_Inductives_SumKit_5 CL3_Model_Inductives_SumKit_6 CL3_Model_Inductives_SumKit_7
  CL3_Model_Inductives_SumKit_8 CL3_Model_Inductives_SumKit_9 CL3_Model_Inductives_StructRecKit_1
  CL3_Model_Inductives_StructRecKit_2 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockCtorDataI  Model_Inductives_BlockData.lean:36 *)
Definition CL_Model_BlockCtorDataI_def:
  CL_Model_BlockCtorDataI (L:'V CL_SetTheory_ops) (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (TT:CL_Name)
    (lps:CL_Name list)
    (cvC:CL_ConstantVal)
    (nP:num)
    (nF:num)
    (nIdx:num)
    (resSort:CL_Level)
    (isProp:bool)
    (large:bool)
    (idxArgs:CL_Expr list)
    (ds:(CL_Name -> num) -> CL_Term_Term list)
    (Es:(CL_Name -> num) -> CL_Term_Term list)
    (srcs:num option list)
    (fvsP:CL_Expr list)
    (xFvs:CL_Expr list)
    (xrest:CL_Expr) <=>
    CL_Model_CtorDataI L env m TT lps cvC nP nF nIdx resSort isProp large idxArgs ds Es srcs /\
    (?(crest:CL_Expr).
       CL_openPisAtFvars nP cvC.type 0 = SOME (fvsP, crest) /\
       CL_openPisAtFvars nF crest nP = SOME (xFvs, xrest)) /\
    LENGTH xFvs = nF /\
    LENGTH fvsP = nP /\
    (!(k:num) (x:CL_Expr). oEL k xFvs = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar (nP + k) ty)) /\
    (!(k:num) (x:CL_Expr). oEL k fvsP = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar k ty)) /\
    idxArgs = DROP nP (CL_Expr_getAppArgs xrest) /\
    (!(psi:CL_Name -> num) (i:num) (x:CL_Expr).
       oEL i xFvs = SOME x ==>
       CL_Verify_denote m env psi (nP + i) (CL_Expr_fvarTypeD x) =
         SOME (CL_List_getD (ds psi) (nP + i) CL_Term_instInhabitedTerm)) /\
    xrest = CL_Expr_mkAppN (CL_Expr_const TT (MAP CL_Level_param lps)) (fvsP ++ idxArgs)
End

(* Lean: ConLeche.Model.denoteSpine_params  Model_Inductives_BlockData.lean:70 *)
Theorem CL_Model_denoteSpine_params:
  !(env:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (phi:CL_Name -> num) (D:num) (fvsP:CL_Expr list) (nP:num).
    LENGTH fvsP = nP ==>
    (!(k:num) (x:CL_Expr). oEL k fvsP = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar k ty)) ==>
    CL_Verify_DenoteSpine acval env phi D fvsP (CL_Model_paramBvarsAt nP D)
Proof
  rpt strip_tac >>
  qspecl_then [‘env’, ‘phi’, ‘acval’, ‘D’, ‘fvsP’, ‘0’] mp_tac
    CL_Model_denoteSpine_fvars >>
  simp [CL_Model_paramBvarsAt_def]
QED

(* Lean: ConLeche.Model.bvarsBelow_mkPisAV_inv  Model_Inductives_BlockData.lean:87 *)
Theorem CL_Model_bvarsBelow_mkPisAV_inv:
  !(k:num) (ds:CL_Term_Term list) (b:CL_Term_Term).
    CL_Term_Term_bvarsBelow k (CL_Semantics_mkPisAV ds b) ==>
    CL_Semantics_DomsBelow k ds /\ CL_Term_Term_bvarsBelow (k + LENGTH ds) b
Proof
  Induct_on ‘ds’ >> simp [CL_Semantics_mkPisAV_def,
    CL_Semantics_DomsBelow_def, CL_Term_Term_bvarsBelow_def] >>
  rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [‘k + 1’, ‘b’] mp_tac) >>
  ‘k + SUC (LENGTH ds) = k + 1 + LENGTH ds’ by decide_tac >>
  simp []
QED

(* Lean: ConLeche.Model.openPisAtFvars_constsResolve  Model_Inductives_BlockData.lean:100 *)
Theorem CL_Model_openPisAtFvars_constsResolve:
  !(env0:CL_Env) (n:num) (e:CL_Expr) (d:num) (fvs:CL_Expr list) (oo:CL_Expr).
    CL_Expr_constsResolve env0 e ==>
    CL_openPisAtFvars n e d = SOME (fvs, oo) ==>
    (!(x:CL_Expr). MEM x fvs ==> CL_Expr_constsResolve env0 x) /\ CL_Expr_constsResolve env0 oo
Proof
  gen_tac >> Induct_on ‘n’ >- simp [CL_openPisAtFvars_def] >>
  Cases_on ‘e’ >> simp [CL_openPisAtFvars_def] >>
  rw [AllCaseEqs(), CL_Expr_constsResolve_def] >>
  qmatch_asmsub_abbrev_tac ‘CL_openPisAtFvars n opened _ = _’ >>
  ‘CL_Expr_constsResolve env0 opened’
    by simp [Abbr ‘opened’, CL_Expr_constsResolve_instantiate1] >>
  gvs [MEM, CL_Expr_constsResolve_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.Expr.constsResolve_of_mem_getAppArgs  Model_Inductives_BlockData.lean:128 *)
Theorem CL_Model_Expr_constsResolve_of_mem_getAppArgs:
  !(env0:CL_Env) (e:CL_Expr) (a:CL_Expr).
    CL_Expr_constsResolve env0 e ==> MEM a (CL_Expr_getAppArgs e) ==> CL_Expr_constsResolve env0 a
Proof
  gen_tac >> Induct_on ‘e’ >>
  simp [CL_Expr_getAppArgs_def, CL_Expr_constsResolve_def, MEM_APPEND] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.BlockCtorDataI.idxArgs_resolve  Model_Inductives_BlockData.lean:148 *)
Theorem CL_Model_BlockCtorDataI_idxArgs_resolve:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(TT:CL_Name) (lps:CL_Name list) (cvC:CL_ConstantVal) (nP:num) (nF:num) (nIdx:num) (resSort:CL_Level) (isProp:bool) (large:bool) (idxArgs:CL_Expr list) (ds:(CL_Name -> num) -> CL_Term_Term list) (Es:(CL_Name -> num) -> CL_Term_Term list) (srcs:num option list) (fvsP:CL_Expr list) (xFvs:CL_Expr list) (xrest:CL_Expr).
          CL_Model_BlockCtorDataI L env m TT lps cvC nP nF nIdx resSort isProp large idxArgs ds Es srcs fvsP
            xFvs
            xrest ==>
          (!(env0:CL_Env).
             CL_Expr_constsResolve env0 cvC.type ==>
             (!(e:CL_Expr). MEM e idxArgs ==> CL_Expr_constsResolve env0 e))))
Proof
  rpt strip_tac >>
  qpat_x_assum
    ‘CL_Model_BlockCtorDataI L env m TT lps cvC nP nF nIdx resSort isProp large idxArgs ds Es srcs fvsP xFvs xrest’
    (strip_assume_tac o REWRITE_RULE [CL_Model_BlockCtorDataI_def]) >>
  qpat_x_assum ‘xrest = CL_Expr_mkAppN _ _’ (K ALL_TAC) >>
  ‘CL_Expr_constsResolve env0 crest’
    by (qspecl_then [‘env0’, ‘nP’, ‘cvC.type’, ‘0’, ‘fvsP’, ‘crest’] mp_tac
          CL_Model_openPisAtFvars_constsResolve >> simp []) >>
  ‘CL_Expr_constsResolve env0 xrest’
    by (qspecl_then [‘env0’, ‘nF’, ‘crest’, ‘nP’, ‘xFvs’, ‘xrest’] mp_tac
          CL_Model_openPisAtFvars_constsResolve >> simp []) >>
  ‘MEM e (CL_Expr_getAppArgs xrest)’ by
    (qpat_x_assum ‘idxArgs = _’ SUBST_ALL_TAC >>
     qpat_x_assum ‘MEM e (DROP nP _)’ (ACCEPT_TAC o MATCH_MP MEM_DROP_IMP)) >>
  qspecl_then [‘env0’, ‘xrest’, ‘e’] mp_tac
    CL_Model_Expr_constsResolve_of_mem_getAppArgs >> simp []
QED
