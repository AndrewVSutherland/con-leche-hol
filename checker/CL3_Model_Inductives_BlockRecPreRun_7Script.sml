Theory CL3_Model_Inductives_BlockRecPreRun_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax CLT_Prelude
  CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_SetTheory_Core CLT_Kernel_CoreDefs CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CL_Verify_Denote_IndFrame_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.spineFit_of_getD  Model_Inductives_BlockRecPreRun.lean:532 *)
Theorem CL_Model_spineFit_of_getD:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(sigma:num -> 'V) (Ds:CL_Term_Term list) (ass:'V list).
       LENGTH ass = LENGTH Ds ==>
       (!(r:num).
          r < LENGTH Ds ==>
          L.Mem (CL_List_getD ass r (CL_SetTheory_pt L))
            (CL_Semantics_interp L (CL_Semantics_consList (TAKE r ass) sigma)
               (CL_List_getD Ds r CL_Term_instInhabitedTerm))) ==>
       CL_Semantics_SpineFit L sigma Ds ass)
Proof
  gen_tac >> disch_tac >> rpt gen_tac >>
  qid_spec_tac `ass` >> qid_spec_tac `sigma` >>
  Induct_on `Ds` >> rpt gen_tac >> Cases_on `ass` >>
  simp [CL_Semantics_SpineFit_def] >> rpt disch_tac >>
  rename1 `L.Mem a _ /\ CL_Semantics_SpineFit L (CL_Semantics_cons a sigma) Ds ass` >>
  conj_tac
  >- (qpat_x_assum `!r. _` (qspec_then `0` mp_tac) >>
      simp [CL_List_getD_def, CL_Option_getD_def, oEL_def,
        CL_Semantics_consList_def]) >>
  qpat_x_assum `!sigma ass. _` (qspecl_then [`CL_Semantics_cons a sigma`, `ass`] mp_tac) >>
  simp [] >> disch_then irule >> rpt strip_tac >>
  qpat_x_assum `!r. _` (qspec_then `SUC r` mp_tac) >>
  simp [CL_List_getD_def, oEL_def, TAKE_def, CL_Semantics_consList_def]
QED

Theorem blockOpenPis_step[local]:
  CL_openPisAtFvars (SUC n) e d = SOME (FF, o') ==>
  ?dom b tail. e = CL_Expr_forallE dom b /\
    FF = CL_Expr_fvar d dom :: tail /\
    CL_openPisAtFvars n (CL_Expr_instantiate1 b (CL_Expr_fvar d dom) 0)
      (d + 1) = SOME (tail, o')
Proof
  Cases_on `e` >> simp [CL_openPisAtFvars_def, AllCaseEqs()] >> metis_tac []
QED

(* Lean: ConLeche.Model.openPisAtFvars_split  Model_Inductives_BlockRecPreRun.lean:606 *)
Theorem CL_Model_openPisAtFvars_split:
  !(n:num) (m:num) (e:CL_Expr) (d:num) (FF:CL_Expr list) (o':CL_Expr).
    CL_openPisAtFvars (n + m) e d = SOME (FF, o') ==>
    (?(fvs:CL_Expr list) (fvs':CL_Expr list) (oo:CL_Expr).
       CL_openPisAtFvars n e d = SOME (fvs, oo) /\
       CL_openPisAtFvars m oo (d + n) = SOME (fvs', o') /\
       FF = fvs ++ fvs')
Proof
  Induct_on `n`
  >- (simp [CL_openPisAtFvars_def] >> metis_tac []) >>
  PURE_REWRITE_TAC [ADD_CLAUSES] >> rpt gen_tac >>
  disch_then (strip_assume_tac o MATCH_MP blockOpenPis_step) >>
  qpat_x_assum `!m e d FF o'. _` (drule_then strip_assume_tac) >>
  gvs [] >>
  rename1 `CL_openPisAtFvars n (CL_Expr_instantiate1 b (CL_Expr_fvar d dom) 0)
    (d + 1) = SOME (pre, mid)` >>
  rename1 `CL_openPisAtFvars m mid _ = SOME (post, o')` >>
  qexistsl_tac [`CL_Expr_fvar d dom :: pre`, `post`, `mid`] >>
  simp [CL_openPisAtFvars_def, ADD_CLAUSES] >>
  `SUC (d + n) = d + 1 + n` by decide_tac >> simp []
QED

(* Lean: ConLeche.Model.openPisAtFvars_prefix_getElem  Model_Inductives_BlockRecPreRun.lean:632 *)
Theorem CL_Model_openPisAtFvars_prefix_getElem:
  !(n:num) (N:num) (e:CL_Expr) (d:num) (FF:CL_Expr list) (fvs:CL_Expr list) (oo:CL_Expr) (o':CL_Expr).
    n <= N ==>
    CL_openPisAtFvars N e d = SOME (FF, o') ==>
    CL_openPisAtFvars n e d = SOME (fvs, oo) ==>
    (!(l:num). l < n ==> oEL l FF = oEL l fvs)
Proof
  rpt gen_tac >> disch_then (strip_assume_tac o REWRITE_RULE [LESS_EQ_EXISTS]) >>
  gvs [] >>
  disch_then (strip_assume_tac o MATCH_MP CL_Model_openPisAtFvars_split) >>
  rpt strip_tac >> gvs [] >>
  rename1 `oEL l (fvs ++ fvs') = oEL l fvs` >>
  `LENGTH fvs = n` by metis_tac [CL_Verify_openPisAtFvars_length] >>
  `l < LENGTH fvs` by simp [] >>
  `l < LENGTH (fvs ++ fvs')` by (simp [] >> decide_tac) >>
  simp [oEL_THM, EL_APPEND_EQN]
QED
