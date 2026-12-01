Theory CL3_Model_Inductives_TargetIhSlot_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Prelude CLT_Kernel_ExprOps CLT_Verify_Shift CL_Semantics_Interp_1 CLT_Term_Syntax CL_Semantics_Sat_1
  CL_Kernel_ExprOps_1 CLT_Kernel_Name CLT_Semantics_Interp CL_Model_WellDenotedTransport_1 CLT_Term_Subst
  CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Model_Currency
  CLT_Verify_Denote CLT_SetTheory_Derive_Pt CL3_Model_Inductives_BlockRecRule_1 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_TargetRecRead_1 CL3_Model_Inductives_TargetRecRead_2
  CL3_Model_Inductives_TargetRecRead_3 CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2
  CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5
  CL3_Semantics_Tower_BlockRecTower_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.leaf_lt_of_mem  Model_Inductives_TargetIhSlot.lean:52 *)
Theorem CL_Model_leaf_lt_of_mem:
  !(B:num) (L:CL_Expr list).
    CL_Model_FvarList B L ==>
    (!(ty:CL_Expr).
       (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves ty) ==> MEM (CL_Expr_fvar (FST l) (SND l)) L) ==>
       (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves ty) ==> FST l < B))
Proof
  rw [CL_Model_FvarList_def] >>
  metis_tac [CL_Expr_WScoped_def]
QED

(* Lean: ConLeche.Model.walkCtx_consLifted  Model_Inductives_TargetIhSlot.lean:60 *)
Theorem CL_Model_walkCtx_consLifted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envT:CL_Env) (mT:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envT mT ==>
       (!(phi:CL_Name -> num).
          (!(n:CL_Name) (psi:CL_Name -> num) (m:num) (k:num). CL_Term_Term_liftN m (mT n psi) k = mT n psi) ==>
          (!(B:num) (n:num) (Li:CL_Expr list) (L1:CL_Expr list).
             CL_Model_FvarList B L1 ==>
             (!(Deltai:CL_Term_Term list) (Delta:CL_Term_Term list) (vs:'V list) (rho:num -> 'V).
                CL_Model_WalkCtx L envT mT phi (B + n) (CL_Semantics_consList vs rho) (Deltai ++ Delta)
                  (Li ++ L1) ==>
                LENGTH Deltai = n ==>
                LENGTH vs = n ==>
                (!(ty:CL_Expr).
                   (!(l:num # CL_Expr).
                      MEM l (CL_Expr_fvarLeaves ty) ==> MEM (CL_Expr_fvar (FST l) (SND l)) L1) ==>
                   CL_Expr_looseBVarsBounded 0 ty ==>
                   CL_Verify_ConstsBound envT ty ==>
                   (!(TT:CL_Term_Term).
                      CL_Verify_denote mT envT phi B ty = SOME TT ==>
                      (!(sigma:num -> 'V).
                         CL_Semantics_Sat L Delta sigma ==> CL_Model_WellDenotedTy L sigma TT) ==>
                      (!(v:'V).
                         L.Mem v (CL_Semantics_interp L rho TT) ==>
                         CL_Model_WalkCtx L envT mT phi (B + n + 1)
                           (CL_Semantics_cons v (CL_Semantics_consList vs rho))
                           (CL_Term_Term_liftN n TT 0 :: (Deltai ++ Delta))
                           (CL_Expr_fvar (B + n) ty :: (Li ++ L1)))))))))
Proof
  rpt strip_tac >>
  `!l. MEM l (CL_Expr_fvarLeaves ty) ==> FST l < B` by
    (rpt strip_tac >> irule CL_Model_leaf_lt_of_mem >> metis_tac []) >>
  `CL_Verify_denote mT envT phi (B + n) ty = SOME (CL_Term_Term_liftN n TT 0)` by
    (qspecl_then [`mT`,`envT`,`phi`] mp_tac CL_Model_denote_open_deepen >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`n`,`B`,`ty`,`0`,`[]`,`[]`] mp_tac) >>
     simp [CL_Model_LocList_nil, CL_Expr_instantiateList_nil]) >>
  `!sigma. CL_Semantics_Sat L (Deltai ++ Delta) sigma ==>
      CL_Model_WellDenotedTy L sigma (CL_Term_Term_liftN n TT 0)` by
    (rpt strip_tac >>
     qpat_x_assum `LENGTH Deltai = n` (SUBST_ALL_TAC o SYM) >>
     simp [CL_Model_WellDenotedTy_liftN, CL_Semantics_shiftE_zero] >>
     qspecl_then [`L`,`Deltai ++ Delta`,`sigma`] mp_tac CL_Semantics_Sat_drop >>
     simp [] >> disch_then (qspec_then `LENGTH Deltai` mp_tac) >>
     simp [DROP_APPEND] >> metis_tac []) >>
  `CL_Semantics_interp L (CL_Semantics_consList vs rho)
      (CL_Term_Term_liftN n TT 0) = CL_Semantics_interp L rho TT` by
    (qpat_x_assum `LENGTH vs = n` (SUBST_ALL_TAC o SYM) >>
     simp [CL_Semantics_interp_liftN_consList]) >>
  irule CL_Model_WalkCtx_cons >> simp [MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.ihDomsLifted  Model_Inductives_TargetIhSlot.lean:92 *)
Definition CL_Model_ihDomsLifted_def:
  (CL_Model_ihDomsLifted : CL_Term_Term list -> CL_Term_Term list) (Ts:CL_Term_Term list) =
    MAP (\(r:num). CL_Term_Term_liftN r (CL_List_getD Ts r CL_Term_instInhabitedTerm) 0)
      (COUNT_LIST (LENGTH Ts))
End

(* Lean: ConLeche.Model.ihFvarsAt  Model_Inductives_TargetIhSlot.lean:97 *)
Definition CL_Model_ihFvarsAt_def:
  (CL_Model_ihFvarsAt : num -> CL_Expr list -> CL_Expr list) (B:num) (tys:CL_Expr list) =
    MAP (\(r:num). CL_Expr_fvar (B + r) (CL_List_getD tys r CL_instInhabitedExpr)) (COUNT_LIST (LENGTH tys))
End

(* Lean: ConLeche.Model.walkCtx_ihs  Model_Inductives_TargetIhSlot.lean:101 *)
Theorem CL_Model_walkCtx_ihs:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envT:CL_Env) (mT:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envT mT ==>
       (!(phi:CL_Name -> num).
          (!(n:CL_Name) (psi:CL_Name -> num) (m:num) (k:num). CL_Term_Term_liftN m (mT n psi) k = mT n psi) ==>
          (!(B:num) (L1:CL_Expr list).
             CL_Model_FvarList B L1 ==>
             (!(Delta:CL_Term_Term list) (rho:num -> 'V).
                CL_Model_WalkCtx L envT mT phi B rho Delta L1 ==>
                (!(tys:CL_Expr list) (Ts:CL_Term_Term list) (vals:'V list).
                   LENGTH tys = LENGTH Ts ==>
                   LENGTH vals = LENGTH Ts ==>
                   (!(r:num).
                      r < LENGTH Ts ==>
                      (!(l:num # CL_Expr).
                         MEM l (CL_Expr_fvarLeaves (CL_List_getD tys r CL_instInhabitedExpr)) ==>
                         MEM (CL_Expr_fvar (FST l) (SND l)) L1) /\
                      CL_Expr_looseBVarsBounded 0 (CL_List_getD tys r CL_instInhabitedExpr) /\
                      CL_Verify_ConstsBound envT (CL_List_getD tys r CL_instInhabitedExpr) /\
                      CL_Verify_denote mT envT phi B (CL_List_getD tys r CL_instInhabitedExpr) =
                        SOME (CL_List_getD Ts r CL_Term_instInhabitedTerm) /\
                      (!(sigma:num -> 'V).
                         CL_Semantics_Sat L Delta sigma ==>
                         CL_Model_WellDenotedTy L sigma (CL_List_getD Ts r CL_Term_instInhabitedTerm)) /\
                      L.Mem (CL_List_getD vals r (CL_SetTheory_pt L))
                        (CL_Semantics_interp L rho (CL_List_getD Ts r CL_Term_instInhabitedTerm))) ==>
                   CL_Model_WalkCtx L envT mT phi (B + LENGTH Ts) (CL_Semantics_consList vals rho)
                     (REVERSE (CL_Model_ihDomsLifted Ts) ++ Delta)
                     (REVERSE (CL_Model_ihFvarsAt B tys) ++ L1))))))
Proof
  rpt strip_tac >>
  `!n. n <= LENGTH Ts ==>
     CL_Model_WalkCtx L envT mT phi (B + n) (CL_Semantics_consList (TAKE n vals) rho)
       (REVERSE (MAP (\r. CL_Term_Term_liftN r (CL_List_getD Ts r CL_Term_instInhabitedTerm) 0)
                     (COUNT_LIST n)) ++ Delta)
       (REVERSE (MAP (\r. CL_Expr_fvar (B + r) (CL_List_getD tys r CL_instInhabitedExpr))
                     (COUNT_LIST n)) ++ L1)` by
    (Induct_on `n` >- simp [COUNT_LIST_SNOC, CL_Semantics_consList_nil] >>
     strip_tac >>
     `n < LENGTH Ts /\ n <= LENGTH Ts /\ n < LENGTH vals /\ n <= LENGTH vals` by decide_tac >>
     qpat_x_assum `n <= LENGTH Ts ==> CL_Model_WalkCtx _ _ _ _ _ _ _ _`
       mp_tac >> simp [] >> strip_tac >>
     qpat_x_assum `!r. r < LENGTH Ts ==> _` (qspec_then `n` mp_tac) >>
     simp [] >> strip_tac >>
     `TAKE (SUC n) vals = SNOC (CL_List_getD vals n (CL_SetTheory_pt L)) (TAKE n vals)` by
       simp [ADD1, TAKE_EL_SNOC, CL_List_getD_def, oEL_THM, CL_Option_getD_def] >>
     simp [COUNT_LIST_SNOC, MAP_SNOC, REVERSE_SNOC, REVERSE_APPEND, SNOC_APPEND,
           CL_Semantics_consList_append, CL_Semantics_consList_cons, CL_Semantics_consList_nil] >>
     REWRITE_TAC [ADD1, ADD_ASSOC] >> irule CL_Model_walkCtx_consLifted >>
     simp [LENGTH_COUNT_LIST] >> metis_tac []) >>
  first_x_assum (qspec_then `LENGTH Ts` mp_tac) >>
  fs [CL_Model_ihDomsLifted_def, CL_Model_ihFvarsAt_def, TAKE_LENGTH_TOO_LONG]
QED

(* Lean: ConLeche.Model.constsBound_of_instantiate1  Model_Inductives_TargetIhSlot.lean:153 *)
Theorem CL_Model_constsBound_of_instantiate1:
  !(env0:CL_Env) (v:CL_Expr) (e:CL_Expr) (k:num).
    CL_Verify_ConstsBound env0 (CL_Expr_instantiate1 e v k) ==> CL_Verify_ConstsBound env0 e
Proof
  rpt gen_tac >> qid_spec_tac `k` >> Induct_on `e` >>
  simp [CL_Expr_instantiate1_def, CL_Verify_constsBound_bvar,
        CL_Verify_constsBound_app, CL_Verify_constsBound_lam,
        CL_Verify_constsBound_forallE, CL_Verify_constsBound_letE,
        CL_Verify_constsBound_proj] >> metis_tac []
QED
