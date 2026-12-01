Theory CL3_Model_Inductives_TargetDefeqTie_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Verify_Shift CLT_Kernel_Name CL_Verify_Subst_1 CLT_Kernel_ExprOps CLT_SetTheory_Derive_Pt
  CLT_SetTheory_Core CL_Verify_Shift_1 CL_Verify_Leaves_1 CLT_Term_Syntax CLT3_Kernel_Inductives_RecCheck
  CLT_Verify_Denote_VClosed CLT_Semantics_Interp CLT_Term_Subst CLT_Semantics_Sat CLT_Kernel_Env
  CLT_Model_Env_EnvModel CL_Verify_Denote_Closed_1 CLT_Model_Currency CLT_Verify_Denote
  CLT_Semantics_WellDenoted CL_Verify_Denote_Inst_1 CL3_Model_Inductives_BlockRecRule_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_TargetIhSlot_1 CL3_Verify_Denote_ConstsBound_1
  CL3_Verify_Denote_ConstsBound_2 CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10
  CL3_Model_Inductives_TargetFrame_1 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_ContFrame_1 CL3_Model_Inductives_ContFrame_2
  CL3_Model_Inductives_ContFrame_3 CL3_Model_Inductives_TargetCallKit_1 CL3_Model_Inductives_TargetCallKit_2
  CLT_Prelude CLT3_Prelude CL3_Semantics_Tower_BlockRecTower_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.fvarList_rev_getElem  Model_Inductives_TargetDefeqTie.lean:74 *)
Theorem CL_Model_fvarList_rev_getElem:
  !(E:num) (L:CL_Expr list).
    CL_Model_FvarList E (REVERSE L) ==>
    (!(i:num) (x:CL_Expr). oEL i L = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar i ty))
Proof
  simp [CL_Model_FvarList_def, oEL_EQ_EL] >> rpt strip_tac >>
  qabbrev_tac `j = LENGTH L - 1 - i` >>
  `j < LENGTH L /\ PRE (LENGTH L - j) = i /\ LENGTH L - (j + 1) = i` by
    (simp [Abbr `j`, PRE_SUB1] >> intLib.ARITH_TAC) >>
  qpat_x_assum `!n. n < LENGTH L ==> _` (qspec_then `j` mp_tac) >>
  simp [EL_REVERSE] >> metis_tac []
QED

(* Lean: ConLeche.Model.canon_erasedEq  Model_Inductives_TargetDefeqTie.lean:84 *)
Theorem CL_Model_canon_erasedEq:
  !(pfvs:CL_Expr list).
    (!(i:num) (x:CL_Expr). oEL i pfvs = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar i ty)) ==>
    (!(a:CL_Expr). CL_Expr_fvarsBelow (LENGTH pfvs) a ==> CL_Expr_ErasedEq (CL_targetCanonParams pfvs a) a)
Proof
  gen_tac >> disch_tac >> Induct >>
  fs [CL_targetCanonParams_def, CL_Expr_replaceFVars_def,
      CL_Expr_fvarsBelow_def, CL_Expr_ErasedEq_def] >>
  rpt strip_tac >>
  rename1 `i < LENGTH pfvs` >>
  `oEL i pfvs = SOME (EL i pfvs)` by simp [oEL_EQ_EL] >>
  first_x_assum (drule_then strip_assume_tac) >>
  fs [CL_Option_getD_def, CL_Expr_ErasedEq_def]
QED

(* Lean: ConLeche.Model.canon_leaves  Model_Inductives_TargetDefeqTie.lean:144 *)
Theorem CL_Model_canon_leaves:
  !(pfvs:CL_Expr list) (a:CL_Expr).
    CL_Expr_fvarsBelow (LENGTH pfvs) a ==>
    (!(l:num # CL_Expr).
       MEM l (CL_Expr_fvarLeaves (CL_targetCanonParams pfvs a)) ==>
       (?(x:CL_Expr). MEM x pfvs /\ MEM l (CL_Expr_fvarLeaves x)))
Proof
  gen_tac >> Induct >>
  simp [CL_targetCanonParams_def, CL_Expr_replaceFVars_def,
        CL_Expr_fvarsBelow_def, CL_Expr_fvarLeaves_def] >>
  rpt strip_tac >>
  TRY (rename1 `i < LENGTH pfvs` >>
       `oEL i pfvs = SOME (EL i pfvs)` by simp [oEL_EQ_EL] >>
       qexists_tac `EL i pfvs` >> fs [CL_Option_getD_def, EL_MEM]) >>
  fs [CL_targetCanonParams_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.consList_hole  Model_Inductives_TargetDefeqTie.lean:210 *)
Theorem CL_Model_consList_hole:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(hv:'V list) (sigma:num -> 'V) (t:num).
       t < LENGTH hv ==>
       CL_Semantics_consList hv sigma (LENGTH hv - 1 - t) = CL_List_getD hv t (CL_SetTheory_pt L))
Proof
  rpt strip_tac >>
  `LENGTH hv - 1 - t < LENGTH hv /\ LENGTH hv - 1 - (LENGTH hv - 1 - t) = t` by
    (qpat_x_assum `t < LENGTH hv` mp_tac >> intLib.ARITH_TAC) >>
  `CL_Semantics_consList hv sigma (LENGTH hv - 1 - t) =
     CL_List_getD hv (LENGTH hv - 1 - (LENGTH hv - 1 - t)) (CL_SetTheory_pt L)` by
    (irule CL_Semantics_consList_getD_of_lt >> simp []) >>
  fs []
QED

(* Lean: ConLeche.Model.walkCtx_holes  Model_Inductives_TargetDefeqTie.lean:215 *)
Theorem CL_Model_walkCtx_holes:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envT:CL_Env) (mT:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envT mT ==>
       (!(phi:CL_Name -> num).
          (!(n:CL_Name) (psi:CL_Name -> num) (m:num) (k:num). CL_Term_Term_liftN m (mT n psi) k = mT n psi) ==>
          (!(D:num) (L1:CL_Expr list).
             CL_Model_FvarList D L1 ==>
             (!(sigma:num -> 'V) (Delta:CL_Term_Term list).
                CL_Model_WalkCtx L envT mT phi D sigma Delta L1 ==>
                (!(formerTys:CL_Expr list) (hv:'V list).
                   LENGTH hv = LENGTH formerTys ==>
                   (!(t:num).
                      t < LENGTH formerTys ==>
                      ~CL_Expr_hasFvar (CL_List_getD formerTys t CL_instInhabitedExpr) /\
                      CL_Expr_looseBVarsBounded 0 (CL_List_getD formerTys t CL_instInhabitedExpr) /\
                      CL_Verify_ConstsBound envT (CL_List_getD formerTys t CL_instInhabitedExpr) /\
                      (?(TT:CL_Term_Term).
                         CL_Verify_denote mT envT phi 0 (CL_List_getD formerTys t CL_instInhabitedExpr) =
                           SOME TT /\
                         (!(sigma1:num -> 'V). CL_Model_WellDenotedTy L sigma1 TT) /\
                         (!(sigma1:num -> 'V).
                            L.Mem (CL_List_getD hv t (CL_SetTheory_pt L)) (CL_Semantics_interp L sigma1 TT)))) ==>
                   (?(Delta':CL_Term_Term list).
                      CL_Model_FvarList (D + LENGTH formerTys) (REVERSE (CL_targetHoles formerTys D) ++ L1) /\
                      CL_Model_WalkCtx L envT mT phi (D + LENGTH formerTys) (CL_Semantics_consList hv sigma)
                        Delta'
                        (REVERSE (CL_targetHoles formerTys D) ++ L1)))))))
Proof
  rpt strip_tac >>
  `CL_targetHoles formerTys D = CL_Model_ihFvarsAt D formerTys` by
    simp [CL_targetHoles_def, CL_Model_ihFvarsAt_def] >>
  `!n psi k. CL_Term_Term_liftN 1 (mT n psi) k = mT n psi` by metis_tac [] >>
  qabbrev_tac `Ts = GENLIST (\r. CL_Option_getD
     (CL_Verify_denote mT envT phi 0 (CL_List_getD formerTys r CL_instInhabitedExpr))
     CL_Term_instInhabitedTerm) (LENGTH formerTys)` >>
  `LENGTH Ts = LENGTH formerTys` by simp [Abbr `Ts`] >>
  qexists_tac `REVERSE (CL_Model_ihDomsLifted Ts) ++ Delta` >>
  simp [] >> conj_tac
  >- (irule CL_Model_fvarList_ihs >> simp [] >>
      gen_tac >> simp [MEM_EL] >> disch_then (qx_choose_then `r` strip_assume_tac) >>
      `CL_List_getD formerTys r CL_instInhabitedExpr = EL r formerTys` by
        simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def] >>
      qpat_x_assum `!t. t < LENGTH formerTys ==> _` (qspec_then `r` mp_tac) >>
      simp [] >> metis_tac [CL_Expr_WScoped_of_not_hasFvar]) >>
  `D + LENGTH formerTys = D + LENGTH Ts` by simp [] >>
  pop_assum SUBST1_TAC >>
  irule CL_Model_walkCtx_ihs >> simp [] >>
  gen_tac >> disch_tac >>
  qpat_x_assum `!t. t < LENGTH formerTys ==> _` (qspec_then `r` mp_tac) >>
  simp [] >> strip_tac >>
  `CL_List_getD Ts r CL_Term_instInhabitedTerm = TT` by
    (ONCE_REWRITE_TAC [CL_List_getD_def] >>
     simp [Abbr `Ts`, oEL_THM, EL_GENLIST, CL_Option_getD_def]) >>
  `CL_Term_Term_bvarsBelow 0 TT` by
    (irule CL_Model_bvarsBelow_of_reading >>
     qexistsl_tac [`L`,`CL_List_getD formerTys r CL_instInhabitedExpr`,`envT`,`mT`,`phi`] >>
     simp [CL_Expr_WScoped_of_not_hasFvar]) >>
  `CL_Verify_denote mT envT phi D (CL_List_getD formerTys r CL_instInhabitedExpr) = SOME TT` by
    (irule CL_Verify_denote_depth_of_closed >>
     simp [CL_Semantics_liftN_eq_self_of_closed]) >>
  simp [CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar]
QED

(* Lean: ConLeche.Model.readAgree_lift  Model_Inductives_TargetDefeqTie.lean:275 *)
Theorem CL_Model_readAgree_lift:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envT:CL_Env) (mT:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envT mT ==>
       (!(phi:CL_Name -> num).
          (!(n:CL_Name) (psi:CL_Name -> num) (k:num). CL_Term_Term_liftN 1 (mT n psi) k = mT n psi) ==>
          (!(D:num) (k:num) (hvC:num -> 'V) (oo:CL_Term_Term option) (A:CL_Expr).
             CL_Expr_WScoped D A ==>
             CL_Model_ReadAgree (CL_Model_AbsAgree L k 0 hvC) oo (CL_Verify_denote mT envT phi (D + k) A) ==>
             (!(hv:'V list).
                LENGTH hv = k ==>
                (!(t:num). t < k ==> CL_List_getD hv t (CL_SetTheory_pt L) = hvC t) ==>
                (!(sigma:num -> 'V).
                   OPTION_MAP (CL_Semantics_interp L (CL_Semantics_consList hv sigma)) oo =
                     OPTION_MAP (CL_Semantics_interp L sigma) (CL_Verify_denote mT envT phi D A))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Verify_denote mT envT phi (D + k) A =
   OPTION_MAP (\a. CL_Term_Term_liftN k a 0) (CL_Verify_denote mT envT phi D A)` by
    (qpat_x_assum `!n psi k. _` (fn hl =>
       qpat_x_assum `CL_Expr_WScoped D A` (fn hs =>
         mp_tac (Q.SPEC `D + k` (MP (Q.SPECL [`D`,`A`]
           (MP (Q.SPECL [`envT`,`phi`,`mT`] CL_Verify_denote_lift) hl)) hs)))) >>
     simp [ADD_SUB2]) >>
  Cases_on `oo` >> Cases_on `CL_Verify_denote mT envT phi D A` >>
  fs [CL_Model_ReadAgree_def, CL_Model_AbsAgree_def] >>
  qpat_x_assum `LENGTH hv = k` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `!tau. _` (qspec_then `CL_Semantics_consList hv sigma` mp_tac) >>
  simp [CL_Semantics_consList_nil] >>
  impl_tac
  >- (rpt strip_tac >>
      `LENGTH hv - (t + 1) = LENGTH hv - 1 - t` by intLib.ARITH_TAC >>
      pop_assum SUBST1_TAC >>
      mp_tac (Q.SPECL [`hv`,`sigma`,`t`]
        (MP (Q.SPEC `L` CL_Model_consList_hole) (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``))) >>
      simp []) >>
  strip_tac >>
  fs [CL_Semantics_interp_liftN_consList]
QED
