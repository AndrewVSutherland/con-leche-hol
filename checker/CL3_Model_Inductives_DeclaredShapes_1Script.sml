Theory CL3_Model_Inductives_DeclaredShapes_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Term_Subst CL_Verify_Denote_Inst_1 CLT_SetTheory_Derive_Pt CLT_Semantics_Interp
  CLT_SetTheory_Derive_Graphs CLT_Semantics_Sat CLT_SetTheory_Core CLT_Kernel_CoreDefs CLT_Kernel_Basis_Names
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CL_Kernel_Name_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.liftN_closed  Model_Inductives_DeclaredShapes.lean:65 *)
Theorem CL_Model_liftN_closed:
  !(x:CL_Term_Term).
    (!(k:num). CL_Term_Term_liftN 1 x k = x) ==> (!(n:num) (k:num). CL_Term_Term_liftN n x k = x)
Proof
  gen_tac >> strip_tac >> Induct >> simp [CL_Term_Term_liftN_zero] >>
  gen_tac >>
  mp_tac (Q.SPECL [`x`, `1`, `n`, `k`] CL_Term_Term_liftN_liftN) >>
  simp [ADD_CLAUSES, GSYM ADD1]
QED

(* Lean: ConLeche.Model.LfpDatum.holeSlots  Model_Inductives_DeclaredShapes.lean:76 *)
Definition CL_Model_LfpDatum_holeSlots_def:
  (CL_Model_LfpDatum_holeSlots : num -> num -> num -> bool) (k:num) (lo:num) (i:num) <=>
    lo <= i /\ i < lo + k
End

(* Lean: ConLeche.Model.LfpDatum.fieldSlot  Model_Inductives_DeclaredShapes.lean:79 *)
Definition CL_Model_LfpDatum_fieldSlot_def:
  (CL_Model_LfpDatum_fieldSlot : num -> num -> num -> bool) (l:num) (l':num) (i:num) <=> i = l' - 1 - l
End

(* Lean: ConLeche.Model.DeclaredFieldShapes  Model_Inductives_DeclaredShapes.lean:86 *)
Definition CL_Model_DeclaredFieldShapes_def:
  CL_Model_DeclaredFieldShapes (L:'V CL_SetTheory_ops) (k:num) (nP:num) (w:num) (nIdxOf:num -> num)
    (leaf:num -> CL_Term_Term)
    (Deltap:CL_Term_Term list)
    (FF:CL_Term_Term list)
    (SS:CL_Term_Term list) <=>
    LENGTH FF = LENGTH SS /\
    (!(rho:num -> 'V).
       CL_Semantics_Sat L Deltap rho ==>
       (!(hs:'V list).
          LENGTH hs = k ==>
          (!(t:num).
             t < k ==>
             CL_List_getD hs t (CL_SetTheory_pt L) =
               FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho (leaf t))
                 (CL_Semantics_frameIdx nP rho)) ==>
          (!(l:num).
             l < LENGTH FF ==>
             (!(ass:'V list).
                LENGTH ass = l ==>
                CL_Semantics_SpineFit L rho (TAKE l SS) ass ==>
                CL_Semantics_interp L (CL_Semantics_consList ass (CL_Semantics_consList hs rho))
                  (CL_List_getD FF l CL_Term_instInhabitedTerm) =
                  CL_Semantics_interp L (CL_Semantics_consList ass rho)
                    (CL_List_getD SS l CL_Term_instInhabitedTerm)))))
End

(* Lean: ConLeche.Model.DeclaredFieldShapes.congr_leaf  Model_Inductives_DeclaredShapes.lean:102 *)
Theorem CL_Model_DeclaredFieldShapes_congr_leaf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (nP:num) (w:num) (nIdxOf:num -> num) (leaf:num -> CL_Term_Term) (leaf':num -> CL_Term_Term) (Deltap:CL_Term_Term list) (FF:CL_Term_Term list) (SS:CL_Term_Term list).
       CL_Model_DeclaredFieldShapes L k nP w nIdxOf leaf Deltap FF SS ==>
       (!(t:num). t < k ==> leaf t = leaf' t) ==>
       CL_Model_DeclaredFieldShapes L k nP w nIdxOf leaf' Deltap FF SS)
Proof
  rw [CL_Model_DeclaredFieldShapes_def] >>
  first_x_assum (qspecl_then [`rho`, `hs`] mp_tac) >>
  simp [] >> disch_then irule >>
  rw [] >> first_x_assum (qspec_then `t` mp_tac) >> simp []
QED

(* Lean: ConLeche.Model.Expr.readsAt_of_nestOcc  Model_Inductives_DeclaredShapes.lean:119 *)
Theorem CL_Model_Expr_readsAt_of_nestOcc:
  !(names:CL_Name list) (lo:num) (hi:num) (env:CL_Env).
    (CL_natLitSupported env ==> ~MEM CL_natZeroName names /\ ~MEM CL_natSuccName names) ==>
    (CL_strLitSupported env ==>
     ~MEM CL_stringOfListName names /\
     ~MEM CL_listNilName names /\
     ~MEM CL_listConsName names /\
     ~MEM CL_charName names /\
     ~MEM CL_charOfNatName names) ==>
    (!(e:CL_Expr).
       ~CL_Expr_nestOcc names lo hi e ==> CL_Model_Expr_ReadsAt (\(x:CL_Name). ~MEM x names) env e)
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  Induct >> simp [CL_Expr_nestOcc_def, CL_Model_Expr_ReadsAt_def] >>
  rw [] >>
  qmatch_goalsub_abbrev_tac `CL_Expr_lit lit` >> Cases_on `lit` >>
  fs [CL_Model_Expr_ReadsAt_def] >>
  strip_tac >>
  `CL_natLitSupported env` by fs [CL_strLitSupported_def] >>
  fs []
QED
