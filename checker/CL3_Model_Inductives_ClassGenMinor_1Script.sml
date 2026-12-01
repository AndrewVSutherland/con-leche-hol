Theory CL3_Model_Inductives_ClassGenMinor_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CLT_SetTheory_Derive_Pt CLT_SetTheory_Core CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_Inductives_ClassRead CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.shiftE_consList  Model_Inductives_ClassGenMinor.lean:88 *)
Theorem CL_Model_shiftE_consList:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (k:num) (ys:'V list) (zs:'V list) (rho:num -> 'V).
       LENGTH ys = k ==>
       n <= LENGTH zs ==>
       CL_Semantics_shiftE n k (CL_Semantics_consList ys (CL_Semantics_consList zs rho)) =
         CL_Semantics_consList ys (CL_Semantics_consList (TAKE (LENGTH zs - n) zs) rho))
Proof
  rpt strip_tac >> qpat_x_assum `LENGTH ys = k` (SUBST_ALL_TAC o SYM) >>
  simp [FUN_EQ_THM, CL_Semantics_shiftE_def] >> gen_tac >>
  rename1 `(if i < LENGTH ys then _ else _) = _` >> IF_CASES_TAC
  >- metis_tac [CL_Semantics_consList_getD_of_lt]
  >> `n + i = (i - LENGTH ys + n) + LENGTH ys` by intLib.ARITH_TAC
  >> pop_assum (fn th => CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV th))))
  >> `i = (i - LENGTH ys) + LENGTH ys` by intLib.ARITH_TAC
  >> pop_assum (fn th => CONV_TAC (RAND_CONV (RAND_CONV (REWR_CONV th))))
  >> PURE_REWRITE_TAC [CL_Semantics_consList_apply_add]
  >> `LENGTH (DROP (LENGTH zs - n) zs) = n` by
       (simp [] >> intLib.ARITH_TAC)
  >> `CL_Semantics_consList zs rho =
        CL_Semantics_consList (DROP (LENGTH zs - n) zs)
          (CL_Semantics_consList (TAKE (LENGTH zs - n) zs) rho)` by
       metis_tac [CL_Semantics_consList_append, TAKE_DROP]
  >> metis_tac [CL_Semantics_consList_apply_add]
QED

(* Lean: ConLeche.Model.shiftE_zero_consList  Model_Inductives_ClassGenMinor.lean:111 *)
Theorem CL_Model_shiftE_zero_consList:
  !(n:num) (ys:'V list) (sigma:num -> 'V).
    LENGTH ys = n ==> CL_Semantics_shiftE n 0 (CL_Semantics_consList ys sigma) = sigma
Proof
  rw [FUN_EQ_THM, CL_Semantics_shiftE_def] >>
  metis_tac [CL_Semantics_consList_apply_add, ADD_COMM]
QED

(* Lean: ConLeche.Model.take_append_of_le  Model_Inductives_ClassGenMinor.lean:120 *)
Theorem CL_Model_take_append_of_le:
  !(xs:'V list) (ys:'V list) (n:num). n <= LENGTH xs ==> TAKE n (xs ++ ys) = TAKE n xs
Proof
  metis_tac [listTheory.TAKE_APPEND1]
QED

(* Lean: ConLeche.Model.classMotPos  Model_Inductives_ClassGenMinor.lean:132 *)
Definition CL_Model_classMotPos_def:
  (CL_Model_classMotPos : CL_ClassGen -> num -> num) (g:CL_ClassGen) (t:num) =
    g.nP +
      CL_Option_getD (CL_ClassRead_motiveSlot (<| slots := g.slots ; recCls := [] |> : CL_ClassRead) t) 0
End
