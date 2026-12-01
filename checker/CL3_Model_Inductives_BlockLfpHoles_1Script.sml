Theory CL3_Model_Inductives_BlockLfpHoles_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CL_Semantics_Interp_1 CLT_SetTheory_Core CLT_Term_Subst
  CL_Semantics_Kit_1 CLT_Kernel_Name CLT_Semantics_Sat CLT_Kernel_Env CLT_Model_Env_EnvModel
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_DeclaredShapes_1 CL3_Model_Inductives_DeclaredShapes_2
  CL3_Model_Inductives_DeclaredShapes_3 CL3_Model_Inductives_DeclaredShapes_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.interp_bvarAt  Model_Inductives_BlockLfpHoles.lean:45 *)
Theorem CL_Model_interp_bvarAt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(L1:'V list) (rho:num -> 'V) (k:num).
       k < LENGTH L1 ==>
       CL_Semantics_interp L (CL_Semantics_consList L1 rho) (CL_Term_Term_bvar (LENGTH L1 - 1 - k)) =
         CL_List_getD L1 k (CL_SetTheory_pt L))
Proof
  rpt strip_tac >> simp [CL_Semantics_interp_bvar] >>
  `LENGTH L1 - 1 - k < LENGTH L1 /\ LENGTH L1 - 1 - (LENGTH L1 - 1 - k) = k`
    by intLib.ARITH_TAC >>
  drule_then (qspecl_then [`L1`, `rho`, `LENGTH L1 - 1 - k`] mp_tac)
    CL_Semantics_consList_getD_of_lt >> simp []
QED

(* Lean: ConLeche.Model.interp_liftN_consList2  Model_Inductives_BlockLfpHoles.lean:53 *)
Theorem CL_Model_interp_liftN_consList2:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(e:CL_Term_Term) (bs:'V list) (hs:'V list) (rho:num -> 'V).
       CL_Semantics_interp L (CL_Semantics_consList bs (CL_Semantics_consList hs rho))
         (CL_Term_Term_liftN (LENGTH hs) e (LENGTH bs)) =
         CL_Semantics_interp L (CL_Semantics_consList bs rho) e)
Proof
  simp [CL_Semantics_interp_liftN, CL_Semantics_shiftE_consList_len,
        CL_Semantics_shiftE_consList]
QED

(* Lean: ConLeche.Model.BlockHoleFacts  Model_Inductives_BlockLfpHoles.lean:67 *)
Definition CL_Model_BlockHoleFacts_def:
  CL_Model_BlockHoleFacts (L:'V CL_SetTheory_ops) (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (d:'V CL_Model_BlockData)
    (lps:CL_Name list) <=>
    (!(c:num).
       c < CL_Model_BlockData_N d ==>
       (!(j:num) (ctor:CL_ConstantVal # num).
          oEL j (d.ctorsM c) = SOME ctor ==> CL_Model_BlockCtorRead L env m d lps c j ctor)) /\
    (!(psi:CL_Name -> num) (c:num).
       c < CL_Model_BlockData_N d ==>
       (!(j:num).
          j < LENGTH (d.ctorsM c) ==>
          CL_Model_DeclaredFieldShapes L d.k d.nP (CL_Model_BlockData_w d psi) (CL_Model_BlockData_nIdxAt d)
            (\(t:num). m (CL_Model_BlockData_memberName d t) psi)
            (REVERSE (CL_Model_BlockData_params d psi))
            (CL_Model_BlockData_absF d psi c j)
            (CL_List_getD (CL_Model_BlockData_Fss d c psi) j []))) /\
    (!(psi:CL_Name -> num). LENGTH (CL_Model_BlockData_params d psi) = d.nP) /\
    (!(psi:CL_Name -> num) (m1:num). m1 < d.k ==> LENGTH ((CL_Model_BlockData_toLfp d).pars m1 psi) = d.nP) /\
    (!(psi:CL_Name -> num) (m1:num).
       m1 < d.k ==>
       (!(rho:num -> 'V).
          CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho ==>
          CL_Semantics_Sat L (REVERSE ((CL_Model_BlockData_toLfp d).pars m1 psi)) rho)) /\
    (!(psi:CL_Name -> num) (m1:num).
       m1 < d.k ==>
       (!(rho:num -> 'V).
          CL_Semantics_Sat L (REVERSE ((CL_Model_BlockData_toLfp d).pars m1 psi)) rho ==>
          CL_Semantics_Sat L (REVERSE (CL_Model_BlockData_params d psi)) rho)) /\
    (!(psi:CL_Name -> num) (c:num).
       c < CL_Model_BlockData_N d ==>
       (!(j:num).
          j < LENGTH (d.ctorsM c) ==>
          LENGTH (CL_List_getD (CL_Model_BlockData_Ess d c psi) j []) =
            LENGTH (CL_Model_BlockData_IdsM d c psi)))
End
