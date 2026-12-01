Theory CL3_Semantics_Tower_BlockTower_12
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_SetModel_Ops CLT_Prelude
  CL_Semantics_Interp_1 CL_Semantics_WellDenoted_1 CLT_Term_Syntax CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CLT_Semantics_WellDenoted CLT_Term_Subst CLT_SetTheory_Derive_Sigma
  CLT_SetTheory_Core CLT_SetTheory_Derive_TypeU CLT_Verify_Denote CLT_Semantics_Tower_TowerKit
  CLT_SetTheory_Derive_Pt CLT_SetModel_TupleTower CL_Semantics_BasisOk_1 CL3_Semantics_SubstAV_1
  CL3_Semantics_SubstAV_2 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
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
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_BlockTower_1 CL3_Semantics_Tower_BlockTower_2
  CL3_Semantics_Tower_BlockTower_3 CL3_Semantics_Tower_BlockTower_4 CL3_Semantics_Tower_BlockTower_5
  CL3_Semantics_Tower_BlockTower_6 CL3_Semantics_Tower_BlockTower_7 CL3_Semantics_Tower_BlockTower_8
  CL3_Semantics_Tower_BlockTower_9 CL3_Semantics_Tower_BlockTower_10 CL3_Semantics_Tower_BlockTower_11
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.WellDenoted_substAV  Semantics_Tower_BlockTower.lean:941 *)
Theorem CL_Semantics_WellDenoted_substAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(tau:num -> CL_Term_Term) (e:CL_Term_Term) (k:num) (rho:num -> 'V).
       (!(j:num). CL_Semantics_WellDenoted L (CL_Semantics_shiftE k 0 rho) (tau j)) ==>
       (CL_Semantics_WellDenoted L rho (CL_Term_Term_substAV tau e k) <=>
          CL_Semantics_WellDenoted L (CL_Semantics_substE L tau k rho) e))
Proof
  gen_tac >> strip_tac >> gen_tac >> Induct_on `e` >>
  rw [CL_Term_Term_substAV_def, CL_Semantics_WellDenoted_def] >>
  simp [CL_Semantics_WellDenoted_liftN, CL_Semantics_interp_substAV,
        CL_Semantics_shiftE_succ_cons,
        GSYM CL_Semantics_cons_substE]
QED

(* Lean: ConLeche.Semantics.holeTmAV  Semantics_Tower_BlockTower.lean:994 *)
Definition CL_Semantics_holeTmAV_def:
  (CL_Semantics_holeTmAV : num -> num -> CL_Term_Term list -> CL_Term_Term) (u:num) (m:num)
    (Is:CL_Term_Term list) =
    CL_Semantics_mkLamsAV (CL_Semantics_liftFields 2 0 Is)
      (CL_Term_Term_app (CL_Verify_projNV m (CL_Term_Term_bvar (LENGTH Is + 1)))
         (CL_Semantics_mkTowerGo u (CL_Semantics_liftFields 2 0 Is)))
End

(* Lean: ConLeche.Semantics.holeTau  Semantics_Tower_BlockTower.lean:1002 *)
Definition CL_Semantics_holeTau_def:
  (CL_Semantics_holeTau : num -> (num -> CL_Term_Term) -> num -> CL_Term_Term) (k:num)
    (H:num -> CL_Term_Term)
    (j:num) =
    if j < k then H (k - 1 - j) else CL_Term_Term_bvar (j - k + 2)
End

(* Lean: ConLeche.Semantics.holeEntsAV  Semantics_Tower_BlockTower.lean:1008 *)
Definition CL_Semantics_holeEntsAV_def:
  (CL_Semantics_holeEntsAV : num -> (num -> CL_Term_Term) -> num -> CL_Term_Term list -> CL_Term_Term list)
    (k:num)
    (H:num -> CL_Term_Term)
    _
    [] =
    [] /\
  (CL_Semantics_holeEntsAV : num -> (num -> CL_Term_Term) -> num -> CL_Term_Term list -> CL_Term_Term list)
    (k:num)
    (H:num -> CL_Term_Term)
    (i:num)
    ((FF:CL_Term_Term) :: (Fs:CL_Term_Term list)) =
    CL_Term_Term_substAV (CL_Semantics_holeTau k H) FF i :: CL_Semantics_holeEntsAV k H (i + 1) Fs
End

(* Lean: ConLeche.Semantics.holeEqsAV  Semantics_Tower_BlockTower.lean:1014 *)
Definition CL_Semantics_holeEqsAV_def:
  (CL_Semantics_holeEqsAV : num -> (num -> CL_Term_Term) -> num -> num -> CL_Term_Term list -> (CL_Term_Term # CL_Term_Term) list)
    (k:num)
    (H:num -> CL_Term_Term)
    (nIdx:num)
    (nF:num)
    (Es:CL_Term_Term list) =
    MAP
      (\(l:num).
         (CL_Term_Term_substAV (CL_Semantics_holeTau k H) (CL_List_getD Es l CL_Term_instInhabitedTerm) nF,
          CL_Verify_projNV l (CL_Term_Term_bvar nF)))
      (COUNT_LIST nIdx)
End

(* Lean: ConLeche.Semantics.termChs  Semantics_Tower_BlockTower.lean:1021 *)
Definition CL_Semantics_termChs_def:
  (CL_Semantics_termChs : (num -> CL_Term_Term list list) -> (num -> (CL_Term_Term # CL_Term_Term) list list) -> num -> CL_Term_Term list list)
    (Ents:num -> CL_Term_Term list list)
    (Eqs:num -> (CL_Term_Term # CL_Term_Term) list list)
    (m:num) =
    MAP (\(j:num). CL_List_getD (Ents m) j [] ++ [CL_Semantics_idxEqAV (CL_List_getD (Eqs m) j [])])
      (COUNT_LIST (LENGTH (Ents m)))
End

(* Lean: ConLeche.Semantics.holeChs  Semantics_Tower_BlockTower.lean:1028 *)
Definition CL_Semantics_holeChs_def:
  (CL_Semantics_holeChs : num -> (num -> CL_Term_Term) -> (num -> num) -> (num -> CL_Term_Term list list) -> (num -> CL_Term_Term list list) -> num -> CL_Term_Term list list)
    (k:num)
    (H:num -> CL_Term_Term)
    (nIdxs:num -> num)
    (Fsss:num -> CL_Term_Term list list)
    (Esss:num -> CL_Term_Term list list) =
    CL_Semantics_termChs (\(m:num). MAP (CL_Semantics_holeEntsAV k H 0) (Fsss m))
      (\(m:num).
         MAP
           (\(j:num).
              CL_Semantics_holeEqsAV k H (nIdxs m) (LENGTH (CL_List_getD (Fsss m) j []))
                (CL_List_getD (Esss m) j []))
           (COUNT_LIST (LENGTH (Fsss m))))
End

(* Lean: ConLeche.Semantics.holeEntsAV_length  Semantics_Tower_BlockTower.lean:1038 *)
Theorem CL_Semantics_holeEntsAV_length:
  !(k:num) (H:num -> CL_Term_Term) (i:num) (Fs:CL_Term_Term list).
    LENGTH (CL_Semantics_holeEntsAV k H i Fs) = LENGTH Fs
Proof
  gen_tac >> gen_tac >> Induct_on `Fs` >> simp [CL_Semantics_holeEntsAV_def]
QED

(* Lean: ConLeche.Semantics.substE_holeTau  Semantics_Tower_BlockTower.lean:1045 *)
Theorem CL_Semantics_substE_holeTau:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (H:num -> CL_Term_Term) (rhop:num -> 'V) (t:'V) (Y:'V) (hv:num -> 'V).
       (!(m:num).
          m < k ==> CL_Semantics_interp L (CL_Semantics_cons t (CL_Semantics_cons Y rhop)) (H m) = hv m) ==>
       CL_Semantics_substE L (CL_Semantics_holeTau k H) 0 (CL_Semantics_cons t (CL_Semantics_cons Y rhop)) =
         CL_Semantics_consList (MAP hv (COUNT_LIST k)) rhop)
Proof
  rpt strip_tac >> simp [FUN_EQ_THM] >> qx_gen_tac `j` >>
  simp [CL_Semantics_substE_def, CL_Semantics_shiftE_zero_zero,
        CL_Semantics_holeTau_def] >>
  Cases_on `j < k` >- (
    `k - 1 - j < k` by decide_tac >>
    drule_then (qspecl_then [`MAP hv (COUNT_LIST k)`, `rhop`, `j`] mp_tac)
      CL_Semantics_consList_getD_of_lt >>
    simp [LENGTH_COUNT_LIST,
          CL_List_getD_def, oEL_THM, EL_MAP, EL_COUNT_LIST, CL_Option_getD_def]) >>
  `(j - k) + k = j` by decide_tac >>
  `j + 2 - k = SUC (SUC (j - k))` by decide_tac >>
  qspecl_then [`MAP hv (COUNT_LIST k)`, `rhop`, `j - k`] mp_tac
    CL_Semantics_consList_apply_add >>
  simp [LENGTH_COUNT_LIST, CL_Semantics_interp_def,
        CL_Semantics_cons_def]
QED

Triviality substE_prefix:
  !L tau bs rho. CL_SetTheory L ==>
    CL_Semantics_substE L tau (LENGTH bs) (CL_Semantics_consList bs rho) =
    CL_Semantics_consList bs (CL_Semantics_substE L tau 0 rho)
Proof
  rpt strip_tac >>
  drule_then (qspecl_then [`tau`, `bs`, `0`, `rho`] mp_tac)
    CL_Semantics_substE_consList >> simp []
QED

(* Lean: ConLeche.Semantics.spineFit_holeEntsAV  Semantics_Tower_BlockTower.lean:1068 *)
Theorem CL_Semantics_spineFit_holeEntsAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (H:num -> CL_Term_Term) (Fs:CL_Term_Term list) (ass:'V list) (sigma:num -> 'V) (fs:'V list).
       CL_Semantics_SpineFit L (CL_Semantics_consList ass sigma)
         (CL_Semantics_holeEntsAV k H (LENGTH ass) Fs)
         fs <=>
         CL_Semantics_SpineFit L
           (CL_Semantics_consList ass (CL_Semantics_substE L (CL_Semantics_holeTau k H) 0 sigma))
           Fs
           fs)
Proof
  gen_tac >> strip_tac >> gen_tac >> gen_tac >> Induct_on `Fs` >>
  rpt gen_tac >> Cases_on `fs` >>
  simp [CL_Semantics_holeEntsAV_def, CL_Semantics_SpineFit_def,
        CL_Semantics_interp_substAV,
        substE_prefix] >>
  rename1 `CL_Semantics_SpineFit L (CL_Semantics_cons f (CL_Semantics_consList ass sigma)) _ fs` >>
  first_x_assum (qspecl_then [`ass ++ [f]`, `sigma`, `fs`] mp_tac) >>
  simp [CL_Semantics_consList_append, CL_Semantics_consList_def]
QED

(* Lean: ConLeche.Semantics.eqAll_holeEqsAV  Semantics_Tower_BlockTower.lean:1091 *)
Theorem CL_Semantics_eqAll_holeEqsAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (H:num -> CL_Term_Term) (rhop:num -> 'V) (t:'V) (Y:'V) (n:num) (nF:num) (Es:CL_Term_Term list) (fs:'V list).
       LENGTH fs = nF ==>
       (CL_Semantics_EqAll L (CL_Semantics_consList fs (CL_Semantics_cons t (CL_Semantics_cons Y rhop)))
          (CL_Semantics_holeEqsAV k H n nF Es) <=>
          (!(l:num).
             l < n ==>
             CL_Semantics_interp L
               (CL_Semantics_consList fs
                  (CL_Semantics_substE L (CL_Semantics_holeTau k H) 0
                     (CL_Semantics_cons t (CL_Semantics_cons Y rhop))))
               (CL_List_getD Es l CL_Term_instInhabitedTerm) =
               CL_SetTheory_Tower_projS L l t)))
Proof
  gen_tac >> strip_tac >> rpt gen_tac >> disch_then (SUBST1_TAC o SYM) >>
  simp [CL_Semantics_EqAll_def, CL_Semantics_holeEqsAV_def,
        MEM_MAP, PULL_EXISTS, MEM_COUNT_LIST, CL_Semantics_interp_substAV,
        substE_prefix,
        CL_Semantics_projNV_interp, CL_Semantics_interp_def, CL_Semantics_Xframe_t]
QED
