Theory CL3_Semantics_Tower_BlockRecTower_4
Ancestors
  CLT_Prelude list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Core CLT_SetTheory_Derive_Pt CLT_Semantics_Interp
  CLT_Semantics_Tower_TowerKit CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted CL_Semantics_Kit_1
  CLT_SetModel_Ops CLT_SetTheory_Derive_TypeU CL_SetModel_Ops_3 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_SetTheory_Derive_Univ_1
  CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.foldl_app_map  Semantics_Tower_BlockRecTower.lean:786 *)
Theorem CL_Semantics_foldl_app_map:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(f:CL_Term_Term -> 'V) (b:'V) (ass:CL_Term_Term list).
       FOLDL (\(r:'V) (a:CL_Term_Term). CL_SetTheory_app L r (f a)) b ass =
         FOLDL (CL_SetTheory_app L) b (MAP f ass))
Proof
  rpt strip_tac >> simp [FOLDL_MAP, combinTheory.o_DEF]
QED

(* Lean: ConLeche.Semantics.prefVarsAV  Semantics_Tower_BlockRecTower.lean:802 *)
Definition CL_Semantics_prefVarsAV_def:
  (CL_Semantics_prefVarsAV : num -> num -> CL_Term_Term list) (rP:num) (nF:num) =
    MAP (\(l:num). CL_Term_Term_bvar (nF + rP - 1 - l)) (COUNT_LIST rP)
End

(* Lean: ConLeche.Semantics.interp_prefVarsAV  Semantics_Tower_BlockRecTower.lean:807 *)
Theorem CL_Semantics_interp_prefVarsAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rP:num) (xs:'V list) (bs:'V list) (rho:num -> 'V).
       LENGTH xs = rP ==>
       MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ bs) rho))
         (CL_Semantics_prefVarsAV rP (LENGTH bs)) =
         xs)
Proof
  rpt strip_tac >>
  rw [CL_Semantics_prefVarsAV_def, Once LIST_EQ_REWRITE, LENGTH_COUNT_LIST] >>
  simp [EL_MAP, LENGTH_COUNT_LIST, EL_COUNT_LIST, CL_Semantics_interp_def] >>
  `LENGTH bs + LENGTH xs - (x + 1) < LENGTH (xs ++ bs)` by (simp [] >> decide_tac) >>
  drule_then (qspecl_then [`xs ++ bs`, `rho`, `LENGTH bs + LENGTH xs - (x + 1)`] mp_tac)
    CL_Semantics_consList_getD_of_lt >>
  impl_tac >- (first_assum ACCEPT_TAC) >> disch_then SUBST1_TAC >>
  `LENGTH xs + LENGTH bs - 1 - (LENGTH bs + LENGTH xs - (x + 1)) = x` by decide_tac >>
  simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM, EL_APPEND_EQN]
QED

(* Lean: ConLeche.Semantics.iotaEqAV  Semantics_Tower_BlockRecTower.lean:828 *)
Definition CL_Semantics_iotaEqAV_def:
  (CL_Semantics_iotaEqAV : num -> num -> CL_Term_Term list -> CL_Term_Term list -> CL_Term_Term list -> CL_Term_Term -> CL_Term_Term list -> CL_Term_Term -> CL_Term_Term)
    (KK:num)
    (c:num)
    (pdoms:CL_Term_Term list)
    (fdoms:CL_Term_Term list)
    (es:CL_Term_Term list)
    (mk:CL_Term_Term)
    (ihs:CL_Term_Term list)
    (Rb:CL_Term_Term) =
    CL_Semantics_mkPisAV (pdoms ++ fdoms)
      (CL_Term_Term_eqE
         (CL_Term_Term_mkAppN (CL_Term_Term_bvar (LENGTH pdoms + LENGTH fdoms + (KK - 1 - c)))
            (CL_Semantics_prefVarsAV (LENGTH pdoms) (LENGTH fdoms) ++ es ++ [mk]))
         (CL_Semantics_instsAV 0 ihs Rb))
End

(* Lean: ConLeche.Semantics.iotaEqAV_univZero  Semantics_Tower_BlockRecTower.lean:842 *)
Theorem CL_Semantics_iotaEqAV_univZero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (c:num) (pdoms:CL_Term_Term list) (fdoms:CL_Term_Term list) (es:CL_Term_Term list) (mk:CL_Term_Term) (ihs:CL_Term_Term list) (Rb:CL_Term_Term) (sigma:num -> 'V).
       L.Mem (CL_Semantics_interp L sigma (CL_Semantics_iotaEqAV KK c pdoms fdoms es mk ihs Rb))
         (CL_SetTheory_univZero L))
Proof
  simp [CL_Semantics_iotaEqAV_def, CL_Semantics_mkPisAV_eqE_univZero]
QED

(* Lean: ConLeche.Semantics.wd_iotaEqAV  Semantics_Tower_BlockRecTower.lean:848 *)
Theorem CL_Semantics_wd_iotaEqAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (c:num) (pdoms:CL_Term_Term list) (fdoms:CL_Term_Term list) (es:CL_Term_Term list) (mk:CL_Term_Term) (ihs:CL_Term_Term list) (Rb:CL_Term_Term) (sigma:num -> 'V).
       CL_Semantics_FieldsOkB L 0 sigma (pdoms ++ fdoms) ==>
       (!(ys:'V list).
          CL_Semantics_SpineFit L sigma (pdoms ++ fdoms) ys ==>
          CL_Semantics_WellDenoted L (CL_Semantics_consList ys sigma)
            (CL_Term_Term_mkAppN (CL_Term_Term_bvar (LENGTH pdoms + LENGTH fdoms + (KK - 1 - c)))
               (CL_Semantics_prefVarsAV (LENGTH pdoms) (LENGTH fdoms) ++ es ++ [mk])) /\
          CL_Semantics_WellDenoted L (CL_Semantics_consList ys sigma) (CL_Semantics_instsAV 0 ihs Rb)) ==>
       CL_Semantics_WellDenoted L sigma (CL_Semantics_iotaEqAV KK c pdoms fdoms es mk ihs Rb))
Proof
  rpt strip_tac >> simp [CL_Semantics_iotaEqAV_def] >>
  drule_then (fn th => irule (Q.SPEC `0` th)) CL_Semantics_WellDenoted_mkPisAV_of >>
  simp [CL_Semantics_WellDenoted_eqE, CL_Semantics_interp_def, CL_SetTheory_IsTy_eqv] >>
  rpt strip_tac >> qpat_x_assum `!ys. _` (qspec_then `ass` mp_tac) >> simp []
QED

(* Lean: ConLeche.Semantics.iotaEqAV_sides  Semantics_Tower_BlockRecTower.lean:864 *)
Theorem CL_Semantics_iotaEqAV_sides:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (c:num) (pdoms:CL_Term_Term list) (fdoms:CL_Term_Term list) (es:CL_Term_Term list) (mk:CL_Term_Term) (ihs:CL_Term_Term list) (Rb:CL_Term_Term) (sigma:num -> 'V) (R:'V).
       sigma (KK - 1 - c) = R ==>
       (!(xs:'V list) (fs:'V list).
          LENGTH xs = LENGTH pdoms ==>
          LENGTH fs = LENGTH fdoms ==>
          CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) sigma)
            (CL_Term_Term_mkAppN (CL_Term_Term_bvar (LENGTH pdoms + LENGTH fdoms + (KK - 1 - c)))
               (CL_Semantics_prefVarsAV (LENGTH pdoms) (LENGTH fdoms) ++ es ++ [mk])) =
            FOLDL (CL_SetTheory_app L) R
              (xs ++ MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) sigma)) (es ++ [mk])) /\
          CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) sigma) (CL_Semantics_instsAV 0 ihs Rb) =
            CL_Semantics_interp L
              (CL_Semantics_consList
                 (MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) sigma)) ihs)
                 (CL_Semantics_consList (xs ++ fs) sigma))
              Rb))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >>
  rpt disch_tac >> conj_tac >| [ALL_TAC, simp [CL_Semantics_interp_instsAV]] >>
  drule_then (qspecl_then [`LENGTH pdoms`, `xs`, `fs`, `sigma`] mp_tac)
    CL_Semantics_interp_prefVarsAV >> simp [] >> strip_tac >>
  `LENGTH pdoms + LENGTH fdoms + (KK - 1 - c) = (KK - 1 - c) + LENGTH (xs ++ fs)`
    by (fs [] >> decide_tac) >>
  `CL_Semantics_consList (xs ++ fs) sigma (LENGTH pdoms + LENGTH fdoms + (KK - 1 - c)) = R`
    by (qpat_x_assum `LENGTH pdoms + LENGTH fdoms + _ = _` SUBST1_TAC >>
        REWRITE_TAC [CL_Semantics_consList_apply_add] >> first_assum ACCEPT_TAC) >>
  simp [CL_Semantics_interp_mkAppN, CL_Semantics_foldl_app_map,
        CL_Semantics_interp_def, MAP_APPEND] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  fs []
QED

(* Lean: ConLeche.Semantics.iotaEqAV_fs_length  Semantics_Tower_BlockRecTower.lean:898 *)
Theorem CL_Semantics_iotaEqAV_fs_length:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(pdoms:CL_Term_Term list) (fdoms:CL_Term_Term list) (sigma:num -> 'V) (xs:'V list) (fs:'V list).
       LENGTH xs = LENGTH pdoms ==>
       CL_Semantics_SpineFit L sigma (pdoms ++ fdoms) (xs ++ fs) ==>
       LENGTH fs = LENGTH fdoms)
Proof
  rpt strip_tac >>
  `LENGTH (xs ++ fs) = LENGTH (pdoms ++ fdoms)`
    by metis_tac [CL_Semantics_SpineFit_length_eq] >> fs []
QED

(* Lean: ConLeche.Semantics.iotaEqAV_law  Semantics_Tower_BlockRecTower.lean:906 *)
Theorem CL_Semantics_iotaEqAV_law:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (c:num) (pdoms:CL_Term_Term list) (fdoms:CL_Term_Term list) (es:CL_Term_Term list) (mk:CL_Term_Term) (ihs:CL_Term_Term list) (Rb:CL_Term_Term) (sigma:num -> 'V) (R:'V).
       sigma (KK - 1 - c) = R ==>
       L.Mem (CL_SetTheory_pt L)
         (CL_Semantics_interp L sigma (CL_Semantics_iotaEqAV KK c pdoms fdoms es mk ihs Rb)) ==>
       (!(xs:'V list) (fs:'V list).
          LENGTH xs = LENGTH pdoms ==>
          CL_Semantics_SpineFit L sigma (pdoms ++ fdoms) (xs ++ fs) ==>
          FOLDL (CL_SetTheory_app L) R
            (xs ++ MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) sigma)) (es ++ [mk])) =
            CL_Semantics_interp L
              (CL_Semantics_consList
                 (MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) sigma)) ihs)
                 (CL_Semantics_consList (xs ++ fs) sigma))
              Rb))
Proof
  rpt strip_tac >>
  `LENGTH fs = LENGTH fdoms` by metis_tac [CL_Semantics_iotaEqAV_fs_length] >>
  qpat_x_assum `L.Mem _ _` mp_tac >>
  REWRITE_TAC [CL_Semantics_iotaEqAV_def] >>
  drule_then (fn th => simp [th]) CL_Semantics_pt_mem_mkPisAV_eqE_iff >>
  disch_then (qspec_then `xs ++ fs` mp_tac) >>
  drule_then (qspecl_then [`KK`, `c`, `pdoms`, `fdoms`, `es`, `mk`, `ihs`, `Rb`, `sigma`, `R`, `xs`, `fs`] mp_tac)
    CL_Semantics_iotaEqAV_sides >>
  simp [] >>
  strip_tac >> simp []
QED

(* Lean: ConLeche.Semantics.pt_mem_iotaEqAV_of  Semantics_Tower_BlockRecTower.lean:927 *)
Theorem CL_Semantics_pt_mem_iotaEqAV_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (c:num) (pdoms:CL_Term_Term list) (fdoms:CL_Term_Term list) (es:CL_Term_Term list) (mk:CL_Term_Term) (ihs:CL_Term_Term list) (Rb:CL_Term_Term) (sigma:num -> 'V) (R:'V).
       sigma (KK - 1 - c) = R ==>
       (!(xs:'V list) (fs:'V list).
          LENGTH xs = LENGTH pdoms ==>
          CL_Semantics_SpineFit L sigma (pdoms ++ fdoms) (xs ++ fs) ==>
          FOLDL (CL_SetTheory_app L) R
            (xs ++ MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) sigma)) (es ++ [mk])) =
            CL_Semantics_interp L
              (CL_Semantics_consList
                 (MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) sigma)) ihs)
                 (CL_Semantics_consList (xs ++ fs) sigma))
              Rb) ==>
       L.Mem (CL_SetTheory_pt L)
         (CL_Semantics_interp L sigma (CL_Semantics_iotaEqAV KK c pdoms fdoms es mk ihs Rb)))
Proof
  rpt strip_tac >> REWRITE_TAC [CL_Semantics_iotaEqAV_def] >>
  drule_then (fn th => simp [th]) CL_Semantics_pt_mem_mkPisAV_eqE_iff >>
  rpt strip_tac >>
  `LENGTH xs = LENGTH (pdoms ++ fdoms)` by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  qabbrev_tac `pre = TAKE (LENGTH pdoms) xs` >>
  qabbrev_tac `fields = DROP (LENGTH pdoms) xs` >>
  `LENGTH pre = LENGTH pdoms` by simp [Abbr`pre`, LENGTH_TAKE_EQ] >>
  `pre ++ fields = xs` by simp [Abbr`pre`, Abbr`fields`, TAKE_DROP] >>
  `CL_Semantics_SpineFit L sigma (pdoms ++ fdoms) (pre ++ fields)` by simp [] >>
  `LENGTH fields = LENGTH fdoms` by metis_tac [CL_Semantics_iotaEqAV_fs_length] >>
  drule_then (qspecl_then [`KK`, `c`, `pdoms`, `fdoms`, `es`, `mk`, `ihs`, `Rb`, `sigma`, `R`, `pre`, `fields`] mp_tac)
    CL_Semantics_iotaEqAV_sides >>
  simp [] >> strip_tac >> simp [] >>
  qpat_x_assum `!xs fs. _` (qspecl_then [`pre`, `fields`] mp_tac) >> simp []
QED

(* Lean: ConLeche.Semantics.lamTowerA  Semantics_Tower_BlockRecTower.lean:960 *)
Definition CL_Semantics_lamTowerA_def:
  (CL_Semantics_lamTowerA : 'V CL_SetTheory_ops -> (num -> 'V) -> 'V list -> CL_Term_Term list -> ('V list -> (num -> 'V) -> 'V) -> 'V)
    (L:'V CL_SetTheory_ops)
    (rho:num -> 'V)
    (acc:'V list)
    []
    (g:'V list -> (num -> 'V) -> 'V) =
    g acc rho /\
  (CL_Semantics_lamTowerA : 'V CL_SetTheory_ops -> (num -> 'V) -> 'V list -> CL_Term_Term list -> ('V list -> (num -> 'V) -> 'V) -> 'V)
    (L:'V CL_SetTheory_ops)
    (rho:num -> 'V)
    (acc:'V list)
    ((d:CL_Term_Term) :: (ds:CL_Term_Term list))
    (g:'V list -> (num -> 'V) -> 'V) =
    CL_SetModel_lamV L (CL_Semantics_interp L rho d)
      (\(a:'V). CL_Semantics_lamTowerA L (CL_Semantics_cons a rho) (acc ++ [a]) ds g)
End

(* Lean: ConLeche.Semantics.TowerWalkA  Semantics_Tower_BlockRecTower.lean:967 *)
Definition CL_Semantics_TowerWalkA_def:
  ((CL_Semantics_TowerWalkA : 'V CL_SetTheory_ops -> CL_Term_Term -> ('V list -> (num -> 'V) -> 'V) -> (num -> 'V) -> 'V list -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (CC:CL_Term_Term)
     (g:'V list -> (num -> 'V) -> 'V)
     (rho:num -> 'V)
     (acc:'V list)
     [] <=>
     L.Mem (g acc rho) (CL_Semantics_interp L rho CC) /\ CL_SetTheory_IsTy L (CL_Semantics_interp L rho CC)) /\
  ((CL_Semantics_TowerWalkA : 'V CL_SetTheory_ops -> CL_Term_Term -> ('V list -> (num -> 'V) -> 'V) -> (num -> 'V) -> 'V list -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (CC:CL_Term_Term)
     (g:'V list -> (num -> 'V) -> 'V)
     (rho:num -> 'V)
     (acc:'V list)
     ((d:CL_Term_Term) :: (ds:CL_Term_Term list)) <=>
     (!(a:'V).
        L.Mem a (CL_Semantics_interp L rho d) ==>
        CL_Semantics_TowerWalkA L CC g (CL_Semantics_cons a rho) (acc ++ [a]) ds))
End

(* Lean: ConLeche.Semantics.towerWalkA_IsTy  Semantics_Tower_BlockRecTower.lean:975 *)
Theorem CL_Semantics_towerWalkA_IsTy:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(CC:CL_Term_Term) (g:'V list -> (num -> 'V) -> 'V) (ds:CL_Term_Term list) (rho:num -> 'V) (acc:'V list).
       CL_Semantics_TowerWalkA L CC g rho acc ds ==>
       CL_SetTheory_IsTy L (CL_Semantics_interp L rho (CL_Semantics_mkPisAV ds CC)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> Cases_on `ds` >>
  simp [CL_Semantics_TowerWalkA_def, CL_Semantics_mkPisAV_def,
        CL_Semantics_interp_def, CL_SetModel_IsTy_piV]
QED

(* Lean: ConLeche.Semantics.lamTowerA_mem  Semantics_Tower_BlockRecTower.lean:982 *)
Theorem CL_Semantics_lamTowerA_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(CC:CL_Term_Term) (g:'V list -> (num -> 'V) -> 'V) (ds:CL_Term_Term list) (rho:num -> 'V) (acc:'V list).
       CL_Semantics_TowerWalkA L CC g rho acc ds ==>
       L.Mem (CL_Semantics_lamTowerA L rho acc ds g)
         (CL_Semantics_interp L rho (CL_Semantics_mkPisAV ds CC)))
Proof
  rpt gen_tac >> strip_tac >> ntac 2 gen_tac >> Induct_on `ds` >>
  simp [CL_Semantics_TowerWalkA_def, CL_Semantics_lamTowerA_def,
        CL_Semantics_mkPisAV_def, CL_Semantics_interp_def] >>
  rpt strip_tac >> irule CL_SetModel_lamV_mem >>
  rpt conj_tac >> rpt strip_tac >>
  metis_tac [CL_Semantics_towerWalkA_IsTy]
QED

(* Lean: ConLeche.Semantics.lamTowerA_fold  Semantics_Tower_BlockRecTower.lean:994 *)
Theorem CL_Semantics_lamTowerA_fold:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(g:'V list -> (num -> 'V) -> 'V) (ds:CL_Term_Term list) (rho:num -> 'V) (acc:'V list) (bs:'V list).
       CL_Semantics_SpineFit L rho ds bs ==>
       FOLDL (CL_SetTheory_app L) (CL_Semantics_lamTowerA L rho acc ds g) bs =
         g (acc ++ bs) (CL_Semantics_consList bs rho))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `ds` >>
  rpt gen_tac >> Cases_on `bs` >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_lamTowerA_def, CL_Semantics_consList_def] >>
  strip_tac >> simp [CL_SetModel_app_lamV] >> PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >> REFL_TAC
QED

(* Lean: ConLeche.Semantics.iotaEqsAV  Semantics_Tower_BlockRecTower.lean:1011 *)
Definition CL_Semantics_iotaEqsAV_def:
  (CL_Semantics_iotaEqsAV : num -> (num -> num) -> (num -> CL_Term_Term list) -> (num -> num -> CL_Term_Term list) -> (num -> num -> CL_Term_Term list) -> (num -> num -> CL_Term_Term) -> (num -> num -> CL_Term_Term list) -> (num -> num -> CL_Term_Term) -> CL_Term_Term list)
    (KK:num)
    (nCt:num -> num)
    (pdoms:num -> CL_Term_Term list)
    (fdoms:num -> num -> CL_Term_Term list)
    (es:num -> num -> CL_Term_Term list)
    (mk:num -> num -> CL_Term_Term)
    (ihs:num -> num -> CL_Term_Term list)
    (Rb:num -> num -> CL_Term_Term) =
    FLAT
      (MAP
         (\(c:num).
            MAP
              (\(j:num).
                 CL_Semantics_iotaEqAV KK c (pdoms c) (fdoms c j) (es c j) (mk c j) (ihs c j) (Rb c j))
              (COUNT_LIST (nCt c)))
         (COUNT_LIST KK))
End

(* Lean: ConLeche.Semantics.mem_iotaEqsAV  Semantics_Tower_BlockRecTower.lean:1021 *)
Theorem CL_Semantics_mem_iotaEqsAV:
  !(KK:num) (nCt:num -> num) (pdoms:num -> CL_Term_Term list) (fdoms:num -> num -> CL_Term_Term list) (es:num -> num -> CL_Term_Term list) (mk:num -> num -> CL_Term_Term) (ihs:num -> num -> CL_Term_Term list) (Rb:num -> num -> CL_Term_Term) (c:num) (j:num).
    c < KK ==>
    j < nCt c ==>
    MEM (CL_Semantics_iotaEqAV KK c (pdoms c) (fdoms c j) (es c j) (mk c j) (ihs c j) (Rb c j))
      (CL_Semantics_iotaEqsAV KK nCt pdoms fdoms es mk ihs Rb)
Proof
  rpt strip_tac >> REWRITE_TAC [CL_Semantics_iotaEqsAV_def, MEM_FLAT] >>
  qexists_tac `MAP (\k. CL_Semantics_iotaEqAV KK c (pdoms c) (fdoms c k)
                               (es c k) (mk c k) (ihs c k) (Rb c k)) (COUNT_LIST (nCt c))` >>
  conj_tac >> REWRITE_TAC [MEM_MAP] >>~ [`?x:num. _`] >|
  [qexists_tac `c`, qexists_tac `j`] >> simp [MEM_COUNT_LIST]
QED

(* Lean: ConLeche.Semantics.forall_iotaEqsAV  Semantics_Tower_BlockRecTower.lean:1031 *)
Theorem CL_Semantics_forall_iotaEqsAV:
  !(KK:num) (nCt:num -> num) (pdoms:num -> CL_Term_Term list) (fdoms:num -> num -> CL_Term_Term list) (es:num -> num -> CL_Term_Term list) (mk:num -> num -> CL_Term_Term) (ihs:num -> num -> CL_Term_Term list) (Rb:num -> num -> CL_Term_Term) (P:CL_Term_Term -> bool).
    (!(c:num).
       c < KK ==>
       (!(j:num).
          j < nCt c ==>
          P (CL_Semantics_iotaEqAV KK c (pdoms c) (fdoms c j) (es c j) (mk c j) (ihs c j) (Rb c j)))) ==>
    (!(e:CL_Term_Term). MEM e (CL_Semantics_iotaEqsAV KK nCt pdoms fdoms es mk ihs Rb) ==> P e)
Proof
  rpt gen_tac >> strip_tac >> PURE_REWRITE_TAC [GSYM EVERY_MEM] >>
  PURE_REWRITE_TAC [CL_Semantics_iotaEqsAV_def, EVERY_FLAT, EVERY_MAP] >>
  simp [EVERY_MEM, MEM_COUNT_LIST, MEM_MAP] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.blockRecAV  Semantics_Tower_BlockRecTower.lean:1044 *)
Definition CL_Semantics_blockRecAV_def:
  (CL_Semantics_blockRecAV : num -> num -> (num -> CL_Term_Term) -> CL_Term_Term list -> num -> CL_Term_Term)
    (s:num)
    (KK:num)
    (RecTy:num -> CL_Term_Term)
    (eqs:CL_Term_Term list)
    (c:num) =
    CL_Semantics_blockRecAVI s KK RecTy eqs c
End

(* Lean: ConLeche.Semantics.chainFrame  Semantics_Tower_BlockRecTower.lean:1051 *)
Definition CL_Semantics_chainFrame_def:
  (CL_Semantics_chainFrame : num -> (num -> 'V) -> (num -> 'V) -> num -> 'V) (KK:num) (a:num -> 'V)
    (rho:num -> 'V) =
    CL_Semantics_consList (MAP a (COUNT_LIST KK)) rho
End

(* Lean: ConLeche.Semantics.chainFrame_apply  Semantics_Tower_BlockRecTower.lean:1056 *)
Theorem CL_Semantics_chainFrame_apply:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (c:num).
       c < KK ==> (!(a:num -> 'V) (rho:num -> 'V). CL_Semantics_chainFrame KK a rho (KK - 1 - c) = a c))
Proof
  rpt strip_tac >> simp [CL_Semantics_chainFrame_def] >>
  `KK - (c + 1) < LENGTH (MAP a (COUNT_LIST KK))` by (simp [LENGTH_COUNT_LIST] >> decide_tac) >>
  drule_then (qspecl_then [`MAP a (COUNT_LIST KK)`, `rho`, `KK - (c + 1)`] mp_tac)
    CL_Semantics_consList_getD_of_lt >>
  impl_tac >- (first_assum ACCEPT_TAC) >> disch_then SUBST1_TAC >>
  `KK - 1 - (KK - 1 - c) = c` by decide_tac >>
  simp [LENGTH_COUNT_LIST, CL_List_getD_def, CL_Option_getD_def, oEL_THM,
        EL_MAP, EL_COUNT_LIST]
QED
