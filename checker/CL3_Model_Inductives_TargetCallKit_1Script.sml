Theory CL3_Model_Inductives_TargetCallKit_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_SetModel_Ops
  CLT_Term_Syntax CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_SetTheory_Core CL_Semantics_WellDenoted_1
  CL_Semantics_Interp_1 CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Graphs_1
  CL_SetModel_Ops_2 CL_SetTheory_Derive_Graphs_2 CLT_Semantics_Tower_TowerKit CL_SetModel_Ops_3
  CLT_Verify_Denote CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Sigma CL3_Term_Syntax_1 CL3_Term_Syntax_2
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.WellDenoted_mkAppN_head  Model_Inductives_TargetCallKit.lean:33 *)
Theorem CL_Model_WellDenoted_mkAppN_head:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (ass:CL_Term_Term list) (g:CL_Term_Term).
       CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN g ass) ==> CL_Semantics_WellDenoted L rho g)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  Induct_on `ass` >> simp [CL_Term_Term_mkAppN_def] >>
  rpt strip_tac >>
  qpat_x_assum `!g. _` (qspec_then `CL_Term_Term_app g h` mp_tac) >>
  simp [CL_Semantics_WellDenoted_app]
QED

(* Lean: ConLeche.Model.interp_mkAppN_pt  Model_Inductives_TargetCallKit.lean:41 *)
Theorem CL_Model_interp_mkAppN_pt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (f:CL_Term_Term).
       CL_Semantics_interp L rho f = CL_SetTheory_pt L ==>
       (!(ass:CL_Term_Term list). CL_Semantics_interp L rho (CL_Term_Term_mkAppN f ass) = CL_SetTheory_pt L))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  `!ass f. CL_Semantics_interp L rho f = CL_SetTheory_pt L ==>
      CL_Semantics_interp L rho (CL_Term_Term_mkAppN f ass) = CL_SetTheory_pt L` by
    (Induct >> simp [CL_Term_Term_mkAppN_def] >>
     rpt strip_tac >> first_x_assum irule >>
     simp [CL_Semantics_interp_def, CL_SetTheory_app_pt]) >>
  simp []
QED

(* Lean: ConLeche.Model.spineFit_of_wellDenoted_mkAppN_pi  Model_Inductives_TargetCallKit.lean:49 *)
Theorem CL_Model_spineFit_of_wellDenoted_mkAppN_pi:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:CL_Term_Term) (pds:CL_Term_Term list) (h:CL_Term_Term) (args:CL_Term_Term list) (tau:num -> 'V) (sigma:num -> 'V).
       CL_Semantics_interp L tau (CL_Term_Term_mkAppN h args) <> CL_SetTheory_pt L ==>
       CL_Semantics_WellDenoted L tau (CL_Term_Term_mkAppN h args) ==>
       L.Mem (CL_Semantics_interp L tau h) (CL_Semantics_interp L sigma (CL_Semantics_mkPisAV pds R)) ==>
       LENGTH args = LENGTH pds ==>
       CL_Semantics_SpineFit L sigma pds (MAP (CL_Semantics_interp L tau) args))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `pds` >-
    (gen_tac >> Cases_on `args` >> simp [CL_Semantics_SpineFit_def]) >>
  gen_tac >> Cases_on `args` >>
  simp [CL_Term_Term_mkAppN_def, CL_Semantics_SpineFit_def,
        CL_Semantics_mkPisAV_def, CL_Semantics_interp_def] >>
  rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >> strip_tac >>
  rename1 `L.Mem (CL_Semantics_interp L tau a) (CL_Semantics_interp L sigma d) /\ _` >>
  rename1 `CL_Semantics_WellDenoted L tau
    (CL_Term_Term_mkAppN (CL_Term_Term_app f a) args)` >>
  `CL_Semantics_WellDenoted L tau (CL_Term_Term_app f a)` by
    (drule_then (qspecl_then [`tau`, `args`, `CL_Term_Term_app f a`] mp_tac)
      CL_Model_WellDenoted_mkAppN_head >> simp []) >>
  gvs [CL_Semantics_WellDenoted_app] >>
  `CL_Semantics_interp L tau f <> CL_SetTheory_pt L` by
    (strip_tac >>
     `CL_Semantics_interp L tau (CL_Term_Term_app f a) = CL_SetTheory_pt L` by
       simp [CL_Semantics_interp_def, CL_SetTheory_app_pt] >>
     drule_then (qspecl_then [`tau`, `CL_Term_Term_app f a`] (fn th =>
       qpat_assum `CL_Semantics_interp L tau (CL_Term_Term_app f a) = _`
         (fn eq => qspec_then `args` assume_tac (MATCH_MP th eq))))
       CL_Model_interp_mkAppN_pt >> fs []) >>
  qabbrev_tac `B = \x. CL_Semantics_interp L (CL_Semantics_cons x sigma) (CL_Semantics_mkPisAV pds R)` >>
  `L.Mem (CL_Semantics_interp L tau f)
    (CL_SetTheory_piSet L (CL_Semantics_interp L sigma d) B)` by
    (qspecl_then [`L`, `CL_Semantics_interp L sigma d`, `CL_Semantics_interp L tau f`, `B`]
      mp_tac CL_SetModel_mem_piSet_of_mem_piV >> simp []) >>
  `L.Mem (CL_Semantics_interp L tau a) (CL_Semantics_interp L sigma d)` by
    (qspecl_then [`L`, `CL_Semantics_interp L sigma d`, `CL_Semantics_interp L tau f`,
        `CL_Semantics_interp L tau a`, `B`] mp_tac CL_SetModel_AppliesTo_mem >> simp []) >>
  `L.Mem (CL_SetTheory_app L (CL_Semantics_interp L tau f) (CL_Semantics_interp L tau a))
    (B (CL_Semantics_interp L tau a))` by
    (qspecl_then [`L`, `CL_Semantics_interp L sigma d`, `CL_Semantics_interp L tau f`,
        `CL_Semantics_interp L tau a`, `B`] mp_tac CL_SetTheory_app_mem_of_mem_piSet >> simp []) >>
  fs [Abbr`B`] >>
  qpat_x_assum `!h args tau sigma. _` (qspecl_then
    [`CL_Term_Term_app f a`, `args`, `tau`,
     `CL_Semantics_cons (CL_Semantics_interp L tau a) sigma`] mp_tac) >>
  simp [CL_Semantics_interp_def]
QED

(* Lean: ConLeche.Model.ReadAgree  Model_Inductives_TargetCallKit.lean:87 *)
Definition CL_Model_ReadAgree_def:
  ((CL_Model_ReadAgree : (CL_Term_Term -> CL_Term_Term -> bool) -> CL_Term_Term option -> CL_Term_Term option -> bool)
     (P:CL_Term_Term -> CL_Term_Term -> bool)
     (SOME (a2:CL_Term_Term))
     (SOME (a1:CL_Term_Term)) <=>
     P a2 a1) /\
  ((CL_Model_ReadAgree : (CL_Term_Term -> CL_Term_Term -> bool) -> CL_Term_Term option -> CL_Term_Term option -> bool)
     (P:CL_Term_Term -> CL_Term_Term -> bool)
     NONE
     NONE <=>
     T) /\
  ((CL_Model_ReadAgree : (CL_Term_Term -> CL_Term_Term -> bool) -> CL_Term_Term option -> CL_Term_Term option -> bool)
     (P:CL_Term_Term -> CL_Term_Term -> bool)
     _
     _ <=>
     F)
End

(* Lean: ConLeche.Model.projNV_agree  Model_Inductives_TargetCallKit.lean:94 *)
Theorem CL_Model_projNV_agree:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (n:num) (e2:CL_Term_Term) (e1:CL_Term_Term).
       CL_Semantics_interp L rho e2 = CL_Semantics_interp L rho e1 ==>
       (CL_Semantics_WellDenoted L rho e2 ==> CL_Semantics_WellDenoted L rho e1) ==>
       CL_Semantics_interp L rho (CL_Verify_projNV n e2) = CL_Semantics_interp L rho (CL_Verify_projNV n e1) /\
       (CL_Semantics_WellDenoted L rho (CL_Verify_projNV n e2) ==>
        CL_Semantics_WellDenoted L rho (CL_Verify_projNV n e1)))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `n` >-
    (simp [CL_Verify_projNV_def, CL_Semantics_interp_def,
           CL_Semantics_WellDenoted_fst] >>
     rpt strip_tac >> gvs [] >> metis_tac []) >>
  simp [CL_Verify_projNV_def] >> rpt strip_tac >>
  qpat_x_assum `!e2 e1. _` (qspecl_then
    [`CL_Term_Term_snd e2`, `CL_Term_Term_snd e1`] mp_tac) >>
  simp [CL_Semantics_interp_def, CL_Semantics_WellDenoted_snd] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.AbsAgree  Model_Inductives_TargetCallKit.lean:116 *)
Definition CL_Model_AbsAgree_def:
  (CL_Model_AbsAgree : 'V CL_SetTheory_ops -> num -> num -> (num -> 'V) -> CL_Term_Term -> CL_Term_Term -> bool)
    (L:'V CL_SetTheory_ops)
    (k:num)
    (d:num)
    (hvC:num -> 'V)
    (a2:CL_Term_Term)
    (a1:CL_Term_Term) <=>
    !(vals:'V list) (tau:num -> 'V).
      LENGTH vals = d ==>
      (!(t:num). t < k ==> tau (k - 1 - t) = hvC t) ==>
      CL_Semantics_interp L (CL_Semantics_consList vals tau) a2 =
        CL_Semantics_interp L (CL_Semantics_consList vals tau) a1 /\
      (CL_Semantics_WellDenoted L (CL_Semantics_consList vals tau) a2 ==>
       CL_Semantics_WellDenoted L (CL_Semantics_consList vals tau) a1)
End

(* Lean: ConLeche.Model.readAgree_refl  Model_Inductives_TargetCallKit.lean:125 *)
Theorem CL_Model_readAgree_refl:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(hvC:num -> 'V) (k:num) (d:num) (oo:CL_Term_Term option).
       CL_Model_ReadAgree (CL_Model_AbsAgree L k d hvC) oo oo)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> Cases_on `oo` >>
  simp [CL_Model_ReadAgree_def, CL_Model_AbsAgree_def]
QED
