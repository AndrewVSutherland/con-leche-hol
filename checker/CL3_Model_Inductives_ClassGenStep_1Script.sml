Theory CL3_Model_Inductives_ClassGenStep_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Prelude CLT_Semantics_Tower_TowerKit CLT_SetTheory_Derive_Pt CLT_SetTheory_Core CL_Semantics_Kit_1
  CLT_Semantics_Interp CL_SetModel_Ops_3 CLT_SetModel_Ops
  CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_SumTower_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genRb0  Model_Inductives_ClassGenStep.lean:49 *)
Definition CL_Model_genRb0_def:
  (CL_Model_genRb0 : num -> num -> num -> num -> CL_Term_Term) (nPre:num) (minPos:num) (nF:num) (nIh:num) =
    CL_Term_Term_mkAppN (CL_Term_Term_bvar (nIh + nF + (nPre - 1 - minPos)))
      (CL_Semantics_prefVarsAV nF nIh ++ CL_Semantics_prefVarsAV nIh 0)
End

(* Lean: ConLeche.Model.genIhDomAV  Model_Inductives_ClassGenStep.lean:56 *)
Definition CL_Model_genIhDomAV_def:
  (CL_Model_genIhDomAV : num -> num -> num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term)) -> CL_Term_Term)
    (D:num)
    (mt:num)
    (q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))) =
    CL_Semantics_mkPisAV (FST (SND q))
      (CL_Term_Term_mkAppN (CL_Term_Term_bvar (D + LENGTH (FST (SND q)) - 1 - mt))
         (FST (SND (SND q)) ++ [SND (SND (SND q))]))
End

(* Lean: ConLeche.Model.consList_prefix_getD  Model_Inductives_ClassGenStep.lean:63 *)
Theorem CL_Model_consList_prefix_getD:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(xs:'V list) (bs:'V list) (rho:num -> 'V) (k:num).
       k < LENGTH xs ==>
       CL_Semantics_consList (xs ++ bs) rho (LENGTH bs + LENGTH xs - 1 - k) =
         CL_List_getD xs k (CL_SetTheory_pt L))
Proof
  rpt strip_tac >>
  `LENGTH bs + LENGTH xs - 1 - k < LENGTH (xs ++ bs)` by
    (simp [] >> intLib.ARITH_TAC) >>
  `CL_Semantics_consList (xs ++ bs) rho (LENGTH bs + LENGTH xs - 1 - k) =
   CL_List_getD (xs ++ bs) (LENGTH (xs ++ bs) - 1 - (LENGTH bs + LENGTH xs - 1 - k))
     (CL_SetTheory_pt L)` by (irule CL_Semantics_consList_getD_of_lt >> simp []) >>
  `LENGTH (xs ++ bs) - 1 - (LENGTH bs + LENGTH xs - 1 - k) = k` by
    (simp [] >> intLib.ARITH_TAC) >>
  `k < LENGTH (xs ++ bs)` by (simp [] >> intLib.ARITH_TAC) >>
  simp [CL_List_getD_def, oEL_THM, EL_APPEND_EQN]
QED

Theorem classGen_interp_apps[local]:
  !L rho f args. CL_SetTheory L ==>
    CL_Semantics_interp L rho (CL_Term_Term_mkAppN f args) =
    FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho f)
      (MAP (CL_Semantics_interp L rho) args)
Proof
  simp [CL_Semantics_interp_mkAppN, FOLDL_MAP]
QED

(* Lean: ConLeche.Model.interp_genRb0  Model_Inductives_ClassGenStep.lean:71 *)
Theorem CL_Model_interp_genRb0:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (xs:'V list) (fs:'V list) (hs:'V list) (minPos:num).
       minPos < LENGTH xs ==>
       CL_Semantics_interp L (CL_Semantics_consList hs (CL_Semantics_consList (xs ++ fs) rho))
         (CL_Model_genRb0 (LENGTH xs) minPos (LENGTH fs) (LENGTH hs)) =
         FOLDL (CL_SetTheory_app L) (CL_List_getD xs minPos (CL_SetTheory_pt L)) (fs ++ hs))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_SetTheory L` (fn th => assume_tac th >>
    assume_tac (MATCH_MP (Q.SPEC `L` CL_Semantics_interp_prefVarsAV) th)) >>
  `MAP (CL_Semantics_interp L
     (CL_Semantics_consList hs (CL_Semantics_consList (xs ++ fs) rho)))
     (CL_Semantics_prefVarsAV (LENGTH fs) (LENGTH hs)) = fs` by
    (qpat_x_assum `!rP xs bs rho. _` (qspecl_then
       [`LENGTH fs`, `fs`, `hs`, `CL_Semantics_consList xs rho`] mp_tac) >>
     simp [CL_Semantics_consList_append]) >>
  `MAP (CL_Semantics_interp L
     (CL_Semantics_consList hs (CL_Semantics_consList (xs ++ fs) rho)))
     (CL_Semantics_prefVarsAV (LENGTH hs) 0) = hs` by
    (qpat_x_assum `!rP xs bs rho. _` (qspecl_then
       [`LENGTH hs`, `hs`, `[]`, `CL_Semantics_consList (xs ++ fs) rho`] mp_tac) >>
     simp []) >>
  `CL_Semantics_consList hs (CL_Semantics_consList (xs ++ fs) rho)
    (LENGTH hs + LENGTH fs + (LENGTH xs - 1 - minPos)) =
    CL_List_getD xs minPos (CL_SetTheory_pt L)` by
    (ONCE_REWRITE_TAC [GSYM CL_Semantics_consList_append] >>
     ONCE_REWRITE_TAC [GSYM APPEND_ASSOC] >>
     `LENGTH hs + LENGTH fs + (LENGTH xs - 1 - minPos) =
      LENGTH (fs ++ hs) + LENGTH xs - 1 - minPos` by
       (simp [] >> intLib.ARITH_TAC) >>
     pop_assum SUBST1_TAC >>
     irule CL_Model_consList_prefix_getD >> simp []) >>
  asm_simp_tac pure_ss
    [CL_Model_genRb0_def, classGen_interp_apps, MAP_APPEND, CL_Semantics_interp_def] >>
  REFL_TAC
QED

(* Lean: ConLeche.Model.IsTy_mkPisAV_of  Model_Inductives_ClassGenStep.lean:94 *)
Theorem CL_Model_IsTy_mkPisAV_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(tl:CL_Term_Term list) (sigma:num -> 'V) (CC:CL_Term_Term).
       (!(bs:'V list).
          CL_Semantics_SpineFit L sigma tl bs ==>
          CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_consList bs sigma) CC)) ==>
       CL_SetTheory_IsTy L (CL_Semantics_interp L sigma (CL_Semantics_mkPisAV tl CC)))
Proof
  rpt gen_tac >> strip_tac >> Cases_on `tl` >>
  simp [CL_Semantics_mkPisAV_def, CL_Semantics_interp_def, CL_SetModel_IsTy_piV] >>
  rpt gen_tac >> disch_then (qspec_then `[]` mp_tac) >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def]
QED

Theorem classGen_cons_agree[local]:
  !x sigma sigma' D.
    (!i. i < D ==> sigma i = sigma' i) ==>
    !i. i < D + 1 ==> CL_Semantics_cons x sigma i = CL_Semantics_cons x sigma' i
Proof
  rpt gen_tac >> strip_tac >> Cases >>
  simp [CL_Semantics_cons_def, GSYM ADD1]
QED

(* Lean: ConLeche.Model.lamTower_mem_piTower  Model_Inductives_ClassGenStep.lean:105 *)
Theorem CL_Model_lamTower_mem_piTower:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(tl:CL_Term_Term list) (D:num) (sigma:num -> 'V) (sigma':num -> 'V) (b:CL_Term_Term) (CC:CL_Term_Term).
       CL_Semantics_DomsBelow D tl ==>
       (!(i:num). i < D ==> sigma i = sigma' i) ==>
       (!(bs:'V list).
          CL_Semantics_SpineFit L sigma' tl bs ==>
          L.Mem (CL_Semantics_interp L (CL_Semantics_consList bs sigma) b)
            (CL_Semantics_interp L (CL_Semantics_consList bs sigma') CC)) ==>
       (!(bs:'V list).
          CL_Semantics_SpineFit L sigma' tl bs ==>
          CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_consList bs sigma') CC)) ==>
       L.Mem (CL_Semantics_interp L sigma (CL_Semantics_mkLamsAV tl b))
         (CL_Semantics_interp L sigma' (CL_Semantics_mkPisAV tl CC)))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `tl`
  >- (simp [CL_Semantics_mkPisAV_def, CL_Semantics_mkLamsAV_def] >>
      rpt strip_tac >>
      qpat_x_assum `!bs. _ ==> L.Mem _ _` (qspec_then `[]` mp_tac) >>
      simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def]) >>
  simp [CL_Semantics_DomsBelow_def, CL_Semantics_mkPisAV_def,
        CL_Semantics_mkLamsAV_def, CL_Semantics_interp_def] >>
  rpt strip_tac >>
  `CL_Semantics_interp L sigma h = CL_Semantics_interp L sigma' h` by
    (irule CL_Semantics_interp_congr_below >> metis_tac []) >>
  simp [] >> irule CL_SetModel_lamV_mem >> simp [] >> conj_tac
  >- (rpt strip_tac >> irule CL_Model_IsTy_mkPisAV_of >> simp [] >>
  rpt strip_tac >>
  qpat_x_assum `!bs. CL_Semantics_SpineFit L sigma' (h::tl) bs ==> CL_SetTheory_IsTy _ _`
    (qspec_then `x::bs` mp_tac) >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def]) >>
  rpt strip_tac >>
      qpat_x_assum `!D sigma sigma' b CC. _` (qspecl_then
        [`D + 1`, `CL_Semantics_cons x sigma`, `CL_Semantics_cons x sigma'`,
         `b`, `CC`] mp_tac) >>
      simp [] >> impl_tac
      >- (qspecl_then [`x`, `sigma`, `sigma'`, `D`] mp_tac classGen_cons_agree >> simp []) >>
      impl_tac
      >- (rpt strip_tac >>
          qpat_x_assum `!bs. CL_Semantics_SpineFit L sigma' (h::tl) bs ==> L.Mem _ _`
            (qspec_then `x::bs` mp_tac) >>
          simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def]) >>
      impl_tac
      >- (rpt strip_tac >>
          qpat_x_assum `!bs. CL_Semantics_SpineFit L sigma' (h::tl) bs ==> CL_SetTheory_IsTy _ _`
            (qspec_then `x::bs` mp_tac) >>
          simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def]) >>
      simp []
QED

(* Lean: ConLeche.Model.consList_congr_below  Model_Inductives_ClassGenStep.lean:145 *)
Theorem CL_Model_consList_congr_below:
  !(bs:'V list) (sigma:num -> 'V) (sigma':num -> 'V) (D:num).
    (!(i:num). i < D ==> sigma i = sigma' i) ==>
    (!(i:num). i < D + LENGTH bs ==> CL_Semantics_consList bs sigma i = CL_Semantics_consList bs sigma' i)
Proof
  Induct_on `bs` >> simp [CL_Semantics_consList_def] >>
  rpt strip_tac >>
  qpat_x_assum `!sigma sigma' D. _` (qspecl_then
    [`CL_Semantics_cons h sigma`, `CL_Semantics_cons h sigma'`, `D + 1`] mp_tac) >>
  impl_tac >- (qspecl_then [`h`, `sigma`, `sigma'`, `D`] mp_tac classGen_cons_agree >> simp []) >>
  disch_then irule >> intLib.ARITH_TAC
QED
