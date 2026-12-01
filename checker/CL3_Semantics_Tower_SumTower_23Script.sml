Theory CL3_Semantics_Tower_SumTower_23
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT_Term_Const CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_SetTheory_Core
  CL_Semantics_WellDenoted_1 CLT_Semantics_Tower_TowerKit CLT_SetModel_TupleTower CLT_SetTheory_Derive_TypeU
  CL_Semantics_Interp_1 CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT_SetModel_Value
  CL_SetTheory_Derive_Graphs_1 CL_SetModel_Ops_3 CLT_SetModel_Ops CLT_Verify_Denote_VClosed
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_TaggedSum_1
  CL3_SetModel_TupleTower_1 CL3_SetModel_TupleTower_2 CL3_SetModel_TupleTower_3 CL3_SetModel_TupleTower_4
  CL3_SetModel_TupleTower_5 CL3_SetModel_TupleTower_6 CL3_SetModel_TupleTower_7 CL3_SetModel_TupleTower_8
  CL3_SetModel_TupleTower_9 CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4
  CL3_Term_Syntax_1 CL3_Term_Syntax_2 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.mkTowerGoU_wellDenoted  Semantics_Tower_SumTower.lean:1687 *)
Theorem CL_Semantics_mkTowerGoU_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (E:CL_Term_Term) (Fs:CL_Term_Term list) (rhop:num -> 'V) (bs:'V list).
       CL_Semantics_FieldsOkB L w rhop (Fs ++ [E]) ==>
       CL_Semantics_SpineFit L rhop Fs bs ==>
       L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L (CL_Semantics_consList bs rhop) E) ==>
       CL_Semantics_WellDenoted L (CL_Semantics_consList bs rhop) (CL_Semantics_mkTowerGoU w Fs E))
Proof
  rpt strip_tac >> Cases_on `w = 0` >>
  gvs [CL_Semantics_mkTowerGoU_zero, CL_Semantics_WellDenoted_def,
       CL_Semantics_mkTowerGoU_pos] >>
  metis_tac [CL_Semantics_mkTowerGoUPos_wellDenoted]
QED

(* Lean: ConLeche.Semantics.uChains  Semantics_Tower_SumTower.lean:1698 *)
Definition CL_Semantics_uChains_def:
  (CL_Semantics_uChains : CL_Term_Term list list -> CL_Term_Term list list) (Fss:CL_Term_Term list list) =
    MAP (\(Fs:CL_Term_Term list). Fs ++ [CL_Semantics_idxEqAV []]) Fss
End

(* Lean: ConLeche.Semantics.uChains_getElem?  Semantics_Tower_SumTower.lean:1704 *)
Theorem CL_Semantics_uChains_getElemQ:
  !(Fss:CL_Term_Term list list) (j:num).
    oEL j (CL_Semantics_uChains Fss) =
      OPTION_MAP (\(Fs:CL_Term_Term list). Fs ++ [CL_Semantics_idxEqAV []]) (oEL j Fss)
Proof
  rw [CL_Semantics_uChains_def, oEL_THM, EL_MAP]
QED

(* Lean: ConLeche.Semantics.SumFieldsOkB_uChains  Semantics_Tower_SumTower.lean:1708 *)
Theorem CL_Semantics_SumFieldsOkB_uChains:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (rho:num -> 'V) (Fss:CL_Term_Term list list).
       CL_Semantics_SumFieldsOkB L w rho Fss ==>
       CL_Semantics_SumFieldsOkB L w rho (CL_Semantics_uChains Fss))
Proof
  rw [CL_Semantics_SumFieldsOkB_def, CL_Semantics_uChains_def, MEM_MAP] >>
  irule CL_Semantics_FieldsOkB_append_idxEq >>
  simp [CL_Semantics_EqsOk_def]
QED

(* Lean: ConLeche.Semantics.pt_mem_idxEqAV_nil  Semantics_Tower_SumTower.lean:1715 *)
Theorem CL_Semantics_pt_mem_idxEqAV_nil:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V). L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L rho (CL_Semantics_idxEqAV [])))
Proof
  simp [CL_Semantics_pt_mem_idxEqAV, CL_Semantics_EqAll_nil]
QED

(* Lean: ConLeche.Semantics.sumMkAV  Semantics_Tower_SumTower.lean:1721 *)
Definition CL_Semantics_sumMkAV_def:
  (CL_Semantics_sumMkAV : num -> num -> CL_Term_Term list -> CL_Term_Term list -> CL_Term_Term list list -> CL_Term_Term)
    (w:num)
    (j:num)
    (ds:CL_Term_Term list)
    (Fs:CL_Term_Term list)
    (Fss:CL_Term_Term list list) =
    CL_Semantics_mkLamsAV ds
      (CL_Semantics_sumInjAtAV w Fss (LENGTH Fs) (CL_Semantics_numeralAV j)
         (CL_Semantics_mkTowerGoU w Fs (CL_Semantics_idxEqAV [])))
End

(* Lean: ConLeche.Semantics.MkPreS  Semantics_Tower_SumTower.lean:1728 *)
Definition CL_Semantics_MkPreS_def:
  ((CL_Semantics_MkPreS : 'V CL_SetTheory_ops -> num -> num -> (num -> 'V) -> CL_Term_Term list -> CL_Term_Term list list -> CL_Term_Term -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (w:num)
     (j:num)
     (rho:num -> 'V)
     (Fs:CL_Term_Term list)
     (Fss:CL_Term_Term list list)
     (bodyC:CL_Term_Term)
     [] <=>
     CL_Semantics_SumFieldsOkB L w rho Fss /\
     oEL j Fss = SOME (Fs ++ [CL_Semantics_idxEqAV []]) /\
     (!(bs:'V list).
        CL_Semantics_SpineFit L rho Fs bs ==>
        (?(f:num -> 'V).
           CL_Semantics_interp L (CL_Semantics_consList bs rho) bodyC = CL_SetTheory_Tower_sumSet L w f /\
           L.Mem
             (if w = 0 then CL_SetTheory_pt L else CL_SetTheory_Tower_mkTower L (bs ++ [CL_SetTheory_pt L]))
             (f j)))) /\
  ((CL_Semantics_MkPreS : 'V CL_SetTheory_ops -> num -> num -> (num -> 'V) -> CL_Term_Term list -> CL_Term_Term list list -> CL_Term_Term -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (w:num)
     (j:num)
     (rho:num -> 'V)
     (Fs:CL_Term_Term list)
     (Fss:CL_Term_Term list list)
     (bodyC:CL_Term_Term)
     ((d:CL_Term_Term) :: (pds:CL_Term_Term list)) <=>
     CL_Semantics_WellDenoted L rho d /\
     CL_SetTheory_IsTy L (CL_Semantics_interp L rho d) /\
     (!(a:'V).
        L.Mem a (CL_Semantics_interp L rho d) ==>
        CL_Semantics_MkPreS L w j (CL_Semantics_cons a rho) Fs Fss bodyC pds))
End

(* Lean: ConLeche.Semantics.sumInj_at_fields  Semantics_Tower_SumTower.lean:1741 *)
Theorem CL_Semantics_sumInj_at_fields:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (j:num) (rhop:num -> 'V) (Fs:CL_Term_Term list) (Fss:CL_Term_Term list list) (bs:'V list).
       CL_Semantics_SumFieldsOkB L w rhop Fss ==>
       oEL j Fss = SOME (Fs ++ [CL_Semantics_idxEqAV []]) ==>
       CL_Semantics_SpineFit L rhop Fs bs ==>
       CL_Semantics_interp L (CL_Semantics_consList bs rhop)
         (CL_Semantics_sumInjAtAV w Fss (LENGTH Fs) (CL_Semantics_numeralAV j)
            (CL_Semantics_mkTowerGoU w Fs (CL_Semantics_idxEqAV []))) =
         CL_Semantics_injW L w j
           (if w = 0 then CL_SetTheory_pt L else CL_SetTheory_Tower_mkTower L (bs ++ [CL_SetTheory_pt L])) /\
       CL_Semantics_WellDenoted L (CL_Semantics_consList bs rhop)
         (CL_Semantics_sumInjAtAV w Fss (LENGTH Fs) (CL_Semantics_numeralAV j)
            (CL_Semantics_mkTowerGoU w Fs (CL_Semantics_idxEqAV []))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Semantics_FieldsOkB L w rhop (Fs ++ [CL_Semantics_idxEqAV []])` by
    (fs [CL_Semantics_SumFieldsOkB_def, oEL_EQ_EL] >> metis_tac [EL_MEM]) >>
  `LENGTH bs = LENGTH Fs` by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  `CL_Semantics_shiftE (LENGTH Fs) 0 (CL_Semantics_consList bs rhop) = rhop` by
    metis_tac [CL_Semantics_shiftE_consList] >>
  `L.Mem (CL_SetTheory_pt L)
     (CL_Semantics_interp L (CL_Semantics_consList bs rhop) (CL_Semantics_idxEqAV []))` by
    simp [CL_Semantics_pt_mem_idxEqAV_nil] >>
  `CL_Semantics_interp L (CL_Semantics_consList bs rhop)
       (CL_Semantics_mkTowerGoU w Fs (CL_Semantics_idxEqAV [])) =
     (if w = 0 then CL_SetTheory_pt L else
        CL_SetTheory_Tower_mkTower L (bs ++ [CL_SetTheory_pt L]))` by
    (irule CL_Semantics_mkTowerGoU_interp >>
     simp [] >> metis_tac [CL_Semantics_FieldsOkB_toBound]) >>
  `(w <> 0 ==> L.Mem (CL_Semantics_interp L (CL_Semantics_consList bs rhop)
        (CL_Semantics_mkTowerGoU w Fs (CL_Semantics_idxEqAV [])))
        (CL_Semantics_sumFibre L w rhop Fss j))` by
    (strip_tac >> simp [] >>
     `CL_Semantics_sumFibre L w rhop Fss j =
         CL_SetTheory_Tower_towerSet L w (LENGTH (Fs ++ [CL_Semantics_idxEqAV []]))
           (CL_Semantics_teleOfFields L rhop (Fs ++ [CL_Semantics_idxEqAV []]))` by
       metis_tac [CL_Semantics_sumFibre_of_getElemQ] >>
     PURE_ASM_REWRITE_TAC [] >> irule CL_Semantics_mkTower_mem_teleOfFields >>
     simp [CL_Semantics_spineFit_append_idxEq, CL_Semantics_EqAll_nil] >>
     metis_tac []) >>
  conj_tac
  >- (sg `CL_Semantics_interp L (CL_Semantics_consList bs rhop)
            (CL_Semantics_sumInjAtAV w Fss (LENGTH Fs) (CL_Semantics_numeralAV j)
               (CL_Semantics_mkTowerGoU w Fs (CL_Semantics_idxEqAV []))) =
          CL_Semantics_injW L w j (CL_Semantics_interp L (CL_Semantics_consList bs rhop)
             (CL_Semantics_mkTowerGoU w Fs (CL_Semantics_idxEqAV [])))`
      >- metis_tac [CL_Semantics_sumInjAtAV_interp, CL_Semantics_interp_numeralAV] >> simp []) >>
  metis_tac [CL_Semantics_sumInjAtAV_wellDenoted, CL_Semantics_interp_numeralAV,
             CL_Semantics_numeralAV_wellDenoted, CL_Semantics_mkTowerGoU_wellDenoted]
QED

(* Lean: ConLeche.Semantics.underTowerOkS_fields  Semantics_Tower_SumTower.lean:1767 *)
Theorem CL_Semantics_underTowerOkS_fields:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (j:num) (bodyC:CL_Term_Term) (rhop:num -> 'V) (Fs:CL_Term_Term list) (Fss:CL_Term_Term list list).
       CL_Semantics_SumFieldsOkB L w rhop Fss ==>
       oEL j Fss = SOME (Fs ++ [CL_Semantics_idxEqAV []]) ==>
       (!(bs:'V list).
          CL_Semantics_SpineFit L rhop Fs bs ==>
          (?(f:num -> 'V).
             CL_Semantics_interp L (CL_Semantics_consList bs rhop) bodyC = CL_SetTheory_Tower_sumSet L w f /\
             L.Mem
               (if w = 0 then
                  CL_SetTheory_pt L
                else
                  CL_SetTheory_Tower_mkTower L (bs ++ [CL_SetTheory_pt L]))
               (f j))) ==>
       (!(rest:CL_Term_Term list) (pre:CL_Term_Term list) (bs:'V list).
          Fs = pre ++ rest ==>
          CL_Semantics_SpineFit L rhop pre bs ==>
          CL_Semantics_UnderTowerOk L (CL_Semantics_consList bs rhop)
            (CL_Semantics_sumInjAtAV w Fss (LENGTH Fs) (CL_Semantics_numeralAV j)
               (CL_Semantics_mkTowerGoU w Fs (CL_Semantics_idxEqAV [])))
            bodyC
            rest))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >> ntac 3 disch_tac >>
  Induct_on `rest` >| [
    (simp [CL_Semantics_UnderTowerOk_def] >> rpt (gen_tac ORELSE disch_tac) >>
     `CL_Semantics_SpineFit L rhop Fs bs` by fs [] >>
     drule_all CL_Semantics_sumInj_at_fields >> strip_tac >>
     qpat_x_assum `!bs. _ ==> ?f. _` (qspec_then `bs` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     strip_tac >> simp [CL_Semantics_injW_mem, CL_SetTheory_Tower_IsTy_sumSet]),
  rpt (gen_tac ORELSE disch_tac) >>
  rename1 `CL_Semantics_UnderTowerOk _ _ _ _ (h :: rest)` >>
  `CL_Semantics_FieldsOkB L w rhop (Fs ++ [CL_Semantics_idxEqAV []])` by
    (fs [CL_Semantics_SumFieldsOkB_def, oEL_EQ_EL] >> metis_tac [EL_MEM]) >>
  `CL_Semantics_FieldsOkB L w (CL_Semantics_consList bs rhop)
       (h :: (rest ++ [CL_Semantics_idxEqAV []]))` by
    (irule CL_Semantics_FieldsOkB_drop >> simp [] >> qexists_tac `pre` >>
     qpat_x_assum `Fs = pre ++ h :: rest` SUBST_ALL_TAC >>
     PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >>
     qpat_x_assum `CL_Semantics_FieldsOkB _ _ _ _`
       (ASSUME_TAC o PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND]) >>
     simp []) >>
  pop_assum (strip_assume_tac o REWRITE_RULE [CL_Semantics_FieldsOkB_def]) >>
  simp [CL_Semantics_UnderTowerOk_def] >>
  rpt strip_tac >>
  `CL_Semantics_SpineFit L rhop (pre ++ [h]) (bs ++ [a])` by
    (irule CL_Semantics_SpineFit_append >> simp [CL_Semantics_SpineFit_def]) >>
  `Fs = (pre ++ [h]) ++ rest` by
    (PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!pre bs. _` (qspecl_then [`pre ++ [h]`, `bs ++ [a]`] mp_tac) >>
  simp [CL_Semantics_consList_append, CL_Semantics_consList_def] >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND, ADD1] >> simp []]
QED

(* Lean: ConLeche.Semantics.underTowerOk_of_mkPreS  Semantics_Tower_SumTower.lean:1801 *)
Theorem CL_Semantics_underTowerOk_of_mkPreS:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (j:num) (bodyC:CL_Term_Term) (Fs:CL_Term_Term list) (Fss:CL_Term_Term list list) (fds:CL_Term_Term list) (pds:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_MkPreS L w j rho Fs Fss bodyC pds ==>
       Fs = fds ==>
       CL_Semantics_UnderTowerOk L rho
         (CL_Semantics_sumInjAtAV w Fss (LENGTH Fs) (CL_Semantics_numeralAV j)
            (CL_Semantics_mkTowerGoU w Fs (CL_Semantics_idxEqAV [])))
         bodyC
         (pds ++ fds))
Proof
  gen_tac >> disch_tac >> rpt gen_tac >>
  qid_spec_tac `rho` >> qid_spec_tac `pds` >> Induct_on `pds` >| [
    simp [CL_Semantics_MkPreS_def] >> rpt strip_tac >>
    qpat_x_assum `Fs = fds` SUBST_ALL_TAC >>
    qpat_x_assum `CL_SetTheory L` (mp_tac o MATCH_MP CL_Semantics_underTowerOkS_fields) >>
    disch_then (qspecl_then [`w`, `j`, `bodyC`, `rho`, `fds`, `Fss`] mp_tac) >>
    simp [] >>
    disch_then (qspecl_then [`fds`, `[]`, `[]`] mp_tac) >>
    simp [CL_Semantics_consList_def, CL_Semantics_SpineFit_def],
    simp [CL_Semantics_MkPreS_def, CL_Semantics_UnderTowerOk_def] >>
    metis_tac []]
QED

(* Lean: ConLeche.Semantics.sumMkAV_mem  Semantics_Tower_SumTower.lean:1813 *)
Theorem CL_Semantics_sumMkAV_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (j:num) (bodyC:CL_Term_Term) (rho:num -> 'V) (Fss:CL_Term_Term list list) (pds:CL_Term_Term list) (fds:CL_Term_Term list).
       CL_Semantics_MkPreS L w j rho fds Fss bodyC pds ==>
       L.Mem (CL_Semantics_interp L rho (CL_Semantics_sumMkAV w j (pds ++ fds) fds Fss))
         (CL_Semantics_interp L rho (CL_Semantics_mkPisAV (pds ++ fds) bodyC)))
Proof
  rw [CL_Semantics_sumMkAV_def] >>
  metis_tac [CL_Semantics_mkLamsAV_mem, CL_Semantics_underTowerOk_of_mkPreS]
QED

(* Lean: ConLeche.Semantics.sumMkAV_wellDenoted  Semantics_Tower_SumTower.lean:1821 *)
Theorem CL_Semantics_sumMkAV_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (j:num) (bodyC:CL_Term_Term) (rho:num -> 'V) (Fss:CL_Term_Term list list) (pds:CL_Term_Term list) (fds:CL_Term_Term list).
       CL_Semantics_MkPreS L w j rho fds Fss bodyC pds ==>
       CL_Semantics_WellDenoted L rho (CL_Semantics_sumMkAV w j (pds ++ fds) fds Fss))
Proof
  rw [CL_Semantics_sumMkAV_def] >>
  metis_tac [CL_Semantics_mkLamsAV_wellDenoted, CL_Semantics_underTowerOk_of_mkPreS]
QED

(* Lean: ConLeche.Semantics.sumMkAV_fold  Semantics_Tower_SumTower.lean:1828 *)
Theorem CL_Semantics_sumMkAV_fold:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (j:num).
       w <> 0 ==>
       (!(pds:CL_Term_Term list) (fds:CL_Term_Term list) (Fss:CL_Term_Term list list) (rho:num -> 'V) (ass:'V list) (bs:'V list).
          CL_Semantics_SpineFit L rho pds ass ==>
          CL_Semantics_SpineFit L (CL_Semantics_consList ass rho) fds bs ==>
          CL_Semantics_SumFieldsOkB L w (CL_Semantics_consList ass rho) Fss ==>
          oEL j Fss = SOME (fds ++ [CL_Semantics_idxEqAV []]) ==>
          FOLDL (CL_SetTheory_app L)
            (CL_Semantics_interp L rho (CL_Semantics_sumMkAV w j (pds ++ fds) fds Fss))
            (ass ++ bs) =
            CL_SetTheory_Tower_inj L j (CL_SetTheory_Tower_mkTower L (bs ++ [CL_SetTheory_pt L]))))
Proof
  rw [CL_Semantics_sumMkAV_def] >>
  `CL_Semantics_SpineFit L rho (pds ++ fds) (ass ++ bs)` by
    metis_tac [CL_Semantics_SpineFit_append] >>
  simp [CL_Semantics_mkLamsAV_fold, CL_Semantics_consList_append] >>
  drule_all CL_Semantics_sumInj_at_fields >>
  simp [CL_Semantics_injW_pos]
QED

(* Lean: ConLeche.Semantics.sumMkAV_zero  Semantics_Tower_SumTower.lean:1845 *)
Theorem CL_Semantics_sumMkAV_zero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(j:num) (ds:CL_Term_Term list) (Fs:CL_Term_Term list) (Fss:CL_Term_Term list list) (rho:num -> 'V).
       CL_Semantics_interp L rho (CL_Semantics_sumMkAV 0 j ds Fs Fss) = CL_SetTheory_pt L)
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> Induct_on `ds`
  >- (simp [CL_Semantics_sumMkAV_def, CL_Semantics_mkLamsAV_def,
           CL_Semantics_sumInjAtAV_def, CL_Term_Term_mkAppN_def,
           CL_Semantics_interp_def, CL_SetModel_bval_def, CL_Term_lv_def, CL_List_getD_def, CL_Option_getD_def, oEL_def,
           CL_SetModel_psigmaMkV_eq_pt, CL_SetTheory_app_pt]) >>
  rpt gen_tac >>
  simp [CL_Semantics_sumMkAV_def, CL_Semantics_mkLamsAV_def, CL_Semantics_interp_lam] >>
  irule CL_SetModel_lamV_eq_pt >>
  fs [CL_Semantics_sumMkAV_def]
QED

(* Lean: ConLeche.Semantics.AppChainOk  Semantics_Tower_SumTower.lean:1860 *)
Definition CL_Semantics_AppChainOk_def:
  (CL_Semantics_AppChainOk : 'V CL_SetTheory_ops -> 'V -> 'V list -> bool) (L:'V CL_SetTheory_ops) (M:'V)
    (is:'V list) <=>
    !(l:num).
      l < LENGTH is ==>
      CL_SetModel_AppliesTo L (FOLDL (CL_SetTheory_app L) M (TAKE l is))
        (CL_List_getD is l (CL_SetTheory_pt L))
End

(* Lean: ConLeche.Semantics.mkAppN_wellDenoted_of_chain  Semantics_Tower_SumTower.lean:1865 *)
Theorem CL_Semantics_mkAppN_wellDenoted_of_chain:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(args:CL_Term_Term list) (f:CL_Term_Term) (sigma:num -> 'V).
       CL_Semantics_WellDenoted L sigma f ==>
       (!(a:CL_Term_Term). MEM a args ==> CL_Semantics_WellDenoted L sigma a) ==>
       CL_Semantics_AppChainOk L (CL_Semantics_interp L sigma f) (MAP (CL_Semantics_interp L sigma) args) ==>
       CL_Semantics_WellDenoted L sigma (CL_Term_Term_mkAppN f args) /\
       CL_Semantics_interp L sigma (CL_Term_Term_mkAppN f args) =
         FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L sigma f) (MAP (CL_Semantics_interp L sigma) args))
Proof
  gen_tac >> disch_tac >> Induct_on `args` >>
  simp [CL_Term_Term_mkAppN_def] >>
  rpt (gen_tac ORELSE disch_tac) >>
  `CL_Semantics_WellDenoted L sigma (CL_Term_Term_app f h)` by
    (simp [CL_Semantics_WellDenoted_def] >>
     qpat_x_assum `CL_Semantics_AppChainOk _ _ _`
       (qspec_then `0` mp_tac o REWRITE_RULE [CL_Semantics_AppChainOk_def]) >>
     fs [CL_List_getD_def, CL_Option_getD_def, oEL_def]) >>
  `CL_Semantics_AppChainOk L (CL_Semantics_interp L sigma (CL_Term_Term_app f h))
      (MAP (CL_Semantics_interp L sigma) args)` by
    (rw [CL_Semantics_AppChainOk_def] >>
     qpat_x_assum `CL_Semantics_AppChainOk _ _ _`
       (qspec_then `SUC l` mp_tac o REWRITE_RULE [CL_Semantics_AppChainOk_def]) >>
     simp [CL_Semantics_interp_app, CL_List_getD_def, CL_Option_getD_def, oEL_def, TAKE_def]) >>
  qpat_x_assum `!f sigma. _`
    (qspecl_then [`CL_Term_Term_app f h`, `sigma`] mp_tac) >>
  fs [CL_Semantics_interp_app]
QED

(* Lean: ConLeche.Semantics.srcVals  Semantics_Tower_SumTower.lean:1900 *)
Definition CL_Semantics_srcVals_def:
  (CL_Semantics_srcVals : 'V CL_SetTheory_ops -> 'V list -> num option list -> 'V list)
    (L:'V CL_SetTheory_ops)
    (is:'V list)
    (src:num option list) =
    MAP
      (\(s:num option).
         case s of SOME (l:num) => CL_List_getD is l (CL_SetTheory_pt L) | NONE => CL_SetTheory_pt L)
      src
End

(* Lean: ConLeche.Semantics.natSortMotiveAV_below  Semantics_Tower_SumTower.lean:1917 *)
Theorem CL_Semantics_natSortMotiveAV_below:
  !(w:num) (k:num). CL_Term_Term_bvarsBelow k (CL_Semantics_natSortMotiveAV w)
Proof
  simp [CL_Semantics_natSortMotiveAV_def, CL_Semantics_natAV_def,
        CL_Term_Term_bvarsBelow_def]
QED

(* Lean: ConLeche.Semantics.natRecAV_below  Semantics_Tower_SumTower.lean:1921 *)
Theorem CL_Semantics_natRecAV_below:
  !(u:num) (M:CL_Term_Term) (z:CL_Term_Term) (s:CL_Term_Term) (kx:CL_Term_Term) (k:num).
    CL_Term_Term_bvarsBelow k M ==>
    CL_Term_Term_bvarsBelow k z ==>
    CL_Term_Term_bvarsBelow k s ==>
    CL_Term_Term_bvarsBelow k kx ==>
    CL_Term_Term_bvarsBelow k (CL_Semantics_natRecAV u M z s kx)
Proof
  simp [CL_Semantics_natRecAV_def, CL_Term_Term_mkAppN_def,
        CL_Term_Term_bvarsBelow_def]
QED
