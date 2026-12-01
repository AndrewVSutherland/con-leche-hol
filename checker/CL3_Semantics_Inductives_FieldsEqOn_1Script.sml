Theory CL3_Semantics_Inductives_FieldsEqOn_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CL_Semantics_Interp_1 CLT_Semantics_Sat CLT_SetTheory_Core CL_Semantics_Sat_1 CL_SetModel_Ops_2
  CLT_Semantics_Tower_TowerKit CLT_SetModel_Ops CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.FieldsEqOn  Semantics_Inductives_FieldsEqOn.lean:30 *)
Definition CL_Semantics_FieldsEqOn_def:
  ((CL_Semantics_FieldsEqOn : 'V CL_SetTheory_ops -> CL_Term_Term list -> CL_Term_Term list -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     _
     []
     [] <=>
     T) /\
  ((CL_Semantics_FieldsEqOn : 'V CL_SetTheory_ops -> CL_Term_Term list -> CL_Term_Term list -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (Delta:CL_Term_Term list)
     ((A:CL_Term_Term) :: (As:CL_Term_Term list))
     ((B:CL_Term_Term) :: (Bs:CL_Term_Term list)) <=>
     (!(rho:num -> 'V).
        CL_Semantics_Sat L Delta rho ==> CL_Semantics_interp L rho A = CL_Semantics_interp L rho B) /\
     CL_Semantics_FieldsEqOn L (A :: Delta) As Bs) /\
  ((CL_Semantics_FieldsEqOn : 'V CL_SetTheory_ops -> CL_Term_Term list -> CL_Term_Term list -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     _
     _
     _ <=>
     F)
End

(* Lean: ConLeche.Semantics.FieldsEqOn.refl  Semantics_Inductives_FieldsEqOn.lean:40 *)
Theorem CL_Semantics_FieldsEqOn_refl:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Delta:CL_Term_Term list) (As:CL_Term_Term list). CL_Semantics_FieldsEqOn L Delta As As)
Proof
  rpt gen_tac >> strip_tac >> Induct_on `As` >>
  simp [CL_Semantics_FieldsEqOn_def]
QED

(* Lean: ConLeche.Semantics.FieldsEqOn.length_eq  Semantics_Inductives_FieldsEqOn.lean:44 *)
Theorem CL_Semantics_FieldsEqOn_length_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Delta:CL_Term_Term list) (As:CL_Term_Term list) (Bs:CL_Term_Term list).
       CL_Semantics_FieldsEqOn L Delta As Bs ==> LENGTH As = LENGTH Bs)
Proof
  rpt gen_tac >> strip_tac >> Induct_on `As` >>
  rpt gen_tac >> Cases_on `Bs` >>
  simp [CL_Semantics_FieldsEqOn_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.sat_cons_congr  Semantics_Inductives_FieldsEqOn.lean:51 *)
Theorem CL_Semantics_sat_cons_congr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Delta:CL_Term_Term list) (A:CL_Term_Term) (B:CL_Term_Term).
       (!(rho:num -> 'V).
          CL_Semantics_Sat L Delta rho ==> CL_Semantics_interp L rho A = CL_Semantics_interp L rho B) ==>
       (!(rho:num -> 'V). CL_Semantics_Sat L (A :: Delta) rho ==> CL_Semantics_Sat L (B :: Delta) rho))
Proof
  rpt strip_tac >>
  `CL_Semantics_Sat L Delta (\j. rho (j + 1))` by
    metis_tac [CL_Semantics_Sat_tail] >>
  `CL_Semantics_interp L (\j. rho (j + 1)) A =
   CL_Semantics_interp L (\j. rho (j + 1)) B` by metis_tac [] >>
  qpat_x_assum `CL_Semantics_Sat L (A::Delta) rho`
    (strip_assume_tac o REWRITE_RULE [CL_Semantics_Sat_def]) >>
  rw [CL_Semantics_Sat_def] >>
  rename1 `oEL i _ = SOME aa` >> Cases_on `i` >> gvs [oEL_def] >-
    (qpat_x_assum `!i Aa. _`
       (qspecl_then [`0`, `A`] mp_tac) >> simp [oEL_def]) >>
  qpat_x_assum `!i Aa. _`
    (qspecl_then [`SUC n`, `aa`] mp_tac) >> simp [oEL_def]
QED

(* Lean: ConLeche.Semantics.FieldsEqOn.spineFit_iff  Semantics_Inductives_FieldsEqOn.lean:65 *)
Theorem CL_Semantics_FieldsEqOn_spineFit_iff:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Delta:CL_Term_Term list) (As:CL_Term_Term list) (Bs:CL_Term_Term list).
       CL_Semantics_FieldsEqOn L Delta As Bs ==>
       (!(rho:num -> 'V).
          CL_Semantics_Sat L Delta rho ==>
          (!(fs:'V list). CL_Semantics_SpineFit L rho As fs <=> CL_Semantics_SpineFit L rho Bs fs)))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `As` >>
  rpt gen_tac >> rename1 `CL_Semantics_FieldsEqOn L Delta _ others ==> _` >>
  Cases_on `others` >> simp [CL_Semantics_FieldsEqOn_def] >>
  rpt strip_tac >> rename1 `CL_Semantics_SpineFit L _ _ vals <=> _` >>
  Cases_on `vals` >> simp [CL_Semantics_SpineFit_def] >>
  rename1 `CL_Semantics_FieldsEqOn L (A::Delta) As Bs` >>
  rename1 `L.Mem x (CL_Semantics_interp L rho B)` >>
  Cases_on `L.Mem x (CL_Semantics_interp L rho B)` >> simp [] >>
  `CL_Semantics_Sat L (A::Delta) (CL_Semantics_cons x rho)` by
    (irule CL_Semantics_Sat_cons >> simp []) >>
  qpat_x_assum `!Delta Bs. _` (qspec_then `A::Delta` irule) >>
  qexistsl_tac [`A`, `Delta`] >> simp []
QED

(* Lean: ConLeche.Semantics.spineFit_congr_all  Semantics_Inductives_FieldsEqOn.lean:82 *)
Theorem CL_Semantics_spineFit_congr_all:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(sigma:num -> 'V) (rho:num -> 'V) (Fs:CL_Term_Term list) (Gs:CL_Term_Term list).
       LENGTH Fs = LENGTH Gs ==>
       (!(i:num) (ass:'V list).
          i < LENGTH Fs ==>
          LENGTH ass = i ==>
          CL_Semantics_interp L (CL_Semantics_consList ass sigma)
            (CL_List_getD Fs i CL_Term_instInhabitedTerm) =
            CL_Semantics_interp L (CL_Semantics_consList ass rho)
              (CL_List_getD Gs i CL_Term_instInhabitedTerm)) ==>
       (!(fs:'V list). CL_Semantics_SpineFit L sigma Fs fs <=> CL_Semantics_SpineFit L rho Gs fs))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `Fs` >>
  rpt gen_tac >> rename1 `LENGTH _ = LENGTH others ==> _` >>
  Cases_on `others` >> simp_tac bool_ss [LENGTH, numTheory.NOT_SUC, SUC_NOT, prim_recTheory.INV_SUC_EQ] >>
  rpt strip_tac >> rename1 `CL_Semantics_SpineFit L _ _ vals <=> _` >>
  Cases_on `vals` >> simp [CL_Semantics_SpineFit_def] >>
  rename1 `L.Mem x (CL_Semantics_interp L sigma FF)` >>
  rename1 `L.Mem x (CL_Semantics_interp L rho GG)` >>
  `CL_Semantics_interp L sigma FF = CL_Semantics_interp L rho GG` by
    (qpat_x_assum `!ass. LENGTH ass < SUC _ ==> _` (qspec_then `[]` mp_tac) >>
     simp [CL_Semantics_consList_def, CL_List_getD_def, CL_Option_getD_def, oEL_def]) >>
  rename1 `CL_Semantics_SpineFit L (CL_Semantics_cons x sigma) Fs vals` >>
  rename1 `CL_Semantics_SpineFit L (CL_Semantics_cons x rho) Gs vals` >>
  `CL_Semantics_SpineFit L (CL_Semantics_cons x sigma) Fs vals <=>
   CL_Semantics_SpineFit L (CL_Semantics_cons x rho) Gs vals` by
    (qpat_x_assum `!sigma rho Gs. _` irule >> simp [] >> rpt strip_tac >>
     qpat_x_assum `!ass. LENGTH ass < SUC _ ==> _` (qspec_then `x::ass` mp_tac) >>
     simp [CL_Semantics_consList_def, CL_List_getD_def, oEL_def]) >>
  simp []
QED

(* Lean: ConLeche.Semantics.spineFit_congr_fit  Semantics_Inductives_FieldsEqOn.lean:103 *)
Theorem CL_Semantics_spineFit_congr_fit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(sigma:num -> 'V) (rho:num -> 'V) (Fs:CL_Term_Term list) (Gs:CL_Term_Term list).
       LENGTH Fs = LENGTH Gs ==>
       (!(i:num) (ass:'V list).
          i < LENGTH Fs ==>
          LENGTH ass = i ==>
          CL_Semantics_SpineFit L rho (TAKE i Gs) ass ==>
          CL_Semantics_interp L (CL_Semantics_consList ass sigma)
            (CL_List_getD Fs i CL_Term_instInhabitedTerm) =
            CL_Semantics_interp L (CL_Semantics_consList ass rho)
              (CL_List_getD Gs i CL_Term_instInhabitedTerm)) ==>
       (!(fs:'V list). CL_Semantics_SpineFit L sigma Fs fs <=> CL_Semantics_SpineFit L rho Gs fs))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `Fs` >>
  rpt gen_tac >> rename1 `LENGTH _ = LENGTH others ==> _` >>
  Cases_on `others` >> simp_tac bool_ss [LENGTH, numTheory.NOT_SUC, SUC_NOT, prim_recTheory.INV_SUC_EQ] >>
  rpt strip_tac >> rename1 `CL_Semantics_SpineFit L _ _ vals <=> _` >>
  Cases_on `vals` >> simp [CL_Semantics_SpineFit_def] >>
  rename1 `L.Mem x (CL_Semantics_interp L sigma FF)` >>
  rename1 `L.Mem x (CL_Semantics_interp L rho GG)` >>
  `CL_Semantics_interp L sigma FF = CL_Semantics_interp L rho GG` by
    (qpat_x_assum `!ass. LENGTH ass < SUC _ ==> _` (qspec_then `[]` mp_tac) >>
     simp [CL_Semantics_consList_def, CL_List_getD_def, CL_Option_getD_def,
           oEL_def, CL_Semantics_SpineFit_def]) >>
  Cases_on `L.Mem x (CL_Semantics_interp L rho GG)` >> simp [] >>
  qpat_x_assum `!sigma rho Gs. _` irule >> simp [] >> rpt strip_tac >>
  qpat_x_assum `!ass. LENGTH ass < SUC _ ==> _` (qspec_then `x::ass` mp_tac) >>
  simp [CL_Semantics_consList_def, CL_List_getD_def, oEL_def, TAKE_def,
        CL_Semantics_SpineFit_def]
QED

(* Lean: ConLeche.Semantics.FieldsEqOn.getD_eq  Semantics_Inductives_FieldsEqOn.lean:125 *)
Theorem CL_Semantics_FieldsEqOn_getD_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Delta:CL_Term_Term list) (As:CL_Term_Term list) (Bs:CL_Term_Term list).
       CL_Semantics_FieldsEqOn L Delta As Bs ==>
       (!(rho:num -> 'V).
          CL_Semantics_Sat L Delta rho ==>
          (!(l:num) (ass:'V list).
             l < LENGTH As ==>
             CL_Semantics_SpineFit L rho (TAKE l As) ass ==>
             CL_Semantics_interp L (CL_Semantics_consList ass rho)
               (CL_List_getD As l CL_Term_instInhabitedTerm) =
               CL_Semantics_interp L (CL_Semantics_consList ass rho)
                 (CL_List_getD Bs l CL_Term_instInhabitedTerm))))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `As` >>
  rpt gen_tac >> rename1 `CL_Semantics_FieldsEqOn L Delta _ others ==> _` >>
  Cases_on `others` >> simp [CL_Semantics_FieldsEqOn_def] >>
  rpt strip_tac >> Cases_on `l` >> Cases_on `ass` >>
  gvs [CL_Semantics_SpineFit_def, TAKE_def, CL_Semantics_consList_def,
       CL_List_getD_def, CL_Option_getD_def, oEL_def] >>
  rename1 `CL_Semantics_FieldsEqOn L (A::Delta) As Bs` >>
  rename1 `CL_Semantics_cons x rho` >>
  `CL_Semantics_Sat L (A::Delta) (CL_Semantics_cons x rho)` by
    (irule CL_Semantics_Sat_cons >> simp []) >>
  qpat_x_assum `!Delta Bs. _`
    (qspecl_then [`A::Delta`, `Bs`] mp_tac) >>
  simp [CL_List_getD_def, CL_Option_getD_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.interp_mkPisAV_congr  Semantics_Inductives_FieldsEqOn.lean:144 *)
Theorem CL_Semantics_interp_mkPisAV_congr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Delta:CL_Term_Term list) (abD:CL_Term_Term list) (abN:CL_Term_Term list) (B:CL_Term_Term).
       CL_Semantics_FieldsEqOn L Delta abD abN ==>
       (!(rho:num -> 'V).
          CL_Semantics_Sat L Delta rho ==>
          CL_Semantics_interp L rho (CL_Semantics_mkPisAV abD B) =
            CL_Semantics_interp L rho (CL_Semantics_mkPisAV abN B)))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `abD` >>
  rpt gen_tac >> rename1 `CL_Semantics_FieldsEqOn L Delta _ others ==> _` >>
  Cases_on `others` >> simp [CL_Semantics_FieldsEqOn_def] >>
  rpt strip_tac >> simp [CL_Semantics_mkPisAV_def, CL_Semantics_interp_pi] >>
  rename1 `CL_Semantics_FieldsEqOn L (A::Delta) abD abN` >>
  irule CL_SetModel_piV_congr >> simp [] >> rpt strip_tac >>
  rename1 `L.Mem x (CL_Semantics_interp L rho _)` >>
  `CL_Semantics_Sat L (A::Delta) (CL_Semantics_cons x rho)` by
    (irule CL_Semantics_Sat_cons >> simp []) >>
  qpat_x_assum `!Delta abN B. _` (qspec_then `A::Delta` irule) >>
  qexistsl_tac [`A`, `Delta`] >> simp []
QED
