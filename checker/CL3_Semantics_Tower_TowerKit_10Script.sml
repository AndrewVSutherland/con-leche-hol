Theory CL3_Semantics_Tower_TowerKit_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_Semantics_WellDenoted CLT_SetTheory_Core
  CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Pt CL_SetTheory_Derive_TypeU_1 CL_Semantics_Tower_TowerKit_1
  CLT_Semantics_Tower_TowerKit CLT_SetTheory_Derive_Graphs CL_SetModel_Ops_3 CLT_SetModel_Ops
  CL_Semantics_WellDenoted_1 CL_Semantics_Interp_1 CLT_Term_Subst CL3_Semantics_Interp_1
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.FieldsOkB.spineTy  Semantics_Tower_TowerKit.lean:725 *)
Theorem CL_Semantics_FieldsOkB_spineTy:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Fs:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_FieldsOkB L w rho Fs ==> CL_Semantics_SpineTy L rho Fs)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct >>
  rw [CL_Semantics_FieldsOkB_def, CL_Semantics_SpineTy_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.spineFit_eq_of_cond  Semantics_Tower_TowerKit.lean:731 *)
Theorem CL_Semantics_spineFit_eq_of_cond:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Fs:CL_Term_Term list) (rho:num -> 'V) (ass:'V list) (bs:'V list).
       CL_Semantics_SpineTy L rho Fs ==>
       CL_Semantics_SpineFit L rho Fs ass ==>
       CL_Semantics_SpineFit L rho Fs bs ==>
       (!(p:'V # 'V).
          MEM p (ZIP (ass, bs)) ==>
          FST p <> CL_SetTheory_pt L ==>
          SND p <> CL_SetTheory_pt L ==>
          FST p = SND p) ==>
       ass = bs)
Proof
  gen_tac >> strip_tac >> Induct_on `Fs` >>
  rpt gen_tac >> Cases_on `ass` >> Cases_on `bs` >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_SpineTy_def, ZIP] >>
  rpt disch_tac >> rename1 `a = b /\ as0 = bs0` >>
  rename1 `CL_SetTheory_IsTy L (CL_Semantics_interp L rho F0)` >>
  `a = b` by
    (qspecl_then [`L`,`CL_Semantics_interp L rho F0`,`a`,`b`] mp_tac CL_SetTheory_IsTy_eq_of_ne_pt >>
     simp [] >> qpat_x_assum `!p:'V # 'V. _` (qspec_then `(a,b)` mp_tac) >> simp []) >>
  gvs [] >> metis_tac []
QED

Theorem tower10_spineFit_length_eq[local]:
  !L Fs rho ass.
    CL_Semantics_SpineFit L rho Fs ass ==> LENGTH ass = LENGTH Fs
Proof
  gen_tac >> Induct_on `Fs` >> rpt gen_tac >> Cases_on `ass` >>
  rw [CL_Semantics_SpineFit_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.spineFit_eq_of_cond_getD  Semantics_Tower_TowerKit.lean:749 *)
Theorem CL_Semantics_spineFit_eq_of_cond_getD:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Fs:CL_Term_Term list) (rho:num -> 'V) (ass:'V list) (bs:'V list).
       CL_Semantics_SpineTy L rho Fs ==>
       CL_Semantics_SpineFit L rho Fs ass ==>
       CL_Semantics_SpineFit L rho Fs bs ==>
       (!(i:num).
          i < LENGTH Fs ==>
          CL_List_getD ass i (CL_SetTheory_pt L) <> CL_SetTheory_pt L ==>
          CL_List_getD bs i (CL_SetTheory_pt L) <> CL_SetTheory_pt L ==>
          CL_List_getD ass i (CL_SetTheory_pt L) = CL_List_getD bs i (CL_SetTheory_pt L)) ==>
       ass = bs)
Proof
  gen_tac >> strip_tac >> rpt gen_tac >> rpt disch_tac >>
  qspecl_then [`Fs`,`rho`,`ass`,`bs`] mp_tac
    (MATCH_MP CL_Semantics_spineFit_eq_of_cond (ASSUME ``CL_SetTheory (L:'V CL_SetTheory_ops)``)) >>
  simp [] >> disch_then irule >>
  `LENGTH ass = LENGTH Fs /\ LENGTH bs = LENGTH Fs` by
     metis_tac [tower10_spineFit_length_eq] >>
  rpt strip_tac >> qpat_x_assum `MEM p _` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `i < LENGTH (ZIP (ass,bs))` >>
  `i < LENGTH Fs` by fs [] >>
  `EL i (ZIP (ass,bs)) = (EL i ass, EL i bs)` by simp [EL_ZIP] >>
  fs [] >> qpat_x_assum `!i. i < LENGTH Fs ==> _` (qspec_then `i` mp_tac) >>
  simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM]
QED

(* Lean: ConLeche.Semantics.stripPisAV_eq_mkPis  Semantics_Tower_TowerKit.lean:776 *)
Theorem CL_Semantics_stripPisAV_eq_mkPis:
  !(n:num) (e:CL_Term_Term) (ps:CL_Term_Term list) (b:CL_Term_Term).
    CL_Semantics_stripPisAV n e = SOME (ps, b) ==> e = CL_Semantics_mkPisAV ps b /\ LENGTH ps = n
Proof
  Induct_on `n` >- simp [CL_Semantics_stripPisAV_def, CL_Semantics_mkPisAV_def] >>
  Cases_on `e` >> rw [CL_Semantics_stripPisAV_def, OPTION_MAP_EQ_SOME, EXISTS_PROD] >>
  gvs [CL_Semantics_mkPisAV_def] >> res_tac >> simp []
QED

(* Lean: ConLeche.Semantics.mkLamsAV_fold  Semantics_Tower_TowerKit.lean:793 *)
Theorem CL_Semantics_mkLamsAV_fold:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ds:CL_Term_Term list) (b:CL_Term_Term) (rho:num -> 'V) (ass:'V list).
       CL_Semantics_SpineFit L rho ds ass ==>
       FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho (CL_Semantics_mkLamsAV ds b)) ass =
         CL_Semantics_interp L (CL_Semantics_consList ass rho) b)
Proof
  gen_tac >> strip_tac >> Induct_on `ds` >> rpt gen_tac >> Cases_on `ass` >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_mkLamsAV_def,
        CL_Semantics_consList_def, CL_Semantics_interp_def] >>
  strip_tac >> simp [CL_SetModel_app_lamV]
QED

(* Lean: ConLeche.Semantics.UnderTowerOk  Semantics_Tower_TowerKit.lean:818 *)
Definition CL_Semantics_UnderTowerOk_def:
  ((CL_Semantics_UnderTowerOk : 'V CL_SetTheory_ops -> (num -> 'V) -> CL_Term_Term -> CL_Term_Term -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (rho:num -> 'V)
     (b:CL_Term_Term)
     (TT:CL_Term_Term)
     [] <=>
     CL_Semantics_WellDenoted L rho b /\
     L.Mem (CL_Semantics_interp L rho b) (CL_Semantics_interp L rho TT) /\
     CL_SetTheory_IsTy L (CL_Semantics_interp L rho TT)) /\
  ((CL_Semantics_UnderTowerOk : 'V CL_SetTheory_ops -> (num -> 'V) -> CL_Term_Term -> CL_Term_Term -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (rho:num -> 'V)
     (b:CL_Term_Term)
     (TT:CL_Term_Term)
     ((d:CL_Term_Term) :: (ds:CL_Term_Term list)) <=>
     CL_Semantics_WellDenoted L rho d /\
     CL_SetTheory_IsTy L (CL_Semantics_interp L rho d) /\
     (!(a:'V).
        L.Mem a (CL_Semantics_interp L rho d) ==>
        CL_Semantics_UnderTowerOk L (CL_Semantics_cons a rho) b TT ds))
End

(* Lean: ConLeche.Semantics.underTowerOk_res_IsTy  Semantics_Tower_TowerKit.lean:827 *)
Theorem CL_Semantics_underTowerOk_res_IsTy:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(b:CL_Term_Term) (TT:CL_Term_Term) (ds:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_UnderTowerOk L rho b TT ds ==>
       CL_SetTheory_IsTy L (CL_Semantics_interp L rho (CL_Semantics_mkPisAV ds TT)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> Cases_on `ds` >>
  simp [CL_Semantics_UnderTowerOk_def, CL_Semantics_mkPisAV_def,
        CL_Semantics_interp_def, CL_SetModel_IsTy_piV]
QED

(* Lean: ConLeche.Semantics.mkLamsAV_mem  Semantics_Tower_TowerKit.lean:835 *)
Theorem CL_Semantics_mkLamsAV_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(b:CL_Term_Term) (TT:CL_Term_Term) (ds:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_UnderTowerOk L rho b TT ds ==>
       L.Mem (CL_Semantics_interp L rho (CL_Semantics_mkLamsAV ds b))
         (CL_Semantics_interp L rho (CL_Semantics_mkPisAV ds TT)))
Proof
  gen_tac >> strip_tac >> ntac 2 gen_tac >> Induct_on `ds` >>
  simp [CL_Semantics_UnderTowerOk_def, CL_Semantics_mkLamsAV_def,
        CL_Semantics_mkPisAV_def, CL_Semantics_interp_def] >>
  rpt strip_tac >> irule CL_SetModel_lamV_mem >> simp [] >>
  rpt strip_tac >> metis_tac [CL_Semantics_underTowerOk_res_IsTy]
QED

(* Lean: ConLeche.Semantics.mkLamsAV_wellDenoted  Semantics_Tower_TowerKit.lean:851 *)
Theorem CL_Semantics_mkLamsAV_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(b:CL_Term_Term) (TT:CL_Term_Term) (ds:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_UnderTowerOk L rho b TT ds ==>
       CL_Semantics_WellDenoted L rho (CL_Semantics_mkLamsAV ds b))
Proof
  gen_tac >> strip_tac >> ntac 2 gen_tac >> Induct_on `ds` >>
  rw [CL_Semantics_UnderTowerOk_def, CL_Semantics_mkLamsAV_def,
      CL_Semantics_WellDenoted_lam] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.shiftE_consList_add  Semantics_Tower_TowerKit.lean:896 *)
Theorem CL_Semantics_shiftE_consList_add:
  !(bs:'V list) (j:num) (rho:num -> 'V).
    CL_Semantics_shiftE (LENGTH bs + j) 0 (CL_Semantics_consList bs rho) = CL_Semantics_shiftE j 0 rho
Proof
  Induct_on `bs` >- simp [CL_Semantics_consList_def] >>
  simp_tac std_ss [LENGTH, CL_Semantics_consList_def] >>
  rpt gen_tac >> `SUC (LENGTH bs) + j = LENGTH bs + (j + 1)` by decide_tac >>
  asm_simp_tac std_ss [CL_Semantics_shiftE_succ_cons]
QED

(* Lean: ConLeche.Semantics.shiftE_consList  Semantics_Tower_TowerKit.lean:907 *)
Theorem CL_Semantics_shiftE_consList:
  !(bs:'V list) (rho:num -> 'V). CL_Semantics_shiftE (LENGTH bs) 0 (CL_Semantics_consList bs rho) = rho
Proof
  rpt gen_tac >>
  mp_tac (Q.SPECL [`bs`,`0`,`rho`] CL_Semantics_shiftE_consList_add) >>
  simp [CL_Semantics_shiftE_zero_zero]
QED

(* Lean: ConLeche.Semantics.consList_apply_add  Semantics_Tower_TowerKit.lean:915 *)
Theorem CL_Semantics_consList_apply_add:
  !(bs:'V list) (rho:num -> 'V) (i:num). CL_Semantics_consList bs rho (i + LENGTH bs) = rho i
Proof
  Induct_on `bs` >- simp [CL_Semantics_consList_def] >>
  simp_tac std_ss [LENGTH, CL_Semantics_consList_def] >>
  rpt gen_tac >> `i + SUC (LENGTH bs) = (i + 1) + LENGTH bs` by decide_tac >>
  asm_simp_tac std_ss [GSYM ADD1, CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Semantics.consList_getD_of_lt  Semantics_Tower_TowerKit.lean:925 *)
Theorem CL_Semantics_consList_getD_of_lt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ass:'V list) (sigma:num -> 'V) (k:num).
       k < LENGTH ass ==>
       CL_Semantics_consList ass sigma k = CL_List_getD ass (LENGTH ass - 1 - k) (CL_SetTheory_pt L))
Proof
  gen_tac >> strip_tac >> Induct_on `ass` >>
  simp [CL_Semantics_consList_def] >> rpt strip_tac >>
  Cases_on `k < LENGTH ass`
  >- (`SUC (LENGTH ass) - 1 - k = SUC (LENGTH ass - 1 - k)` by decide_tac >>
      simp [CL_List_getD_def, oEL_def] >> metis_tac [CL_List_getD_def]) >>
  `k = LENGTH ass` by decide_tac >> gvs [] >>
  mp_tac (Q.SPECL [`ass`,`CL_Semantics_cons h sigma`,`0`] CL_Semantics_consList_apply_add) >>
  simp [CL_List_getD_def, oEL_def, CL_Option_getD_def,
        CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Semantics.mkTowerGoPos  Semantics_Tower_TowerKit.lean:941 *)
Definition CL_Semantics_mkTowerGoPos_def:
  (CL_Semantics_mkTowerGoPos : num -> CL_Term_Term list -> CL_Term_Term) (w:num) [] =
    CL_Term_Term_const CL_Term_BConst_punitUnit [w] /\
  (CL_Semantics_mkTowerGoPos : num -> CL_Term_Term list -> CL_Term_Term) (w:num)
    ((FF:CL_Term_Term) :: (Fs:CL_Term_Term list)) =
    CL_Term_Term_app
      (CL_Term_Term_app
         (CL_Term_Term_app
            (CL_Term_Term_app (CL_Term_Term_const CL_Term_BConst_psigmaMk [w; w])
               (CL_Term_Term_liftN (LENGTH Fs + 1) FF 0))
            (CL_Term_Term_lam (CL_Term_Term_liftN (LENGTH Fs + 1) FF 0)
               (CL_Term_Term_liftN (LENGTH Fs + 1) (CL_Semantics_towerBodyAV w Fs) 1)))
         (CL_Term_Term_bvar (LENGTH Fs)))
      (CL_Semantics_mkTowerGoPos w Fs)
End

(* Lean: ConLeche.Semantics.mkTowerGo  Semantics_Tower_TowerKit.lean:953 *)
Definition CL_Semantics_mkTowerGo_def:
  (CL_Semantics_mkTowerGo : num -> CL_Term_Term list -> CL_Term_Term) (w:num) (Fs:CL_Term_Term list) =
    if w = 0 then CL_Term_Term_const CL_Term_BConst_punitUnit [] else CL_Semantics_mkTowerGoPos w Fs
End

(* Lean: ConLeche.Semantics.mkTowerGo_zero  Semantics_Tower_TowerKit.lean:960 *)
Theorem CL_Semantics_mkTowerGo_zero:
  !(Fs:CL_Term_Term list). CL_Semantics_mkTowerGo 0 Fs = CL_Term_Term_const CL_Term_BConst_punitUnit []
Proof
  simp [CL_Semantics_mkTowerGo_def]
QED

(* Lean: ConLeche.Semantics.mkTowerGo_pos  Semantics_Tower_TowerKit.lean:963 *)
Theorem CL_Semantics_mkTowerGo_pos:
  !(w:num).
    w <> 0 ==> (!(Fs:CL_Term_Term list). CL_Semantics_mkTowerGo w Fs = CL_Semantics_mkTowerGoPos w Fs)
Proof
  simp [CL_Semantics_mkTowerGo_def]
QED
