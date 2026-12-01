Theory CL3_Semantics_Tower_SumTower_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Verify_Denote_VClosed CLT_Term_Subst CLT_Verify_Denote CLT_Semantics_Tower_TowerKit
  CL_Semantics_Tower_TowerKit_1 CL_Verify_Denote_VClosed_1 CLT_SetTheory_Basic CLT_SetTheory_Core
  CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Omega CL3_Term_Syntax_1 CL3_Term_Syntax_2
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.DomsBelow  Semantics_Tower_SumTower.lean:36 *)
Definition CL_Semantics_DomsBelow_def:
  ((CL_Semantics_DomsBelow : num -> CL_Term_Term list -> bool) (k:num) [] <=> T) /\
  ((CL_Semantics_DomsBelow : num -> CL_Term_Term list -> bool) (k:num)
     ((d:CL_Term_Term) :: (ds:CL_Term_Term list)) <=>
     CL_Term_Term_bvarsBelow k d /\ CL_Semantics_DomsBelow (k + 1) ds)
End

(* Lean: ConLeche.Semantics.domsBelow_append  Semantics_Tower_SumTower.lean:42 *)
Theorem CL_Semantics_domsBelow_append:
  !(Ds:CL_Term_Term list) (Es:CL_Term_Term list) (k:num).
    CL_Semantics_DomsBelow k Ds ==>
    CL_Semantics_DomsBelow (k + LENGTH Ds) Es ==>
    CL_Semantics_DomsBelow k (Ds ++ Es)
Proof
  Induct_on `Ds` >> simp [CL_Semantics_DomsBelow_def] >>
  rpt strip_tac >> first_x_assum irule >> simp [] >>
  REWRITE_TAC [GSYM ADD1] >> first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.Semantics.DomsBelow.getD_below  Semantics_Tower_SumTower.lean:51 *)
Theorem CL_Semantics_DomsBelow_getD_below:
  !(KK:num) (ds:CL_Term_Term list).
    CL_Semantics_DomsBelow KK ds ==>
    (!(k:num).
       k < LENGTH ds ==> CL_Term_Term_bvarsBelow (KK + k) (CL_List_getD ds k CL_Term_instInhabitedTerm))
Proof
  Induct_on `ds` >> simp [CL_Semantics_DomsBelow_def] >>
  rpt gen_tac >> strip_tac >> Cases_on `k` >>
  fs [CL_List_getD_def, CL_Option_getD_def, oEL_def] >>
  first_x_assum (qspec_then `KK + 1` (drule_then (qspec_then `n` mp_tac))) >>
  `KK + SUC n = (KK + 1) + n` by intLib.ARITH_TAC >>
  ASM_REWRITE_TAC []
QED

(* Lean: ConLeche.Semantics.VExprAux.bvarsBelow_liftN  Semantics_Tower_SumTower.lean:68 *)
Theorem CL_Semantics_VExprAux_bvarsBelow_liftN:
  !(n:num) (v:CL_Term_Term) (m:num) (k:num).
    CL_Term_Term_bvarsBelow m v ==> CL_Term_Term_bvarsBelow (m + n) (CL_Term_Term_liftN n v k)
Proof
  gen_tac >> Induct >> rw [CL_Term_Term_liftN_def, CL_Term_Term_bvarsBelow_def] >>
  TRY intLib.ARITH_TAC >>
  `m + (n + 1) = (m + 1) + n` by intLib.ARITH_TAC >>
  ASM_REWRITE_TAC [] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.VExprAux.bvarsBelow_mkAppN  Semantics_Tower_SumTower.lean:117 *)
Theorem CL_Semantics_VExprAux_bvarsBelow_mkAppN:
  !(ass:CL_Term_Term list) (f:CL_Term_Term) (k:num).
    CL_Term_Term_bvarsBelow k f ==>
    (!(a:CL_Term_Term). MEM a ass ==> CL_Term_Term_bvarsBelow k a) ==>
    CL_Term_Term_bvarsBelow k (CL_Term_Term_mkAppN f ass)
Proof
  Induct_on `ass` >> simp [CL_Term_Term_mkAppN_def, CL_Term_Term_bvarsBelow_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Semantics.towerBodyAVPos_below  Semantics_Tower_SumTower.lean:132 *)
Theorem CL_Semantics_towerBodyAVPos_below:
  !(w:num) (Fs:CL_Term_Term list) (k:num).
    CL_Semantics_DomsBelow k Fs ==> CL_Term_Term_bvarsBelow k (CL_Semantics_towerBodyAVPos w Fs)
Proof
  gen_tac >> Induct_on `Fs` >>
  simp [CL_Semantics_DomsBelow_def, CL_Semantics_towerBodyAVPos_def,
        CL_Term_Term_bvarsBelow_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.sqBodyAV_below  Semantics_Tower_SumTower.lean:141 *)
Theorem CL_Semantics_sqBodyAV_below:
  !(Fs:CL_Term_Term list) (k:num).
    CL_Semantics_DomsBelow k Fs ==> CL_Term_Term_bvarsBelow k (CL_Semantics_sqBodyAV Fs)
Proof
  Induct_on `Fs` >>
  simp [CL_Semantics_DomsBelow_def, CL_Semantics_sqBodyAV_def, CL_Semantics_negAV_def,
        CL_Term_Term_bvarsBelow_def] >> metis_tac []
QED

(* Lean: ConLeche.Semantics.towerBodyAV_below  Semantics_Tower_SumTower.lean:150 *)
Theorem CL_Semantics_towerBodyAV_below:
  !(w:num) (Fs:CL_Term_Term list) (k:num).
    CL_Semantics_DomsBelow k Fs ==> CL_Term_Term_bvarsBelow k (CL_Semantics_towerBodyAV w Fs)
Proof
  rw [CL_Semantics_towerBodyAV_def] >>
  metis_tac [CL_Semantics_sqBodyAV_below, CL_Semantics_towerBodyAVPos_below]
QED

(* Lean: ConLeche.Semantics.projNV_below  Semantics_Tower_SumTower.lean:158 *)
Theorem CL_Semantics_projNV_below:
  !(i:num) (e:CL_Term_Term) (k:num).
    CL_Term_Term_bvarsBelow k e ==> CL_Term_Term_bvarsBelow k (CL_Verify_projNV i e)
Proof
  Induct_on `i` >> simp [CL_Verify_projNV_def, CL_Term_Term_bvarsBelow_def] >>
  metis_tac [CL_Term_Term_bvarsBelow_def]
QED

(* Lean: ConLeche.Semantics.mkTowerGoPos_below  Semantics_Tower_SumTower.lean:165 *)
Theorem CL_Semantics_mkTowerGoPos_below:
  !(w:num) (Fs:CL_Term_Term list) (k:num).
    CL_Semantics_DomsBelow k Fs ==> CL_Term_Term_bvarsBelow (k + LENGTH Fs) (CL_Semantics_mkTowerGoPos w Fs)
Proof
  gen_tac >> Induct_on `Fs` >>
  simp [CL_Semantics_mkTowerGoPos_def, CL_Semantics_DomsBelow_def, CL_Term_Term_bvarsBelow_def] >>
  rpt gen_tac >> strip_tac >>
  `k + SUC (LENGTH Fs) = k + (LENGTH Fs + 1)` by intLib.ARITH_TAC >>
  `k + SUC (LENGTH Fs) = (k + 1) + LENGTH Fs` by intLib.ARITH_TAC >>
  `k + (SUC (LENGTH Fs) + 1) = (k + 1) + (LENGTH Fs + 1)` by intLib.ARITH_TAC >>
  `CL_Term_Term_bvarsBelow (k + 1) (CL_Semantics_towerBodyAV w Fs)`
    by metis_tac [CL_Semantics_towerBodyAV_below] >>
  rpt conj_tac >> TRY intLib.ARITH_TAC >>
  metis_tac [CL_Semantics_VExprAux_bvarsBelow_liftN]
QED

(* Lean: ConLeche.Semantics.mkTowerGo_below  Semantics_Tower_SumTower.lean:190 *)
Theorem CL_Semantics_mkTowerGo_below:
  !(w:num) (Fs:CL_Term_Term list) (k:num).
    CL_Semantics_DomsBelow k Fs ==> CL_Term_Term_bvarsBelow (k + LENGTH Fs) (CL_Semantics_mkTowerGo w Fs)
Proof
  rw [CL_Semantics_mkTowerGo_def, CL_Term_Term_bvarsBelow_def] >>
  metis_tac [CL_Semantics_mkTowerGoPos_below]
QED

(* Lean: ConLeche.Semantics.mkLamsAV_below  Semantics_Tower_SumTower.lean:198 *)
Theorem CL_Semantics_mkLamsAV_below:
  !(ds:CL_Term_Term list) (b:CL_Term_Term) (k:num).
    CL_Semantics_DomsBelow k ds ==>
    CL_Term_Term_bvarsBelow (k + LENGTH ds) b ==>
    CL_Term_Term_bvarsBelow k (CL_Semantics_mkLamsAV ds b)
Proof
  Induct_on `ds` >>
  simp [CL_Semantics_DomsBelow_def, CL_Semantics_mkLamsAV_def, CL_Term_Term_bvarsBelow_def] >>
  rpt strip_tac >> first_x_assum irule >> simp [] >>
  REWRITE_TAC [GSYM ADD1] >> first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.Semantics.stripPisAV_below  Semantics_Tower_SumTower.lean:213 *)
Theorem CL_Semantics_stripPisAV_below:
  !(n:num) (e:CL_Term_Term) (ps:CL_Term_Term list) (b:CL_Term_Term) (k:num).
    CL_Semantics_stripPisAV n e = SOME (ps, b) ==>
    CL_Term_Term_bvarsBelow k e ==>
    CL_Semantics_DomsBelow k ps /\ CL_Term_Term_bvarsBelow (k + n) b
Proof
  Induct_on `n` >- simp [CL_Semantics_stripPisAV_def, CL_Semantics_DomsBelow_def] >>
  Cases_on `e` >> simp [CL_Semantics_stripPisAV_def, CL_Term_Term_bvarsBelow_def, EXISTS_PROD] >>
  rw [CL_Semantics_DomsBelow_def] >>
  fs [CL_Semantics_DomsBelow_def] >>
  `k + SUC n = (k + 1) + n` by intLib.ARITH_TAC >>
  `k + (n + 1) = (k + 1) + n` by intLib.ARITH_TAC >> metis_tac []
QED

(* Lean: ConLeche.Semantics.liftN_eq_self_of_closed  Semantics_Tower_SumTower.lean:241 *)
Theorem CL_Semantics_liftN_eq_self_of_closed:
  !(e:CL_Term_Term). CL_Term_Term_bvarsBelow 0 e ==> (!(k:num) (n:num). CL_Term_Term_liftN n e k = e)
Proof
  metis_tac [CL_Term_Term_liftN_eq_self, CL_Term_Term_bvarsBelow_mono, ZERO_LESS_EQ]
QED

(* Lean: ConLeche.Semantics.natAV  Semantics_Tower_SumTower.lean:279 *)
Definition CL_Semantics_natAV_def:
  (CL_Semantics_natAV : CL_Term_Term) = CL_Term_Term_const CL_Term_BConst_nat []
End

(* Lean: ConLeche.Semantics.numeralAV  Semantics_Tower_SumTower.lean:282 *)
Definition CL_Semantics_numeralAV_def:
  (CL_Semantics_numeralAV : num -> CL_Term_Term) 0 = CL_Term_Term_const CL_Term_BConst_natZero [] /\
  (CL_Semantics_numeralAV : num -> CL_Term_Term) (SUC (i:num)) =
    CL_Term_Term_app (CL_Term_Term_const CL_Term_BConst_natSucc []) (CL_Semantics_numeralAV i)
End

(* Lean: ConLeche.Semantics.natzero_eq_vnat  Semantics_Tower_SumTower.lean:287 *)
Theorem CL_Semantics_natzero_eq_vnat:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> CL_SetTheory_natzero L = CL_SetTheory_vnat L 0
Proof
  simp [CL_SetTheory_natzero_def, CL_SetTheory_vnat_def]
QED
