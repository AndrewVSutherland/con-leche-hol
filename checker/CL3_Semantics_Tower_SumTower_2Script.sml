Theory CL3_Semantics_Tower_SumTower_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Basic CLT_SetTheory_Core CLT_SetTheory_Derive_Omega CLT_Semantics_Interp CLT_Term_Const CLT_Prelude
  CLT_SetTheory_Derive_Graphs CLT_SetModel_Value CLT_SetModel_Ops CLT_Term_Syntax CL_SetModel_Ops_2
  CLT_Semantics_WellDenoted CL_Semantics_WellDenoted_1 CLT_Verify_Denote_VClosed CL_Semantics_Interp_1
  CLT_SetTheory_Derive_Pt CL_SetTheory_Derive_Graphs_1 CLT_SetTheory_Derive_Natrec CL_SetModel_Ops_3
  CLT_SetTheory_Derive_Univ CL_SetTheory_Derive_Univ_1 CL_SetTheory_Derive_TypeU_1 CL_SetModel_Ops_1
  CLT_SetTheory_Derive_TypeU CLT_Term_Subst CL3_SetTheory_Derive_Omega_1 CL3_SetTheory_Derive_Omega_2
  CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4
  CL3_SetTheory_Derive_Univ_1 CL3_Term_Syntax_1 CL3_Term_Syntax_2 CL3_SetTheory_Basic_1 CL3_SetModel_Ops_1
  CL3_SetModel_Ops_2 CL3_Semantics_Tower_SumTower_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.natsucc_eq_vsucc  Semantics_Tower_SumTower.lean:290 *)
Theorem CL_Semantics_natsucc_eq_vsucc:
  !(L:'V CL_SetTheory_ops). CL_SetTheory L ==> (!(n:'V). CL_SetTheory_natsucc L n = CL_SetTheory_vsucc L n)
Proof
  simp [CL_SetTheory_natsucc_def]
QED

(* Lean: ConLeche.Semantics.interp_numeralAV  Semantics_Tower_SumTower.lean:293 *)
Theorem CL_Semantics_interp_numeralAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(i:num) (rho:num -> 'V). CL_Semantics_interp L rho (CL_Semantics_numeralAV i) = CL_SetTheory_vnat L i)
Proof
  rpt gen_tac >> strip_tac >> Induct_on `i` >>
  simp [CL_Semantics_numeralAV_def, CL_Semantics_interp_def, CL_SetModel_bval_def,
        CL_Semantics_natzero_eq_vnat, CL_SetTheory_vnat_def,
        CL_SetModel_natSuccV_app, CL_SetTheory_vnat_mem_omega, CL_Semantics_natsucc_eq_vsucc]
QED

(* Lean: ConLeche.Semantics.numeralAV_wellDenoted  Semantics_Tower_SumTower.lean:299 *)
Theorem CL_Semantics_numeralAV_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(i:num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (CL_Semantics_numeralAV i))
Proof
  rpt gen_tac >> strip_tac >> Induct_on `i`
  >- simp [CL_Semantics_numeralAV_def, CL_Semantics_WellDenoted_def]
  >> simp [CL_Semantics_numeralAV_def, CL_Semantics_WellDenoted_app,
           CL_Semantics_WellDenoted_def, CL_Semantics_interp_def, CL_SetModel_bval_def,
           CL_Semantics_interp_numeralAV]
  >> metis_tac [CL_SetModel_appliesTo_of_mem_piV, CL_SetModel_natSuccV_memV,
                CL_SetTheory_IsTy_omega, CL_SetTheory_vnat_mem_omega]
QED

(* Lean: ConLeche.Semantics.numeralAV_below  Semantics_Tower_SumTower.lean:309 *)
Theorem CL_Semantics_numeralAV_below:
  !(i:num) (k:num). CL_Term_Term_bvarsBelow k (CL_Semantics_numeralAV i)
Proof
  Induct_on `i` >> simp [CL_Semantics_numeralAV_def, CL_Term_Term_bvarsBelow_def]
QED

(* Lean: ConLeche.Semantics.mkAppN_wellDenoted_of_pt_head  Semantics_Tower_SumTower.lean:316 *)
Theorem CL_Semantics_mkAppN_wellDenoted_of_pt_head:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(args:CL_Term_Term list) (f:CL_Term_Term) (sigma:num -> 'V).
       CL_Semantics_WellDenoted L sigma f ==>
       CL_Semantics_interp L sigma f = CL_SetTheory_pt L ==>
       (!(a:CL_Term_Term). MEM a args ==> CL_Semantics_WellDenoted L sigma a) ==>
       CL_Semantics_WellDenoted L sigma (CL_Term_Term_mkAppN f args) /\
       CL_Semantics_interp L sigma (CL_Term_Term_mkAppN f args) = CL_SetTheory_pt L)
Proof
  rpt gen_tac >> strip_tac >> Induct_on `args`
  >- simp [CL_Term_Term_mkAppN_def]
  >> simp [CL_Term_Term_mkAppN_def] >> rpt gen_tac >> rpt disch_tac
  >> first_x_assum (qspecl_then [`CL_Term_Term_app f h`, `sigma`] mp_tac)
  >> simp [CL_Semantics_WellDenoted_app, CL_Semantics_interp_app,
           CL_SetModel_appliesTo_pt, CL_SetTheory_app_pt]
  >> metis_tac []
QED

(* Lean: ConLeche.Semantics.natRecAV  Semantics_Tower_SumTower.lean:335 *)
Definition CL_Semantics_natRecAV_def:
  (CL_Semantics_natRecAV : num -> CL_Term_Term -> CL_Term_Term -> CL_Term_Term -> CL_Term_Term -> CL_Term_Term)
    (u:num)
    (M:CL_Term_Term)
    (z:CL_Term_Term)
    (s:CL_Term_Term)
    (k:CL_Term_Term) =
    CL_Term_Term_mkAppN (CL_Term_Term_const CL_Term_BConst_natRec [u]) [M; z; s; k]
End

(* Lean: ConLeche.Semantics.interp_natRecAV_raw  Semantics_Tower_SumTower.lean:339 *)
Theorem CL_Semantics_interp_natRecAV_raw:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (M:CL_Term_Term) (z:CL_Term_Term) (s:CL_Term_Term) (k:CL_Term_Term) (sigma:num -> 'V).
       CL_Semantics_interp L sigma (CL_Semantics_natRecAV u M z s k) =
         CL_SetTheory_app L
           (CL_SetTheory_app L
              (CL_SetTheory_app L
                 (CL_SetTheory_app L (CL_SetModel_natRecV L u) (CL_Semantics_interp L sigma M))
                 (CL_Semantics_interp L sigma z))
              (CL_Semantics_interp L sigma s))
           (CL_Semantics_interp L sigma k))
Proof
  simp [CL_Semantics_natRecAV_def, CL_Term_Term_mkAppN_def,
        CL_Semantics_interp_def, CL_SetModel_bval_def, CL_Term_lv_def,
        CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

(* Lean: ConLeche.Semantics.interp_natRecAV  Semantics_Tower_SumTower.lean:344 *)
Theorem CL_Semantics_interp_natRecAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (M:CL_Term_Term) (z:CL_Term_Term) (s:CL_Term_Term) (k:CL_Term_Term) (sigma:num -> 'V).
       L.Mem (CL_Semantics_interp L sigma M) (CL_SetModel_natMotiveSpace L u) ==>
       L.Mem (CL_Semantics_interp L sigma z)
         (CL_SetTheory_app L (CL_Semantics_interp L sigma M) (CL_SetTheory_natzero L)) ==>
       L.Mem (CL_Semantics_interp L sigma s) (CL_SetModel_natStepSpace L (CL_Semantics_interp L sigma M)) ==>
       L.Mem (CL_Semantics_interp L sigma k) (CL_SetTheory_omega L) ==>
       CL_Semantics_interp L sigma (CL_Semantics_natRecAV u M z s k) =
         CL_SetTheory_natrec L (CL_Semantics_interp L sigma z) (CL_Semantics_interp L sigma s)
           (CL_Semantics_interp L sigma k))
Proof
  rw [CL_Semantics_interp_natRecAV_raw] >> metis_tac [CL_SetModel_natRecV_app]
QED

(* Lean: ConLeche.Semantics.natRecAV_mem  Semantics_Tower_SumTower.lean:354 *)
Theorem CL_Semantics_natRecAV_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (M:CL_Term_Term) (z:CL_Term_Term) (s:CL_Term_Term) (k:CL_Term_Term) (sigma:num -> 'V).
       L.Mem (CL_Semantics_interp L sigma M) (CL_SetModel_natMotiveSpace L u) ==>
       L.Mem (CL_Semantics_interp L sigma z)
         (CL_SetTheory_app L (CL_Semantics_interp L sigma M) (CL_SetTheory_natzero L)) ==>
       L.Mem (CL_Semantics_interp L sigma s) (CL_SetModel_natStepSpace L (CL_Semantics_interp L sigma M)) ==>
       L.Mem (CL_Semantics_interp L sigma k) (CL_SetTheory_omega L) ==>
       L.Mem (CL_Semantics_interp L sigma (CL_Semantics_natRecAV u M z s k))
         (CL_SetTheory_app L (CL_Semantics_interp L sigma M) (CL_Semantics_interp L sigma k)))
Proof
  rw [CL_Semantics_interp_natRecAV] >> metis_tac [CL_SetModel_natRecV_mem_fibre]
QED

(* Lean: ConLeche.Semantics.natRecAV_wellDenoted  Semantics_Tower_SumTower.lean:364 *)
Theorem CL_Semantics_natRecAV_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(u:num) (M:CL_Term_Term) (z:CL_Term_Term) (s:CL_Term_Term) (k:CL_Term_Term) (sigma:num -> 'V).
       CL_Semantics_WellDenoted L sigma M ==>
       CL_Semantics_WellDenoted L sigma z ==>
       CL_Semantics_WellDenoted L sigma s ==>
       CL_Semantics_WellDenoted L sigma k ==>
       L.Mem (CL_Semantics_interp L sigma M) (CL_SetModel_natMotiveSpace L u) ==>
       L.Mem (CL_Semantics_interp L sigma z)
         (CL_SetTheory_app L (CL_Semantics_interp L sigma M) (CL_SetTheory_natzero L)) ==>
       L.Mem (CL_Semantics_interp L sigma s) (CL_SetModel_natStepSpace L (CL_Semantics_interp L sigma M)) ==>
       L.Mem (CL_Semantics_interp L sigma k) (CL_SetTheory_omega L) ==>
       CL_Semantics_WellDenoted L sigma (CL_Semantics_natRecAV u M z s k))
Proof
  rpt strip_tac
  >> simp [CL_Semantics_natRecAV_def, CL_Term_Term_mkAppN_def,
           CL_Semantics_WellDenoted_app, CL_Semantics_WellDenoted_def,
           CL_Semantics_interp_def, CL_SetModel_bval_def, CL_Term_lv_def,
           CL_List_getD_def, CL_Option_getD_def, oEL_def]
  >> qabbrev_tac `mv = CL_Semantics_interp L sigma M`
  >> qabbrev_tac `zv = CL_Semantics_interp L sigma z`
  >> qabbrev_tac `sv = CL_Semantics_interp L sigma s`
  >> qabbrev_tac `kv = CL_Semantics_interp L sigma k`
  >> qabbrev_tac `Z = CL_SetTheory_app L mv (CL_SetTheory_natzero L)`
  >> qabbrev_tac `SS = CL_SetModel_natStepSpace L mv`
  >> qabbrev_tac `NN = CL_SetTheory_omega L`
  >> qabbrev_tac `BB = \n. CL_SetTheory_app L mv n`
  >> qabbrev_tac `f0 = CL_SetModel_natRecV L u`
  >> qabbrev_tac `f1 = CL_SetTheory_app L f0 mv`
  >> qabbrev_tac `f2 = CL_SetTheory_app L f1 zv`
  >> qabbrev_tac `f3 = CL_SetTheory_app L f2 sv`
  >> `L.Mem f0 (CL_SetModel_piV L (CL_SetModel_natMotiveSpace L u)
       (\m. CL_SetModel_piV L (CL_SetTheory_app L m (CL_SetTheory_natzero L))
         (\ignored. CL_SetModel_piV L (CL_SetModel_natStepSpace L m)
           (\ignored. CL_SetModel_piV L NN (\n. CL_SetTheory_app L m n)))))` by
       simp [Abbr`f0`, Abbr`NN`, CL_SetModel_natRecV_mem]
  >> `L.Mem f1 (CL_SetModel_piV L Z (\ignored. CL_SetModel_piV L SS (\ignored. CL_SetModel_piV L NN BB)))` by
       (simp [Abbr`f1`, Abbr`Z`, Abbr`SS`, Abbr`BB`]
        >> mp_tac (BETA_RULE (Q.SPECL [`L`, `CL_SetModel_natMotiveSpace L u`, `f0`, `mv`,
             `\m. CL_SetModel_piV L (CL_SetTheory_app L m (CL_SetTheory_natzero L))
               (\ignored. CL_SetModel_piV L (CL_SetModel_natStepSpace L m)
                 (\ignored. CL_SetModel_piV L NN (\n. CL_SetTheory_app L m n)))`] CL_SetModel_app_mem_piV))
        >> simp [])
  >> `L.Mem f2 (CL_SetModel_piV L SS (\ignored. CL_SetModel_piV L NN BB))` by
       (simp [Abbr`f2`]
        >> mp_tac (BETA_RULE (Q.SPECL [`L`, `Z`, `f1`, `zv`,
             `\ignored. CL_SetModel_piV L SS (\ignored. CL_SetModel_piV L NN BB)`] CL_SetModel_app_mem_piV))
        >> simp [])
  >> `L.Mem f3 (CL_SetModel_piV L NN BB)` by
       (simp [Abbr`f3`]
        >> mp_tac (BETA_RULE (Q.SPECL [`L`, `SS`, `f2`, `sv`,
             `\ignored. CL_SetModel_piV L NN BB`] CL_SetModel_app_mem_piV))
        >> simp [])
  >> `CL_SetTheory_IsTy L Z` by
       (simp [Abbr`Z`]
        >> metis_tac [CL_SetTheory_IsTy_of_mem_univ, CL_SetModel_natMotive_apply, CL_SetTheory_natzero_mem])
  >> rpt conj_tac
  >- (mp_tac (Q.SPECL [`L`, `CL_SetModel_natMotiveSpace L u`, `f0`, `mv`,
             `\m. CL_SetModel_piV L (CL_SetTheory_app L m (CL_SetTheory_natzero L))
               (\ignored. CL_SetModel_piV L (CL_SetModel_natStepSpace L m)
                 (\ignored. CL_SetModel_piV L NN (\n. CL_SetTheory_app L m n)))`] CL_SetModel_appliesTo_of_mem_piV)
      >> simp [CL_SetModel_natMotiveSpace_def, CL_SetModel_IsTy_piV])
  >- (mp_tac (Q.SPECL [`L`, `Z`, `f1`, `zv`,
        `\ignored. CL_SetModel_piV L SS (\ignored. CL_SetModel_piV L NN BB)`] CL_SetModel_appliesTo_of_mem_piV)
      >> simp [])
  >- (mp_tac (Q.SPECL [`L`, `SS`, `f2`, `sv`,
        `\ignored. CL_SetModel_piV L NN BB`] CL_SetModel_appliesTo_of_mem_piV)
      >> simp [Abbr`SS`, CL_SetModel_natStepSpace_def, CL_SetModel_IsTy_piV])
  >> mp_tac (Q.SPECL [`L`, `NN`, `f3`, `kv`, `BB`] CL_SetModel_appliesTo_of_mem_piV)
  >> simp [Abbr`NN`, CL_SetTheory_IsTy_omega]
QED

(* Lean: ConLeche.Semantics.natSortMotiveAV  Semantics_Tower_SumTower.lean:404 *)
Definition CL_Semantics_natSortMotiveAV_def:
  (CL_Semantics_natSortMotiveAV : num -> CL_Term_Term) (w:num) =
    CL_Term_Term_lam CL_Semantics_natAV (CL_Term_Term_sort w)
End

(* Lean: ConLeche.Semantics.interp_natSortMotiveAV  Semantics_Tower_SumTower.lean:408 *)
Theorem CL_Semantics_interp_natSortMotiveAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (sigma:num -> 'V).
       CL_Semantics_interp L sigma (CL_Semantics_natSortMotiveAV w) =
         CL_SetModel_lamR L (w + 1) (CL_SetTheory_omega L) (\(x:'V). CL_SetTheory_univ L w))
Proof
  rw [CL_Semantics_natSortMotiveAV_def, CL_Semantics_natAV_def,
      CL_Semantics_interp_def, CL_SetModel_bval_def]
  >> irule CL_SetModel_lamV_eq_pos
  >> simp [CL_SetTheory_IsTy_ne_pt, CL_SetTheory_IsTy_univ]
  >> qexists_tac `CL_SetTheory_natzero L` >> simp [CL_SetTheory_natzero_mem]
QED

(* Lean: ConLeche.Semantics.natSortMotiveAV_mem  Semantics_Tower_SumTower.lean:412 *)
Theorem CL_Semantics_natSortMotiveAV_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (sigma:num -> 'V).
       L.Mem (CL_Semantics_interp L sigma (CL_Semantics_natSortMotiveAV w))
         (CL_SetModel_natMotiveSpace L (w + 1)))
Proof
  rw [CL_Semantics_natSortMotiveAV_def, CL_Semantics_natAV_def,
      CL_Semantics_interp_def, CL_SetModel_bval_def, CL_SetModel_natMotiveSpace_def]
  >> irule CL_SetModel_lamV_mem >> simp [CL_SetTheory_univ_mem_univ, CL_SetTheory_IsTy_univ]
QED

(* Lean: ConLeche.Semantics.natSortMotiveAV_app  Semantics_Tower_SumTower.lean:417 *)
Theorem CL_Semantics_natSortMotiveAV_app:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (sigma:num -> 'V) (n:'V).
       L.Mem n (CL_SetTheory_omega L) ==>
       CL_SetTheory_app L (CL_Semantics_interp L sigma (CL_Semantics_natSortMotiveAV w)) n =
         CL_SetTheory_univ L w)
Proof
  rw [CL_Semantics_interp_natSortMotiveAV, CL_SetModel_app_lamR_pos]
QED

(* Lean: ConLeche.Semantics.natSortMotiveAV_wellDenoted  Semantics_Tower_SumTower.lean:422 *)
Theorem CL_Semantics_natSortMotiveAV_wellDenoted:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (sigma:num -> 'V). CL_Semantics_WellDenoted L sigma (CL_Semantics_natSortMotiveAV w))
Proof
  simp [CL_Semantics_natSortMotiveAV_def, CL_Semantics_natAV_def, CL_Semantics_WellDenoted_def,
        CL_Semantics_interp_def, CL_SetModel_bval_def, CL_SetTheory_IsTy_omega]
QED

(* Lean: ConLeche.Semantics.caseAVAt  Semantics_Tower_SumTower.lean:427 *)
Definition CL_Semantics_caseAVAt_def:
  (CL_Semantics_caseAVAt : num -> CL_Term_Term list -> num -> CL_Term_Term -> CL_Term_Term) (w:num) [] _ _ =
    CL_Term_Term_const CL_Term_BConst_empty [w] /\
  (CL_Semantics_caseAVAt : num -> CL_Term_Term list -> num -> CL_Term_Term -> CL_Term_Term) (w:num)
    ((TT:CL_Term_Term) :: (Ts:CL_Term_Term list))
    (d:num)
    (k:CL_Term_Term) =
    CL_Semantics_natRecAV (w + 1) (CL_Semantics_natSortMotiveAV w) (CL_Term_Term_liftN d TT 0)
      (CL_Term_Term_lam CL_Semantics_natAV
         (CL_Term_Term_lam (CL_Term_Term_sort w) (CL_Semantics_caseAVAt w Ts (d + 2) (CL_Term_Term_bvar 1))))
      k
End

(* Lean: ConLeche.Semantics.shiftE_step  Semantics_Tower_SumTower.lean:437 *)
Theorem CL_Semantics_shiftE_step:
  !(d:num) (sigma:num -> 'V) (a:'V) (b:'V).
    CL_Semantics_shiftE (d + 2) 0 (CL_Semantics_cons a (CL_Semantics_cons b sigma)) =
      CL_Semantics_shiftE d 0 sigma
Proof
  ONCE_REWRITE_TAC [DECIDE ``!d:num. d + 2 = (d + 1) + 1``]
  >> REWRITE_TAC [CL_Semantics_shiftE_succ_cons]
QED
