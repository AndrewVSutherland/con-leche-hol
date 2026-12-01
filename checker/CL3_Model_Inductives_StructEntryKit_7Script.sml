Theory CL3_Model_Inductives_StructEntryKit_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CL_Semantics_Interp_1 CLT_Term_Syntax CLT_Semantics_Interp CLT_Term_Subst CLT_SetTheory_Core
  CL_Semantics_Kit_1 CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted CLT_SetTheory_Derive_Pt
  CLT_Kernel_Name CLT_SetTheory_Derive_Univ CLT_Kernel_Expr CLT_Kernel_Level CL_SetTheory_Basic_1
  CL_Verify_Denote_1 CLT_Kernel_ExprOps CL_Verify_ProjTele_1 CLT_Verify_ProjTele CL_Verify_Subst_1
  CLT_Semantics_Tower_TowerKit CLT_Kernel_Env CLT_Verify_Denote CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2
  CL3_Model_Inductives_StructEntryKit_1 CL3_Model_Inductives_StructEntryKit_2
  CL3_Model_Inductives_StructEntryKit_3 CL3_Model_Inductives_StructEntryKit_4
  CL3_Model_Inductives_StructEntryKit_5 CL3_Model_Inductives_StructEntryKit_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.shiftE_congr_off  Model_Inductives_StructEntryKit.lean:799 *)
Theorem CL_Model_shiftE_congr_off:
  !(k:num) (rho:num -> 'V) (rho':num -> 'V).
    (!(i:num). i <> k ==> rho i = rho' i) ==> CL_Semantics_shiftE 1 k rho = CL_Semantics_shiftE 1 k rho'
Proof
  rw [FUN_EQ_THM, CL_Semantics_shiftE_def] >>
  IF_CASES_TAC >> first_x_assum irule >> decide_tac
QED

(* Lean: ConLeche.Model.interp_congr_lift  Model_Inductives_StructEntryKit.lean:807 *)
Theorem CL_Model_interp_congr_lift:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(e:CL_Term_Term) (X:CL_Term_Term) (k:num).
       e = CL_Term_Term_liftN 1 X k ==>
       (!(rho:num -> 'V) (rho':num -> 'V).
          (!(i:num). i <> k ==> rho i = rho' i) ==>
          CL_Semantics_interp L rho e = CL_Semantics_interp L rho' e))
Proof
  rw [CL_Semantics_interp_liftN] >>
  imp_res_tac CL_Model_shiftE_congr_off >> simp []
QED

(* Lean: ConLeche.Model.wellDenoted_congr_lift  Model_Inductives_StructEntryKit.lean:812 *)
Theorem CL_Model_wellDenoted_congr_lift:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(e:CL_Term_Term) (X:CL_Term_Term) (k:num).
       e = CL_Term_Term_liftN 1 X k ==>
       (!(rho:num -> 'V) (rho':num -> 'V).
          (!(i:num). i <> k ==> rho i = rho' i) ==>
          (CL_Semantics_WellDenoted L rho e <=> CL_Semantics_WellDenoted L rho' e)))
Proof
  rw [CL_Semantics_WellDenoted_liftN] >>
  imp_res_tac CL_Model_shiftE_congr_off >> simp []
QED

Theorem congr_lifts_aux:
  !(P:(num -> 'V) -> 'W) e.
    (!k X rho sig. e = CL_Term_Term_liftN 1 X k ==>
      (!i. i <> k ==> rho i = sig i) ==> P rho = P sig) ==>
    !N rho sig.
      (!i. i < N ==> rho i <> sig i ==> ?X. e = CL_Term_Term_liftN 1 X i) ==>
      (!i. N <= i ==> rho i = sig i) ==> P rho = P sig
Proof
  rpt gen_tac >> strip_tac >> Induct_on `N`
  >- (rpt strip_tac >> `rho = sig` by simp [FUN_EQ_THM] >> simp []) >>
  rpt strip_tac >>
  qabbrev_tac `tau = \i. if i = N then sig N else rho i` >>
  `P rho = P tau` by
    (Cases_on `rho N = sig N`
     >- (`tau = rho` by (simp [Abbr `tau`, FUN_EQ_THM] >> rw []) >> simp []) >>
     `N < SUC N` by decide_tac >>
     `?X. e = CL_Term_Term_liftN 1 X N` by metis_tac [] >>
     qpat_x_assum `!k X rho sig. _` (qspecl_then [`N`, `X`, `rho`, `tau`] mp_tac) >>
     simp [Abbr `tau`]) >>
  `!i. i < N ==> tau i <> sig i ==> ?X. e = CL_Term_Term_liftN 1 X i` by
    (rpt strip_tac >> `i <> N /\ i < SUC N` by decide_tac >>
     fs [Abbr `tau`] >> metis_tac []) >>
  `!i. N <= i ==> tau i = sig i` by
    (rw [Abbr `tau`] >> `SUC N <= i` by decide_tac >> metis_tac []) >>
  metis_tac []
QED

(* Lean: ConLeche.Model.interp_congr_lifts  Model_Inductives_StructEntryKit.lean:817 *)
Theorem CL_Model_interp_congr_lifts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(N:num) (e:CL_Term_Term) (rho:num -> 'V) (rho':num -> 'V).
       (!(i:num). i < N ==> rho i <> rho' i ==> (?(X:CL_Term_Term). e = CL_Term_Term_liftN 1 X i)) ==>
       (!(i:num). N <= i ==> rho i = rho' i) ==>
       CL_Semantics_interp L rho e = CL_Semantics_interp L rho' e)
Proof
  rpt strip_tac >>
  Q.ISPECL_THEN [`\rho. CL_Semantics_interp L rho e`, `e`] (mp_tac o BETA_RULE) congr_lifts_aux >>
  impl_tac >- metis_tac [CL_Model_interp_congr_lift] >> metis_tac []
QED

(* Lean: ConLeche.Model.wellDenoted_congr_lifts  Model_Inductives_StructEntryKit.lean:867 *)
Theorem CL_Model_wellDenoted_congr_lifts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(N:num) (e:CL_Term_Term) (rho:num -> 'V) (rho':num -> 'V).
       (!(i:num). i < N ==> rho i <> rho' i ==> (?(X:CL_Term_Term). e = CL_Term_Term_liftN 1 X i)) ==>
       (!(i:num). N <= i ==> rho i = rho' i) ==>
       (CL_Semantics_WellDenoted L rho e <=> CL_Semantics_WellDenoted L rho' e))
Proof
  rpt strip_tac >>
  Q.ISPECL_THEN [`\rho. CL_Semantics_WellDenoted L rho e`, `e`] (mp_tac o BETA_RULE) congr_lifts_aux >>
  impl_tac >- metis_tac [CL_Model_wellDenoted_congr_lift] >> metis_tac []
QED

(* Lean: ConLeche.Model.consList_prefix_agree  Model_Inductives_StructEntryKit.lean:916 *)
Theorem CL_Model_consList_prefix_agree:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(i:num) (ass:'V list).
       LENGTH ass = i ==>
       (!(rho':num -> 'V).
          (!(k:num).
             k < i ==>
             CL_Semantics_consList (REPLICATE i (CL_SetTheory_pt L)) rho' k <>
               CL_Semantics_consList ass rho' k ==>
             CL_List_getD ass (i - 1 - k) (CL_SetTheory_pt L) <> CL_SetTheory_pt L) /\
          (!(k:num).
             i <= k ==>
             CL_Semantics_consList (REPLICATE i (CL_SetTheory_pt L)) rho' k =
               CL_Semantics_consList ass rho' k)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> gen_tac >>
  conj_tac >> rpt strip_tac
  >- (`k < LENGTH (REPLICATE i (CL_SetTheory_pt L)) /\ k < LENGTH ass` by simp [] >>
      `i - 1 - k < i` by decide_tac >>
      `CL_Semantics_consList (REPLICATE i (CL_SetTheory_pt L)) rho' k = CL_SetTheory_pt L` by
        (drule_then (fn th => simp [th, CL_List_getD_def, oEL_THM, EL_REPLICATE, CL_Option_getD_def]) CL_Semantics_consList_getD_of_lt) >>
      `CL_Semantics_consList ass rho' k = CL_List_getD ass (i - 1 - k) (CL_SetTheory_pt L)` by
        (metis_tac [CL_Semantics_consList_getD_of_lt]) >>
      metis_tac []) >>
  `k - i + i = k` by decide_tac >>
  `!bs:'V list. LENGTH bs = i ==> CL_Semantics_consList bs rho' k = rho' (k - i)` by
    (rpt strip_tac >>
     qspecl_then [`bs`, `rho'`, `k - i`] mp_tac CL_Semantics_consList_apply_add >> simp []) >>
  simp []
QED

(* Lean: ConLeche.Model.free_of_diff  Model_Inductives_StructEntryKit.lean:939 *)
Theorem CL_Model_free_of_diff:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(nP:num) (nF:num) (i:num) (ds:CL_Term_Term list) (sorts:CL_Level list) (psi:CL_Name -> num) (rho':num -> 'V) (used:num -> bool).
       LENGTH ds = nP + nF ==>
       i < nF ==>
       (!(j:num).
          j < nF ==>
          (!(ass:'V list).
             CL_Semantics_SpineFit L rho' (TAKE j (DROP nP ds)) ass ==>
             L.Mem
               (CL_Semantics_interp L (CL_Semantics_consList ass rho')
                  (CL_List_getD (DROP nP ds) j CL_Term_instInhabitedTerm))
               (CL_SetTheory_univ L (CL_Level_eval psi (CL_List_getD sorts j CL_Level_zero))))) ==>
       (!(j:num). j < i ==> used j ==> CL_Level_eval psi (CL_List_getD sorts j CL_Level_zero) = 0) ==>
       (!(j:num).
          j < i ==>
          ~used j ==>
          (?(X:CL_Term_Term).
             CL_List_getD (DROP nP ds) i CL_Term_instInhabitedTerm = CL_Term_Term_liftN 1 X (i - 1 - j))) ==>
       (!(as':'V list).
          CL_Semantics_SpineFit L rho' (DROP nP ds) as' ==>
          (!(k:num).
             k < i ==>
             CL_Semantics_consList (REPLICATE i (CL_SetTheory_pt L)) rho' k <>
               CL_Semantics_consList (TAKE i as') rho' k ==>
             (?(X:CL_Term_Term).
                CL_List_getD (DROP nP ds) i CL_Term_instInhabitedTerm = CL_Term_Term_liftN 1 X k))))
Proof
  rpt strip_tac >>
  `LENGTH (DROP nP ds) = nF` by simp [] >>
  `LENGTH as' = nF` by
    (imp_res_tac CL_Semantics_SpineFit_length_eq >> fs []) >>
  `i <= LENGTH as'` by decide_tac >>
  `LENGTH (TAKE i as') = i` by simp [] >>
  `CL_List_getD (TAKE i as') (i - 1 - k) (CL_SetTheory_pt L) <> CL_SetTheory_pt L` by
    metis_tac [CL_Model_consList_prefix_agree] >>
  qabbrev_tac `j = i - 1 - k` >>
  `j < i /\ j < nF /\ j < LENGTH (DROP nP ds) /\ j < LENGTH as' /\ i - 1 - j = k` by
    (unabbrev_all_tac >> decide_tac) >>
  `CL_List_getD (TAKE i as') j (CL_SetTheory_pt L) = CL_List_getD as' j (CL_SetTheory_pt L)` by
    simp [CL_List_getD_def, oEL_THM, EL_TAKE] >>
  `CL_Semantics_SpineFit L rho' (TAKE j (DROP nP ds)) (TAKE j as') /\
   L.Mem (CL_List_getD as' j (CL_SetTheory_pt L))
     (CL_Semantics_interp L (CL_Semantics_consList (TAKE j as') rho')
       (CL_List_getD (DROP nP ds) j CL_Term_instInhabitedTerm))` by
    metis_tac [CL_Model_spineFit_prefix_next] >>
  `~used j` by
    (CCONTR_TAC >> fs [] >>
     `CL_Level_eval psi (CL_List_getD sorts j CL_Level_zero) = 0` by metis_tac [] >>
     `L.Mem (CL_Semantics_interp L (CL_Semantics_consList (TAKE j as') rho')
         (CL_List_getD (DROP nP ds) j CL_Term_instInhabitedTerm))
         (CL_SetTheory_univ L 0)` by metis_tac [] >>
     metis_tac [CL_SetTheory_mem_univ_zero]) >>
  metis_tac []
QED

(* Lean: ConLeche.Model.spineFit_take_length  Model_Inductives_StructEntryKit.lean:977 *)
Theorem CL_Model_spineFit_take_length:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Fs:CL_Term_Term list) (rho:num -> 'V) (ass:'V list).
       CL_Semantics_SpineFit L rho Fs ass ==> (!(i:num). i <= LENGTH Fs ==> LENGTH (TAKE i ass) = i))
Proof
  rpt strip_tac >> imp_res_tac CL_Semantics_SpineFit_length_eq >> fs []
QED

(* Lean: ConLeche.Model.denote_projTele  Model_Inductives_StructEntryKit.lean:1019 *)
Theorem CL_Model_denote_projTele:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (k:num) (d:num) (body:CL_Expr) (RA:CL_Term_Term).
    CL_Verify_denote acval env phi (d + k)
      (CL_Expr_instSeq (MAP (\(j:num). CL_Expr_fvar (d + j) (CL_Expr_sort CL_Level_zero)) (COUNT_LIST k))
         (k - 1)
         body) =
      SOME RA ==>
    CL_Verify_denote acval env phi d (CL_projTele k body) =
      SOME (CL_Semantics_mkPisAV (REPLICATE k (CL_Term_Term_sort 0)) RA)
Proof
  ntac 3 gen_tac >> Induct_on `k`
  >- simp [COUNT_LIST_def, CL_Expr_instSeq_def, CL_projTele_def, CL_Semantics_mkPisAV_def] >>
  rpt gen_tac >> strip_tac >>
  `MAP (\j. CL_Expr_fvar (d + j) (CL_Expr_sort CL_Level_zero)) (COUNT_LIST (SUC k)) =
   CL_Expr_fvar d (CL_Expr_sort CL_Level_zero) ::
   MAP (\j. CL_Expr_fvar (d + 1 + j) (CL_Expr_sort CL_Level_zero)) (COUNT_LIST k)` by
    (simp [COUNT_LIST_def, MAP_MAP_o, combinTheory.o_DEF] >>
     AP_THM_TAC >> AP_TERM_TAC >> simp [FUN_EQ_THM] >> decide_tac) >>
  `d + SUC k = d + 1 + k` by decide_tac >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ _ = SOME RA` mp_tac >>
  asm_rewrite_tac [CL_Expr_instSeq_def, SUC_SUB1] >> strip_tac >>
  `CL_Verify_denote acval env phi (d + 1)
     (CL_projTele k (CL_Expr_instantiate1 body (CL_Expr_fvar d (CL_Expr_sort CL_Level_zero)) k)) =
   SOME (CL_Semantics_mkPisAV (REPLICATE k (CL_Term_Term_sort 0)) RA)` by
    (first_x_assum (drule_then MATCH_ACCEPT_TAC)) >>
  simp [CL_projTele_def, CL_Verify_denote_forallE, CL_Verify_denote_sort,
        CL_Level_eval_def, CL_projTele_instantiate1, REPLICATE, CL_Semantics_mkPisAV_def]
QED
