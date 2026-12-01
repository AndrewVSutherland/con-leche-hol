Theory CL3_Semantics_Tower_SumTower_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CL_Semantics_Interp_1
  CL_Semantics_WellDenoted_1 CL_SetModel_Ops_3 CLT_SetTheory_Derive_Omega CLT_SetTheory_Basic
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Univ_1 CL_SetTheory_Derive_TypeU_1
  CLT_Semantics_WellDenoted CLT_Term_Subst CLT_SetModel_Ops CL_SetModel_Ops_1 CLT_SetTheory_Derive_Natrec
  CL_Semantics_Kit_1 CLT_SetModel_Value CL_SetModel_Ops_2 CLT_SetTheory_Derive_TypeU
  CL3_SetTheory_Derive_Univ_1 CL3_SetModel_Ops_1 CL3_SetModel_Ops_2 CL3_SetModel_Value_1 CL3_SetModel_Value_2
  CL3_SetModel_Value_3 CL3_SetModel_Value_4 CL3_SetTheory_Derive_Natrec_1 CL3_SetTheory_Basic_1
  CL3_SetTheory_Derive_Omega_1 CL3_SetTheory_Derive_Omega_2 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.selFibre  Semantics_Tower_SumTower.lean:442 *)
Definition CL_Semantics_selFibre_def:
  (CL_Semantics_selFibre : 'V CL_SetTheory_ops -> (num -> 'V) -> CL_Term_Term list -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (rho:num -> 'V)
    (Ts:CL_Term_Term list)
    (i:num) =
    CL_List_getD (MAP (CL_Semantics_interp L rho) Ts) i (CL_SetTheory_empty L)
End

Theorem selFibre_clauses[local]:
  (!L rho i. CL_Semantics_selFibre L rho [] i = CL_SetTheory_empty L) /\
  (!L rho TT Ts. CL_Semantics_selFibre L rho (TT::Ts) 0 = CL_Semantics_interp L rho TT) /\
  (!L rho TT Ts i. CL_Semantics_selFibre L rho (TT::Ts) (SUC i) =
                   CL_Semantics_selFibre L rho Ts i)
Proof
  simp [CL_Semantics_selFibre_def, CL_List_getD_def, CL_Option_getD_def,
        listTheory.oEL_def]
QED

Theorem interp_natAV_local[local]:
  !L rho. CL_Semantics_interp L rho CL_Semantics_natAV = CL_SetTheory_omega L
Proof
  simp [CL_Semantics_natAV_def, CL_Semantics_interp_def, CL_SetModel_bval_def]
QED

(* Lean: ConLeche.Semantics.caseAVAt_facts  Semantics_Tower_SumTower.lean:447 *)
Theorem CL_Semantics_caseAVAt_facts:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Ts:CL_Term_Term list) (d:num) (k:CL_Term_Term) (sigma:num -> 'V).
       (!(TT:CL_Term_Term).
          MEM TT Ts ==>
          L.Mem (CL_Semantics_interp L (CL_Semantics_shiftE d 0 sigma) TT) (CL_SetTheory_univ L w)) ==>
       (!(TT:CL_Term_Term). MEM TT Ts ==> CL_Semantics_WellDenoted L (CL_Semantics_shiftE d 0 sigma) TT) ==>
       CL_Semantics_WellDenoted L sigma k ==>
       L.Mem (CL_Semantics_interp L sigma k) (CL_SetTheory_omega L) ==>
       L.Mem (CL_Semantics_interp L sigma (CL_Semantics_caseAVAt w Ts d k)) (CL_SetTheory_univ L w) /\
       (!(i:num).
          CL_Semantics_interp L sigma k = CL_SetTheory_vnat L i ==>
          CL_Semantics_interp L sigma (CL_Semantics_caseAVAt w Ts d k) =
            CL_Semantics_selFibre L (CL_Semantics_shiftE d 0 sigma) Ts i) /\
       CL_Semantics_WellDenoted L sigma (CL_Semantics_caseAVAt w Ts d k))
Proof
  gen_tac >> disch_tac >> gen_tac >> Induct_on `Ts`
  >- simp [CL_Semantics_caseAVAt_def, CL_Semantics_interp_def, CL_SetModel_bval_def,
           CL_Semantics_WellDenoted_def, selFibre_clauses, CL_SetTheory_empty_mem_univ]
  >> rpt gen_tac >> rename1 `CL_Semantics_caseAVAt _ (h::Ts) _ _` >> strip_tac >> strip_tac >> strip_tac >> strip_tac
  >> qabbrev_tac `M = CL_Semantics_natSortMotiveAV w`
  >> qabbrev_tac `z = CL_Term_Term_liftN d h 0`
  >> qabbrev_tac `body = CL_Semantics_caseAVAt w Ts (d + 2) (CL_Term_Term_bvar 1)`
  >> qabbrev_tac `ev = \a b. CL_Semantics_interp L (CL_Semantics_cons a (CL_Semantics_cons b sigma)) body`
  >> qabbrev_tac `s = CL_Term_Term_lam CL_Semantics_natAV (CL_Term_Term_lam (CL_Term_Term_sort w) body)`
  >> `L.Mem (CL_Semantics_interp L sigma M) (CL_SetModel_natMotiveSpace L (w + 1))` by
       simp [Abbr`M`, CL_Semantics_natSortMotiveAV_mem]
  >> `CL_Semantics_interp L sigma z = CL_Semantics_interp L (CL_Semantics_shiftE d 0 sigma) h` by
       simp [Abbr`z`, CL_Semantics_interp_liftN]
  >> `!n. L.Mem n (CL_SetTheory_omega L) ==>
           CL_SetTheory_app L (CL_Semantics_interp L sigma M) n = CL_SetTheory_univ L w` by
       simp [Abbr`M`, CL_Semantics_natSortMotiveAV_app]
  >> `L.Mem (CL_Semantics_interp L sigma z)
            (CL_SetTheory_app L (CL_Semantics_interp L sigma M) (CL_SetTheory_natzero L))` by
       fs [CL_SetTheory_natzero_mem]
  >> `!a b. L.Mem b (CL_SetTheory_omega L) ==>
        L.Mem (ev a b) (CL_SetTheory_univ L w) /\
        (!i. b = CL_SetTheory_vnat L i ==>
             ev a b = CL_Semantics_selFibre L (CL_Semantics_shiftE d 0 sigma) Ts i) /\
        CL_Semantics_WellDenoted L (CL_Semantics_cons a (CL_Semantics_cons b sigma)) body` by
      (rpt gen_tac >> disch_tac >>
       `CL_Semantics_interp L (CL_Semantics_cons a (CL_Semantics_cons b sigma))
           (CL_Term_Term_bvar 1) = b` by
         (simp [CL_Semantics_interp_bvar] >>
          ONCE_REWRITE_TAC [numLib.num_CONV ``1:num``] >> simp [CL_Semantics_cons_def]) >>
       `!TT. MEM TT Ts ==> L.Mem (CL_Semantics_interp L (CL_Semantics_shiftE d 0 sigma) TT)
                                      (CL_SetTheory_univ L w)` by (fs [] >> metis_tac []) >>
       `!TT. MEM TT Ts ==> CL_Semantics_WellDenoted L (CL_Semantics_shiftE d 0 sigma) TT` by
         (fs [] >> metis_tac []) >>
       qpat_x_assum `!d k sigma. _` (qspecl_then [`d + 2`, `CL_Term_Term_bvar 1`,
           `CL_Semantics_cons a (CL_Semantics_cons b sigma)`] mp_tac) >>
       simp [CL_Semantics_shiftE_step, CL_Semantics_WellDenoted_def, Abbr`ev`, Abbr`body`])
  >> `L.Mem (CL_Semantics_interp L sigma s)
            (CL_SetModel_natStepSpace L (CL_Semantics_interp L sigma M))` by
      (simp [Abbr`s`, Once CL_Semantics_interp_lam, interp_natAV_local, CL_SetModel_natStepSpace_def] >>
       irule CL_SetModel_lamV_mem >> simp [CL_SetModel_IsTy_piV] >>
       rpt strip_tac >>
       simp [CL_Semantics_interp_lam, CL_Semantics_interp_sort, CL_SetTheory_natsucc_mem] >>
       irule CL_SetModel_lamV_mem >> simp [CL_SetTheory_IsTy_univ] >>
       rpt strip_tac >> rename1 `L.Mem (CL_Semantics_interp L (CL_Semantics_cons a (CL_Semantics_cons b sigma)) _) _` >>
       qpat_x_assum `!a b. L.Mem b _ ==> _` (qspecl_then [`a`, `b`] mp_tac) >> simp [Abbr`ev`])
  >> `CL_Semantics_WellDenoted L sigma s` by
      (simp [Abbr`s`, CL_Semantics_WellDenoted_lam, interp_natAV_local, CL_Semantics_interp_sort,
             CL_Semantics_natAV_def, CL_Semantics_WellDenoted_def, CL_Semantics_interp_def,
             CL_SetModel_bval_def, CL_SetTheory_IsTy_univ, CL_SetTheory_IsTy_omega] >> fs [])
  >>
     (fn (asl,g) =>
       let val abbrs = List.filter (fn tm => markerSyntax.is_abbrev tm andalso
                     fst (dest_var (fst (dest_eq (rand tm)))) <> "ev") asl
       in simp_tac std_ss (CL_Semantics_caseAVAt_def ::
          map (GSYM o CONV_RULE (REWR_CONV markerTheory.Abbrev_def) o ASSUME) abbrs) (asl,g) end)
  >> conj_tac
  >- (drule_then (qspecl_then [`w + 1`, `M`, `z`, `s`, `k`, `sigma`] mp_tac)
         CL_Semantics_natRecAV_mem >> simp [])
  >> conj_tac
  >- (`!j. L.Mem (CL_SetTheory_natIter L (CL_Semantics_interp L sigma z)
                         (CL_Semantics_interp L sigma s) j) (CL_SetTheory_univ L w)` by
        (gen_tac >> drule_then (qspecl_then [`CL_Semantics_interp L sigma M`,
           `CL_Semantics_interp L sigma z`, `CL_Semantics_interp L sigma s`,
           `CL_SetTheory_vnat L j`] mp_tac) CL_SetModel_natRecV_mem_fibre >>
         simp [CL_SetTheory_vnat_mem_omega, CL_SetTheory_natrec_vnat]) >>
      drule_then (qspecl_then [`w + 1`, `M`, `z`, `s`, `k`, `sigma`] mp_tac)
         CL_Semantics_interp_natRecAV >> simp [] >> disch_then (fn th => simp [th]) >>
      gen_tac >> Cases_on `i` >> strip_tac >> simp [CL_SetTheory_natrec_vnat, CL_SetTheory_natIter_def, selFibre_clauses] >>
      `!b. L.Mem b (CL_SetTheory_omega L) ==>
            CL_Semantics_interp L (CL_Semantics_cons b sigma)
              (CL_Term_Term_lam (CL_Term_Term_sort w) body) =
            CL_SetModel_lamR L (w + 1) (CL_SetTheory_univ L w) (\a. ev a b)` by
        (rpt strip_tac >>
         `(\a. CL_Semantics_interp L (CL_Semantics_cons a (CL_Semantics_cons b sigma)) body) =
          (\a. ev a b)` by simp [Abbr`ev`] >>
         simp [CL_Semantics_interp_lam, CL_Semantics_interp_sort] >>
         irule CL_SetModel_lamV_eq_pos >> simp [] >> qexists_tac `CL_SetTheory_empty L` >>
         simp [CL_SetTheory_empty_mem_univ] >>
         irule CL_SetTheory_IsTy_ne_pt >> simp [] >>
         irule CL_SetTheory_IsTy_of_mem_univ >> simp [] >> qexists_tac `w` >>
         qpat_x_assum `!a b. _` (qspecl_then [`CL_SetTheory_empty L`, `b`] mp_tac) >> simp []) >>
      `CL_Semantics_interp L sigma s = CL_SetModel_lamR L (w + 1) (CL_SetTheory_omega L)
          (\b. CL_SetModel_lamR L (w + 1) (CL_SetTheory_univ L w) (\a. ev a b))` by
        (simp [Abbr`s`, Once CL_Semantics_interp_lam, interp_natAV_local] >>
         irule EQ_TRANS >> qexists_tac `CL_SetModel_lamV L (CL_SetTheory_omega L)
           (\b. CL_SetModel_lamR L (w + 1) (CL_SetTheory_univ L w) (\a. ev a b))` >> conj_tac >-
           (irule CL_SetModel_lamV_congr >> simp []) >>
         irule CL_SetModel_lamV_eq_pos >> simp [] >> qexists_tac `CL_SetTheory_natzero L` >>
         simp [CL_SetTheory_natzero_mem, CL_SetModel_lamR_ne_pt]) >>
      rename1 `CL_SetTheory_natIter L _ _ n` >>
      `CL_SetTheory_app L (CL_Semantics_interp L sigma s) (CL_SetTheory_vnat L n) =
          CL_SetModel_lamR L (w + 1) (CL_SetTheory_univ L w) (\a. ev a (CL_SetTheory_vnat L n))` by
        simp [CL_SetModel_app_lamR_pos, CL_SetTheory_vnat_mem_omega] >>
      qpat_x_assum `CL_Semantics_interp L sigma s = _` kall_tac >>
      qpat_x_assum `!j. L.Mem (CL_SetTheory_natIter _ _ _ j) _` (qspec_then `n` mp_tac) >>
      simp [] >> strip_tac >>
      simp [CL_SetModel_app_lamR_pos, CL_SetTheory_vnat_mem_omega] >>
      qpat_x_assum `!a b. L.Mem b _ ==> _` (qspecl_then [
        `CL_SetTheory_natIter L (CL_Semantics_interp L sigma z) (CL_Semantics_interp L sigma s) n`,
        `CL_SetTheory_vnat L n`] mp_tac) >>
      simp [CL_SetTheory_vnat_mem_omega] >>
      disch_then (fn th => mp_tac (Q.SPEC `n` (CONJUNCT1 (CONJUNCT2 th)))) >> simp [])
  >> irule CL_Semantics_natRecAV_wellDenoted
  >> simp [Abbr`M`, Abbr`z`, CL_Semantics_natSortMotiveAV_wellDenoted, CL_Semantics_WellDenoted_liftN]
  >> fs []
QED
