Theory CL3_SetModel_GraphRec_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Graphs_1
  CL3_SetTheory_Derive_Graphs_1 CL3_SetModel_GraphRec_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.GraphRecKit.G  SetModel_GraphRec.lean:219 *)
Definition CL_SetTheory_GraphRecKit_G_def:
  (CL_SetTheory_GraphRecKit_G : 'V CL_SetTheory_ops -> num -> 'V -> ('V -> 'R -> bool) # ('R -> 'V) # ('V -> 'V) # ('R -> 'V -> 'V) -> 'V)
    (L:'V CL_SetTheory_ops)
    (ell:num)
    (U:'V)
    (KK:('V -> 'R -> bool) # ('R -> 'V) # ('V -> 'V) # ('R -> 'V -> 'V)) =
    CL_SetTheory_gGraph L ell U (FST KK) (FST (SND KK)) (FST (SND (SND KK))) (SND (SND (SND KK)))
End

(* Lean: ConLeche.SetTheory.GraphRecKit.recAt  SetModel_GraphRec.lean:222 *)
Definition CL_SetTheory_GraphRecKit_recAt_def:
  (CL_SetTheory_GraphRecKit_recAt : 'V CL_SetTheory_ops -> num -> 'V -> ('V -> 'R -> bool) # ('R -> 'V) # ('V -> 'V) # ('R -> 'V -> 'V) -> 'V -> 'V)
    (L:'V CL_SetTheory_ops)
    (ell:num)
    (U:'V)
    (KK:('V -> 'R -> bool) # ('R -> 'V) # ('V -> 'V) # ('R -> 'V -> 'V))
    (u:'V) =
    CL_SetTheory_recSel L (CL_SetTheory_GraphRecKit_G L ell U KK) u
End

(* Lean: ConLeche.SetTheory.GraphRecKit.app_G_eq  SetModel_GraphRec.lean:225 *)
Theorem CL_SetTheory_GraphRecKit_app_G_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ell:num) (U:'V) (KK:('V -> 'R -> bool) # ('R -> 'V) # ('V -> 'V) # ('R -> 'V -> 'V)).
       CL_SetTheory_GraphRecKit L ell U (FST KK) (FST (SND KK)) (FST (SND (SND KK))) (SND (SND (SND KK))) ==>
       (!(u:'V).
          L.Mem u U ==>
          CL_SetTheory_app L (CL_SetTheory_GraphRecKit_G L ell U KK) u =
            CL_SetTheory_gFibre L (FST KK) (FST (SND KK)) (FST (SND (SND KK))) (SND (SND (SND KK)))
              (CL_SetTheory_GraphRecKit_G L ell U KK)
              u))
Proof
  rpt strip_tac >> fs [CL_SetTheory_GraphRecKit_def, CL_SetTheory_GraphRecKit_G_def] >>
  irule CL_SetTheory_app_gGraph_eq >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.SetTheory.GraphRecKit.graph_mem_B  SetModel_GraphRec.lean:229 *)
Theorem CL_SetTheory_GraphRecKit_graph_mem_B:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ell:num) (U:'V) (KK:('V -> 'R -> bool) # ('R -> 'V) # ('V -> 'V) # ('R -> 'V -> 'V)).
       CL_SetTheory_GraphRecKit L ell U (FST KK) (FST (SND KK)) (FST (SND (SND KK))) (SND (SND (SND KK))) ==>
       (!(u:'V) (v:'V).
          L.Mem u U ==>
          L.Mem v (CL_SetTheory_app L (CL_SetTheory_GraphRecKit_G L ell U KK) u) ==>
          L.Mem v (FST (SND (SND KK)) u)))
Proof
  rpt strip_tac >> fs [CL_SetTheory_GraphRecKit_G_def, CL_SetTheory_GraphRecKit_def] >>
  qpat_x_assum `CL_SetTheory L`
    (fn th => mp_tac (MATCH_MP CL_SetTheory_gGraph_mem_B th)) >>
  disch_then (qspecl_then [`ell`, `U`, `FST KK`, `FST (SND KK)`,
                          `FST (SND (SND KK))`, `SND (SND (SND KK))`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`u`, `v`] (fn th => mp_tac th)) >> simp []
QED

(* Lean: ConLeche.SetTheory.GraphRecKit.exu  SetModel_GraphRec.lean:232 *)
Theorem CL_SetTheory_GraphRecKit_exu:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ell:num) (U:'V) (KK:('V -> 'R -> bool) # ('R -> 'V) # ('V -> 'V) # ('R -> 'V -> 'V)).
       CL_SetTheory_GraphRecKit L ell U (FST KK) (FST (SND KK)) (FST (SND (SND KK))) (SND (SND (SND KK))) ==>
       (!(u:'V). L.Mem u U ==> CL_SetTheory_Single L (CL_SetTheory_GraphRecKit_G L ell U KK) u))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `CL_SetTheory_GraphRecKit _ _ _ _ _ _ _`
    (fn th => assume_tac th >> strip_assume_tac (REWRITE_RULE [CL_SetTheory_GraphRecKit_def] th)) >>
  qpat_x_assum `!P. _` (qspec_then `CL_SetTheory_Single L (CL_SetTheory_GraphRecKit_G L ell U KK)` match_mp_tac) >>
  rpt strip_tac >>
  qabbrev_tac `GG = CL_SetTheory_GraphRecKit_G L ell U KK` >>
  `CL_SetTheory_app L GG u = CL_SetTheory_gFibre L (FST KK) (FST (SND KK)) (FST (SND (SND KK))) (SND (SND (SND KK))) GG u`
    by (unabbrev_all_tac >> metis_tac [CL_SetTheory_GraphRecKit_app_G_eq]) >>
  `!v. L.Mem v (CL_SetTheory_app L GG u) <=>
       L.Mem v (FST (SND (SND KK)) u) /\
       ?e g. FST KK u e /\
             L.Mem g (CL_SetTheory_piSet L (FST (SND KK) e) (CL_SetTheory_app L GG)) /\
             v = SND (SND (SND KK)) e g`
    by (simp [CL_SetTheory_mem_gFibre] >> metis_tac []) >>
  simp [CL_SetTheory_Single_def] >> conj_tac
  >- (qabbrev_tac `gg = CL_SetTheory_graph L (CL_SetTheory_recSel L GG) (FST (SND KK) d)` >>
      `L.Mem gg (CL_SetTheory_piSet L (FST (SND KK) d) (CL_SetTheory_app L GG))`
        by (qunabbrev_tac `gg` >> irule CL_SetTheory_graph_mem_piSet >> simp [] >>
            rpt strip_tac >> irule CL_SetTheory_recSel_mem >>
            metis_tac [CL_SetTheory_Single_def]) >>
      `L.Mem (SND (SND (SND KK)) d gg) (FST (SND (SND KK)) u)`
        by (qpat_x_assum `!u. _ ==> !d. _ ==> !g. _` (qspec_then `u` mp_tac) >>
            impl_tac >- first_assum ACCEPT_TAC >>
            disch_then (qspec_then `d` mp_tac) >>
            impl_tac >- first_assum ACCEPT_TAC >>
            disch_then (qspec_then `gg` mp_tac) >>
            qunabbrev_tac `GG` >>
            RULE_ASSUM_TAC (REWRITE_RULE [CL_SetTheory_GraphRecKit_G_def]) >>
            CONV_TAC (DEPTH_CONV ETA_CONV) >> metis_tac []) >>
      qexists_tac `SND (SND (SND KK)) d gg` >> metis_tac []) >>
  rpt gen_tac >>
  qpat_x_assum `!v. _ <=> _` (fn th => simp [th]) >>
  rpt strip_tac >>
  `d = e \/ !v v'. L.Mem v (FST (SND (SND KK)) u) ==> L.Mem v' (FST (SND (SND KK)) u) ==> v = v'`
    by metis_tac [] >> fs [] >>
  `d = e' \/ !v v'. L.Mem v (FST (SND (SND KK)) u) ==> L.Mem v' (FST (SND (SND KK)) u) ==> v = v'`
    by metis_tac [] >> fs [] >>
  AP_TERM_TAC >> irule CL_SetTheory_eq_of_mem_piSet_app_eq >>
  qexistsl_tac [`FST (SND KK) d`, `CL_SetTheory_app L GG`, `CL_SetTheory_app L GG`, `L`] >>
  simp [] >> rpt strip_tac >>
  metis_tac [CL_SetTheory_Single_def, CL_SetTheory_app_mem_of_mem_piSet]
QED

(* Lean: ConLeche.SetTheory.GraphRecKit.rec_mem_G  SetModel_GraphRec.lean:257 *)
Theorem CL_SetTheory_GraphRecKit_rec_mem_G:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ell:num) (U:'V) (KK:('V -> 'R -> bool) # ('R -> 'V) # ('V -> 'V) # ('R -> 'V -> 'V)).
       CL_SetTheory_GraphRecKit L ell U (FST KK) (FST (SND KK)) (FST (SND (SND KK))) (SND (SND (SND KK))) ==>
       (!(u:'V).
          L.Mem u U ==>
          L.Mem (CL_SetTheory_GraphRecKit_recAt L ell U KK u)
            (CL_SetTheory_app L (CL_SetTheory_GraphRecKit_G L ell U KK) u)))
Proof
  rpt strip_tac >> rw [CL_SetTheory_GraphRecKit_recAt_def] >>
  irule CL_SetTheory_recSel_mem >> simp [] >>
  qpat_assum `CL_SetTheory L`
    (fn th => mp_tac (MATCH_MP CL_SetTheory_GraphRecKit_exu th)) >>
  disch_then (qspecl_then [`ell`, `U`, `KK`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then `u` mp_tac) >>
  simp [CL_SetTheory_Single_def]
QED

(* Lean: ConLeche.SetTheory.GraphRecKit.rec_mem_B  SetModel_GraphRec.lean:260 *)
Theorem CL_SetTheory_GraphRecKit_rec_mem_B:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ell:num) (U:'V) (KK:('V -> 'R -> bool) # ('R -> 'V) # ('V -> 'V) # ('R -> 'V -> 'V)).
       CL_SetTheory_GraphRecKit L ell U (FST KK) (FST (SND KK)) (FST (SND (SND KK))) (SND (SND (SND KK))) ==>
       (!(u:'V). L.Mem u U ==> L.Mem (CL_SetTheory_GraphRecKit_recAt L ell U KK u) (FST (SND (SND KK)) u)))
Proof
  rpt strip_tac >>
  `L.Mem (CL_SetTheory_GraphRecKit_recAt L ell U KK u)
    (CL_SetTheory_app L (CL_SetTheory_GraphRecKit_G L ell U KK) u)`
    by metis_tac [CL_SetTheory_GraphRecKit_rec_mem_G] >>
  metis_tac [CL_SetTheory_GraphRecKit_graph_mem_B]
QED

(* Lean: ConLeche.SetTheory.GraphRecKit.recGraph_mem_piSet  SetModel_GraphRec.lean:264 *)
Theorem CL_SetTheory_GraphRecKit_recGraph_mem_piSet:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ell:num) (U:'V) (KK:('V -> 'R -> bool) # ('R -> 'V) # ('V -> 'V) # ('R -> 'V -> 'V)).
       CL_SetTheory_GraphRecKit L ell U (FST KK) (FST (SND KK)) (FST (SND (SND KK))) (SND (SND (SND KK))) ==>
       (!(u:'V) (d:'R).
          L.Mem u U ==>
          FST KK u d ==>
          L.Mem
            (CL_SetTheory_graph L (\(j:'V). CL_SetTheory_GraphRecKit_recAt L ell U KK j) (FST (SND KK) d))
            (CL_SetTheory_piSet L (FST (SND KK) d)
               (\(j:'V). CL_SetTheory_app L (CL_SetTheory_GraphRecKit_G L ell U KK) j))))
Proof
  rpt strip_tac >>
  irule CL_SetTheory_graph_mem_piSet >> simp [] >> qx_gen_tac `j` >> strip_tac >>
  `L.Mem j U` by
    (fs [CL_SetTheory_GraphRecKit_def, CL_SetTheory_Subset_def] >> metis_tac []) >>
  metis_tac [CL_SetTheory_GraphRecKit_rec_mem_G]
QED

(* Lean: ConLeche.SetTheory.GraphRecKit.rec_eq  SetModel_GraphRec.lean:270 *)
Theorem CL_SetTheory_GraphRecKit_rec_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ell:num) (U:'V) (KK:('V -> 'R -> bool) # ('R -> 'V) # ('V -> 'V) # ('R -> 'V -> 'V)).
       CL_SetTheory_GraphRecKit L ell U (FST KK) (FST (SND KK)) (FST (SND (SND KK))) (SND (SND (SND KK))) ==>
       (!(u:'V) (d:'R).
          L.Mem u U ==>
          FST KK u d ==>
          CL_SetTheory_GraphRecKit_recAt L ell U KK u =
            SND (SND (SND KK)) d
              (CL_SetTheory_graph L (\(j:'V). CL_SetTheory_GraphRecKit_recAt L ell U KK j) (FST (SND KK) d))))
Proof
  rpt strip_tac >>
  qabbrev_tac `GG = CL_SetTheory_GraphRecKit_G L ell U KK` >>
  qabbrev_tac `rr = CL_SetTheory_GraphRecKit_recAt L ell U KK` >>
  qabbrev_tac `gg = CL_SetTheory_graph L rr (FST (SND KK) d)` >>
  `CL_SetTheory_Single L GG u`
    by (unabbrev_all_tac >> metis_tac [CL_SetTheory_GraphRecKit_exu]) >>
  `L.Mem (rr u) (CL_SetTheory_app L GG u)`
    by (unabbrev_all_tac >> metis_tac [CL_SetTheory_GraphRecKit_rec_mem_G]) >>
  `L.Mem gg (CL_SetTheory_piSet L (FST (SND KK) d) (CL_SetTheory_app L GG))`
    by (unabbrev_all_tac >> metis_tac [CL_SetTheory_GraphRecKit_recGraph_mem_piSet]) >>
  `CL_SetTheory_app L GG u = CL_SetTheory_gFibre L (FST KK) (FST (SND KK)) (FST (SND (SND KK))) (SND (SND (SND KK))) GG u`
    by (unabbrev_all_tac >> metis_tac [CL_SetTheory_GraphRecKit_app_G_eq]) >>
  `L.Mem (SND (SND (SND KK)) d gg) (FST (SND (SND KK)) u)`
    by (fs [CL_SetTheory_GraphRecKit_def] >>
        qpat_x_assum `!u. _ ==> !d. _ ==> !g. _` (qspec_then `u` mp_tac) >>
        impl_tac >- first_assum ACCEPT_TAC >>
        disch_then (qspec_then `d` mp_tac) >>
        impl_tac >- first_assum ACCEPT_TAC >>
        disch_then (qspec_then `gg` mp_tac) >>
        qunabbrev_tac `GG` >>
            RULE_ASSUM_TAC (REWRITE_RULE [CL_SetTheory_GraphRecKit_G_def]) >>
            CONV_TAC (DEPTH_CONV ETA_CONV) >> metis_tac []) >>
  `L.Mem (SND (SND (SND KK)) d gg) (CL_SetTheory_app L GG u)`
    by (ASM_REWRITE_TAC [] >> simp [CL_SetTheory_mem_gFibre] >> metis_tac []) >>
  metis_tac [CL_SetTheory_Single_def]
QED
