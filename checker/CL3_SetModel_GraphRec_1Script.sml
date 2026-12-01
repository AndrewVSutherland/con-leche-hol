Theory CL3_SetModel_GraphRec_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Graphs CLT_SetTheory_Core CLT_SetTheory_Derive_Sep
  CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_Tg CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Sep_1
  CLT_SetTheory_Derive_Univ CL_SetTheory_Derive_Univ_1 CLT_SetTheory_Derive_Pair CL_SetTheory_Derive_Tg_1
  CL_SetTheory_Derive_Pt_2 CL3_SetTheory_Derive_LfpFam_1 CL3_SetTheory_Derive_LfpFam_2
  CL3_SetTheory_Derive_LfpFam_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.recSel  SetModel_GraphRec.lean:73 *)
Definition CL_SetTheory_recSel_def:
  (CL_SetTheory_recSel : 'V CL_SetTheory_ops -> 'V -> 'V -> 'V) (L:'V CL_SetTheory_ops) (G:'V) (i:'V) =
    if ?(v:'V). L.Mem v (CL_SetTheory_app L G i) then
      @(x:'V). L.Mem x (CL_SetTheory_app L G i)
    else
      CL_SetTheory_pt L
End

(* Lean: ConLeche.SetTheory.recSel_mem  SetModel_GraphRec.lean:78 *)
Theorem CL_SetTheory_recSel_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(G:'V) (i:'V).
       (?(v:'V). L.Mem v (CL_SetTheory_app L G i)) ==>
       L.Mem (CL_SetTheory_recSel L G i) (CL_SetTheory_app L G i))
Proof
  rpt strip_tac >> simp [CL_SetTheory_recSel_def] >> metis_tac [SELECT_AX]
QED

(* Lean: ConLeche.SetTheory.gFibre  SetModel_GraphRec.lean:90 *)
Definition CL_SetTheory_gFibre_def:
  (CL_SetTheory_gFibre : 'V CL_SetTheory_ops -> ('V -> 'R -> bool) -> ('R -> 'V) -> ('V -> 'V) -> ('R -> 'V -> 'V) -> 'V -> 'V -> 'V)
    (L:'V CL_SetTheory_ops)
    (Dec:'V -> 'R -> bool)
    (pred:'R -> 'V)
    (B:'V -> 'V)
    (st:'R -> 'V -> 'V)
    (SS:'V)
    (u:'V) =
    CL_SetTheory_sep L (B u)
      (\(v:'V).
         ?(d:'R).
           Dec u d /\
           (?(g:'V).
              L.Mem g (CL_SetTheory_piSet L (pred d) (\(j:'V). CL_SetTheory_app L SS j)) /\ v = st d g))
End

(* Lean: ConLeche.SetTheory.gStep  SetModel_GraphRec.lean:96 *)
Definition CL_SetTheory_gStep_def:
  (CL_SetTheory_gStep : 'V CL_SetTheory_ops -> num -> 'V -> ('V -> 'R -> bool) -> ('R -> 'V) -> ('V -> 'V) -> ('R -> 'V -> 'V) -> 'V)
    (L:'V CL_SetTheory_ops)
    (ell:num)
    (U:'V)
    (Dec:'V -> 'R -> bool)
    (pred:'R -> 'V)
    (B:'V -> 'V)
    (st:'R -> 'V -> 'V) =
    CL_SetTheory_graph L
      (\(SS:'V). CL_SetTheory_famOf L (\(u:'V). CL_SetTheory_gFibre L Dec pred B st SS u) U)
      (CL_SetTheory_famSpaceIn L (CL_SetTheory_tg L ell) U)
End

(* Lean: ConLeche.SetTheory.gGraph  SetModel_GraphRec.lean:100 *)
Definition CL_SetTheory_gGraph_def:
  (CL_SetTheory_gGraph : 'V CL_SetTheory_ops -> num -> 'V -> ('V -> 'R -> bool) -> ('R -> 'V) -> ('V -> 'V) -> ('R -> 'V -> 'V) -> 'V)
    (L:'V CL_SetTheory_ops)
    (ell:num)
    (U:'V)
    (Dec:'V -> 'R -> bool)
    (pred:'R -> 'V)
    (B:'V -> 'V)
    (st:'R -> 'V -> 'V) =
    CL_SetTheory_lfpFamIn L (CL_SetTheory_tg L ell) U (CL_SetTheory_gStep L ell U Dec pred B st)
End

(* Lean: ConLeche.SetTheory.app_gStep  SetModel_GraphRec.lean:108 *)
Theorem CL_SetTheory_app_gStep:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ell:num) (U:'V) (Dec:'V -> 'R -> bool) (pred:'R -> 'V) (B:'V -> 'V) (st:'R -> 'V -> 'V) (SS:'V).
       L.Mem SS (CL_SetTheory_famSpaceIn L (CL_SetTheory_tg L ell) U) ==>
       CL_SetTheory_app L (CL_SetTheory_gStep L ell U Dec pred B st) SS =
         CL_SetTheory_famOf L (\(u:'V). CL_SetTheory_gFibre L Dec pred B st SS u) U)
Proof
  simp [CL_SetTheory_gStep_def, CL_SetTheory_app_graph]
QED

(* Lean: ConLeche.SetTheory.app_app_gStep  SetModel_GraphRec.lean:112 *)
Theorem CL_SetTheory_app_app_gStep:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ell:num) (U:'V) (Dec:'V -> 'R -> bool) (pred:'R -> 'V) (B:'V -> 'V) (st:'R -> 'V -> 'V) (SS:'V) (u:'V).
       L.Mem SS (CL_SetTheory_famSpaceIn L (CL_SetTheory_tg L ell) U) ==>
       L.Mem u U ==>
       CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_gStep L ell U Dec pred B st) SS) u =
         CL_SetTheory_gFibre L Dec pred B st SS u)
Proof
  rpt strip_tac >> simp [CL_SetTheory_app_gStep, CL_SetTheory_app_famOf]
QED

(* Lean: ConLeche.SetTheory.mem_gFibre  SetModel_GraphRec.lean:116 *)
Theorem CL_SetTheory_mem_gFibre:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(Dec:'V -> 'R -> bool) (pred:'R -> 'V) (B:'V -> 'V) (st:'R -> 'V -> 'V) (SS:'V) (u:'V) (v:'V).
       L.Mem v (CL_SetTheory_gFibre L Dec pred B st SS u) <=>
         L.Mem v (B u) /\
         (?(d:'R).
            Dec u d /\
            (?(g:'V).
               L.Mem g (CL_SetTheory_piSet L (pred d) (\(j:'V). CL_SetTheory_app L SS j)) /\ v = st d g)))
Proof
  simp [CL_SetTheory_gFibre_def, CL_SetTheory_mem_sep]
QED

(* Lean: ConLeche.SetTheory.gStep_maps  SetModel_GraphRec.lean:121 *)
Theorem CL_SetTheory_gStep_maps:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ell:num) (U:'V) (Dec:'V -> 'R -> bool) (pred:'R -> 'V) (B:'V -> 'V) (st:'R -> 'V -> 'V).
       (!(u:'V). L.Mem u U ==> L.Mem (B u) (CL_SetTheory_univ L ell)) ==>
       CL_SetTheory_MapsFamIn L (CL_SetTheory_tg L ell) U (CL_SetTheory_gStep L ell U Dec pred B st))
Proof
  rw [CL_SetTheory_MapsFamIn_def] >> simp [CL_SetTheory_app_gStep] >>
  irule CL_SetTheory_famOf_mem_famSpaceIn >> simp [] >>
  `!Y Z. L.Mem Y (CL_SetTheory_tg L ell) ==>
         CL_SetTheory_Subset L Z Y ==> L.Mem Z (CL_SetTheory_tg L ell)` by
    metis_tac [CL_SetTheory_subsetClosed_tg, CL_SetTheory_SubsetClosed_def] >>
  rpt strip_tac >> first_x_assum irule >> qexists_tac `B i` >>
  simp [CL_SetTheory_gFibre_def, CL_SetTheory_sep_subset] >>
  metis_tac [CL_SetTheory_mem_tg_of_mem_univ]
QED

(* Lean: ConLeche.SetTheory.gStep_mono  SetModel_GraphRec.lean:128 *)
Theorem CL_SetTheory_gStep_mono:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ell:num) (U:'V) (Dec:'V -> 'R -> bool) (pred:'R -> 'V) (B:'V -> 'V) (st:'R -> 'V -> 'V).
       (!(u:'V). L.Mem u U ==> (!(d:'R). Dec u d ==> CL_SetTheory_Subset L (pred d) U)) ==>
       CL_SetTheory_MonoFamIn L (CL_SetTheory_tg L ell) U (CL_SetTheory_gStep L ell U Dec pred B st))
Proof
  rw [CL_SetTheory_MonoFamIn_def, CL_SetTheory_FamLe_def, CL_SetTheory_Subset_def] >>
  gvs [CL_SetTheory_app_app_gStep, CL_SetTheory_mem_gFibre] >>
  qexists_tac `d` >> simp [] >> qexists_tac `g` >> simp [] >>
  qpat_x_assum `L.Mem g (CL_SetTheory_piSet L (pred d) _)` mp_tac >>
  simp [CL_SetTheory_mem_piSet, CL_SetTheory_Subset_def, CL_SetTheory_mem_sigmaPairs] >>
  metis_tac []
QED

(* Lean: ConLeche.SetTheory.gStep_closed  SetModel_GraphRec.lean:140 *)
Theorem CL_SetTheory_gStep_closed:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ell:num) (U:'V) (Dec:'V -> 'R -> bool) (pred:'R -> 'V) (B:'V -> 'V) (st:'R -> 'V -> 'V).
       (!(u:'V). L.Mem u U ==> L.Mem (B u) (CL_SetTheory_univ L ell)) ==>
       CL_SetTheory_IsClosedFamIn L (CL_SetTheory_tg L ell) U (CL_SetTheory_gStep L ell U Dec pred B st)
         (CL_SetTheory_famOf L B U))
Proof
  rpt strip_tac >>
  `L.Mem (CL_SetTheory_famOf L B U)
     (CL_SetTheory_famSpaceIn L (CL_SetTheory_tg L ell) U)` by
    (irule CL_SetTheory_famOf_mem_famSpaceIn >>
     metis_tac [CL_SetTheory_mem_tg_of_mem_univ]) >>
  simp [CL_SetTheory_IsClosedFamIn_def, CL_SetTheory_FamLe_def, CL_SetTheory_Subset_def,
        CL_SetTheory_app_app_gStep, CL_SetTheory_app_famOf, CL_SetTheory_mem_gFibre]
QED

(* Lean: ConLeche.SetTheory.app_gGraph_eq  SetModel_GraphRec.lean:148 *)
Theorem CL_SetTheory_app_gGraph_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ell:num) (U:'V) (Dec:'V -> 'R -> bool) (pred:'R -> 'V) (B:'V -> 'V) (st:'R -> 'V -> 'V).
       (!(u:'V). L.Mem u U ==> L.Mem (B u) (CL_SetTheory_univ L ell)) ==>
       (!(u:'V). L.Mem u U ==> (!(d:'R). Dec u d ==> CL_SetTheory_Subset L (pred d) U)) ==>
       (!(u:'V).
          L.Mem u U ==>
          CL_SetTheory_app L (CL_SetTheory_gGraph L ell U Dec pred B st) u =
            CL_SetTheory_gFibre L Dec pred B st (CL_SetTheory_gGraph L ell U Dec pred B st) u))
Proof
  rw [CL_SetTheory_gGraph_def] >>
  qabbrev_tac `CC = CL_SetTheory_tg L ell` >>
  qabbrev_tac `FF = CL_SetTheory_gStep L ell U Dec pred B st` >>
  `CL_SetTheory_DropClosed L CC` by
    (simp [Abbr `CC`, CL_SetTheory_SubsetClosed_dropClosed, CL_SetTheory_subsetClosed_tg]) >>
  `L.Mem (CL_SetTheory_empty L) CC` by simp [Abbr `CC`, CL_SetTheory_empty_mem_tg] >>
  `?X. CL_SetTheory_IsClosedFamIn L CC U FF X` by
    (qexists_tac `CL_SetTheory_famOf L B U` >>
     simp [Abbr `FF`, Abbr `CC`, CL_SetTheory_gStep_closed]) >>
  `CL_SetTheory_MonoFamIn L CC U FF` by
    (simp [Abbr `FF`, Abbr `CC`] >> irule CL_SetTheory_gStep_mono >>
     simp [] >> first_assum ACCEPT_TAC) >>
  `CL_SetTheory_MapsFamIn L CC U FF` by
    simp [Abbr `FF`, Abbr `CC`, CL_SetTheory_gStep_maps] >>
  `CL_SetTheory_app L (CL_SetTheory_app L FF (CL_SetTheory_lfpFamIn L CC U FF)) u =
   CL_SetTheory_app L (CL_SetTheory_lfpFamIn L CC U FF) u` by
    metis_tac [CL_SetTheory_app_lfpFamIn_eq] >>
  pop_assum (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
  unabbrev_all_tac >>
  simp [CL_SetTheory_app_app_gStep, CL_SetTheory_lfpFamIn_mem, CL_SetTheory_empty_mem_tg]
QED

(* Lean: ConLeche.SetTheory.gGraph_mem_B  SetModel_GraphRec.lean:157 *)
Theorem CL_SetTheory_gGraph_mem_B:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(ell:num) (U:'V) (Dec:'V -> 'R -> bool) (pred:'R -> 'V) (B:'V -> 'V) (st:'R -> 'V -> 'V).
       (!(u:'V). L.Mem u U ==> L.Mem (B u) (CL_SetTheory_univ L ell)) ==>
       (!(u:'V). L.Mem u U ==> (!(d:'R). Dec u d ==> CL_SetTheory_Subset L (pred d) U)) ==>
       (!(u:'V) (v:'V).
          L.Mem u U ==>
          L.Mem v (CL_SetTheory_app L (CL_SetTheory_gGraph L ell U Dec pred B st) u) ==>
          L.Mem v (B u)))
Proof
  rpt strip_tac >>
  `CL_SetTheory_app L (CL_SetTheory_gGraph L ell U Dec pred B st) u =
   CL_SetTheory_gFibre L Dec pred B st (CL_SetTheory_gGraph L ell U Dec pred B st) u` by
    (irule CL_SetTheory_app_gGraph_eq >> simp [] >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `L.Mem v (CL_SetTheory_app L (CL_SetTheory_gGraph _ _ _ _ _ _ _) u)` mp_tac >>
  simp [CL_SetTheory_mem_gFibre]
QED

(* Lean: ConLeche.SetTheory.Single  SetModel_GraphRec.lean:166 *)
Definition CL_SetTheory_Single_def:
  (CL_SetTheory_Single : 'V CL_SetTheory_ops -> 'V -> 'V -> bool) (L:'V CL_SetTheory_ops) (G:'V) (u:'V) <=>
    (?(v:'V). L.Mem v (CL_SetTheory_app L G u)) /\
    (!(v:'V) (v':'V). L.Mem v (CL_SetTheory_app L G u) ==> L.Mem v' (CL_SetTheory_app L G u) ==> v = v')
End

(* Lean: ConLeche.SetTheory.GraphRecKit  SetModel_GraphRec.lean:172 *)
Definition CL_SetTheory_GraphRecKit_def:
  CL_SetTheory_GraphRecKit (L:'V CL_SetTheory_ops) (ell:num) (U:'V) (Dec:'V -> 'R -> bool) (pred:'R -> 'V)
    (B:'V -> 'V)
    (st:'R -> 'V -> 'V) <=>
    (!(u:'V). L.Mem u U ==> (!(d:'R). Dec u d ==> CL_SetTheory_Subset L (pred d) U)) /\
    (!(u:'V). L.Mem u U ==> L.Mem (B u) (CL_SetTheory_univ L ell)) /\
    (!(u:'V).
       L.Mem u U ==>
       (!(d:'R).
          Dec u d ==>
          (!(g:'V).
             L.Mem g
               (CL_SetTheory_piSet L (pred d)
                  (\(j:'V). CL_SetTheory_app L (CL_SetTheory_gGraph L ell U Dec pred B st) j)) ==>
             L.Mem (st d g) (B u)))) /\
    (!(u:'V).
       L.Mem u U ==>
       (!(d:'R) (d':'R).
          Dec u d ==> Dec u d' ==> d = d' \/ (!(v:'V) (v':'V). L.Mem v (B u) ==> L.Mem v' (B u) ==> v = v'))) /\
    (!(P:'V -> bool).
       (!(u:'V). L.Mem u U ==> (?(d:'R). Dec u d /\ (!(j:'V). L.Mem j (pred d) ==> P j)) ==> P u) ==>
       (!(u:'V). L.Mem u U ==> P u))
End

(* Lean: ConLeche.SetTheory.huniq_of_dec  SetModel_GraphRec.lean:199 *)
Theorem CL_SetTheory_huniq_of_dec:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(U:'V) (Dec:'V -> 'R -> bool) (B:'V -> 'V).
       (!(u:'V). L.Mem u U ==> (!(d:'R) (d':'R). Dec u d ==> Dec u d' ==> d = d')) ==>
       (!(u:'V).
          L.Mem u U ==>
          (!(d:'R) (d':'R).
             Dec u d ==>
             Dec u d' ==>
             d = d' \/ (!(v:'V) (v':'V). L.Mem v (B u) ==> L.Mem v' (B u) ==> v = v'))))
Proof
  metis_tac []
QED

(* Lean: ConLeche.SetTheory.huniq_of_prop  SetModel_GraphRec.lean:206 *)
Theorem CL_SetTheory_huniq_of_prop:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(U:'V) (Dec:'V -> 'R -> bool) (B:'V -> 'V).
       (!(u:'V). L.Mem u U ==> L.Mem (B u) (CL_SetTheory_univ L 0)) ==>
       (!(u:'V).
          L.Mem u U ==>
          (!(d:'R) (d':'R).
             Dec u d ==>
             Dec u d' ==>
             d = d' \/ (!(v:'V) (v':'V). L.Mem v (B u) ==> L.Mem v' (B u) ==> v = v'))))
Proof
  rpt strip_tac >> disj2_tac >> rpt strip_tac >>
  `L.Mem (B u) (CL_SetTheory_univZero L)` by metis_tac [CL_SetTheory_univ_zero] >>
  metis_tac [CL_SetTheory_eq_pt_of_mem_univZero]
QED
