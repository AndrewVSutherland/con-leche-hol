Theory CL3_SetTheory_Derive_Graphs_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Graphs CL_SetTheory_Derive_Sep_1 CLT_SetTheory_Core
  CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Sep CL_SetTheory_Derive_Pair_1
  CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Empty_1
  CL_SetTheory_Derive_Graphs_2 CL3_SetTheory_Derive_Empty_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.app_eq_empty_of_not_mem  SetTheory_Derive_Graphs.lean:215 *)
Theorem CL_SetTheory_app_eq_empty_of_not_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(f:'V) (a:'V).
       f <> CL_SetTheory_pt L ==>
       (!(y:'V). ~L.Mem (CL_SetTheory_kpair L a y) f) ==>
       CL_SetTheory_app L f a = CL_SetTheory_empty L)
Proof
  rpt strip_tac >> simp [CL_SetTheory_app_def] >>
  `!z x. L.Mem z (L.sUnion x) <=> ?y. L.Mem y x /\ L.Mem z y` by
    fs [CL_SetTheory_def] >>
  `!x y. (!z. L.Mem z x <=> L.Mem z y) ==> x = y` by
    fs [CL_SetTheory_def] >>
  first_x_assum irule >>
  asm_simp_tac bool_ss [CL_SetTheory_mem_sep, CL_SetTheory_not_mem_empty]
QED

(* Lean: ConLeche.SetTheory.app_graph_of_not_mem  SetTheory_Derive_Graphs.lean:223 *)
Theorem CL_SetTheory_app_graph_of_not_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:'V -> 'V) (A:'V) (a:'V).
       ~L.Mem a A ==> CL_SetTheory_app L (CL_SetTheory_graph L FF A) a = CL_SetTheory_empty L)
Proof
  rpt strip_tac >> irule CL_SetTheory_app_eq_empty_of_not_mem >>
  simp [CL_SetTheory_graph_ne_pt, CL_SetTheory_mem_graph] >>
  metis_tac [CL_SetTheory_kpair_inj]
QED

(* Lean: ConLeche.SetTheory.app_empty  SetTheory_Derive_Graphs.lean:231 *)
Theorem CL_SetTheory_app_empty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(a:'V). CL_SetTheory_app L (CL_SetTheory_empty L) a = CL_SetTheory_empty L)
Proof
  rpt strip_tac >> irule CL_SetTheory_app_eq_empty_of_not_mem >>
  metis_tac [GEN_ALL CL_SetTheory_pt_ne_empty, CL_SetTheory_not_mem_empty]
QED

(* Lean: ConLeche.SetTheory.app_off_dom_of_mem_piSet  SetTheory_Derive_Graphs.lean:237 *)
Theorem CL_SetTheory_app_off_dom_of_mem_piSet:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (f:'V) (a:'V) (B:'V -> 'V).
       L.Mem f (CL_SetTheory_piSet L A B) ==> ~L.Mem a A ==> CL_SetTheory_app L f a = CL_SetTheory_empty L)
Proof
  rpt strip_tac >>
  drule_all (Q.SPECL [`L`, `A`, `f`, `B`] CL_SetTheory_eq_graph_app_of_mem_piSet) >>
  disch_then (SUBST1_TAC o SYM) >>
  simp [CL_SetTheory_app_graph_of_not_mem]
QED

(* Lean: ConLeche.SetTheory.eq_of_mem_piSet_app_eq  SetTheory_Derive_Graphs.lean:242 *)
Theorem CL_SetTheory_eq_of_mem_piSet_app_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(A:'V) (f:'V) (g:'V) (B:'V -> 'V) (B':'V -> 'V).
       L.Mem f (CL_SetTheory_piSet L A B) ==>
       L.Mem g (CL_SetTheory_piSet L A B') ==>
       (!(x:'V). L.Mem x A ==> CL_SetTheory_app L f x = CL_SetTheory_app L g x) ==>
       f = g)
Proof
  rpt strip_tac >>
  `CL_SetTheory_graph L (\x. CL_SetTheory_app L f x) A = f` by
    (qspecl_then [`L`, `A`, `f`, `B`] mp_tac CL_SetTheory_eq_graph_app_of_mem_piSet >> simp []) >>
  `CL_SetTheory_graph L (\x. CL_SetTheory_app L g x) A = g` by
    (qspecl_then [`L`, `A`, `g`, `B'`] mp_tac CL_SetTheory_eq_graph_app_of_mem_piSet >> simp []) >>
  qspecl_then [`L`, `\x. CL_SetTheory_app L f x`,
               `\x. CL_SetTheory_app L g x`, `A`]
    mp_tac CL_SetTheory_graph_congr >> simp []
QED
