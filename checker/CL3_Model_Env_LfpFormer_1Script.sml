Theory CL3_Model_Env_LfpFormer_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Tower_TowerKit CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs CLT_SetTheory_Core
  CLT_SetModel_Ops CL_SetModel_Ops_2 CLT_SetTheory_Derive_Pt CL_SetModel_Ops_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_Ops_1 CL3_SetModel_Ops_2 CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Graphs_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.mkPisAV_append'  Model_Env_LfpFormer.lean:39 *)
Theorem CL_Model_mkPisAV_append':
  !(B:CL_Term_Term) (ab1:CL_Term_Term list) (ab2:CL_Term_Term list).
    CL_Semantics_mkPisAV (ab1 ++ ab2) B = CL_Semantics_mkPisAV ab1 (CL_Semantics_mkPisAV ab2 B)
Proof
  gen_tac >> Induct_on `ab1` >> simp [CL_Semantics_mkPisAV_def]
QED

Theorem lfpFormer_piV_app[local]:
  !L A B f a. CL_SetTheory L ==>
    L.Mem f (CL_SetModel_piV L A B) ==> L.Mem a A ==>
    L.Mem (CL_SetTheory_app L f a) (B a)
Proof
  rw [CL_SetModel_piV_def] >>
  qspecl_then [`L`, `CL_SetModel_propN L A B`, `A`, `f`, `a`, `B`]
    mp_tac CL_SetModel_app_mem_piR >>
  simp [CL_SetModel_propN_eq_zero]
QED

Theorem lfpFormer_tower_app[local]:
  !L rho d ab B f a. CL_SetTheory L ==>
    L.Mem f (CL_SetModel_piV L (CL_Semantics_interp L rho d)
      (\x. CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Semantics_mkPisAV ab B))) ==>
    L.Mem a (CL_Semantics_interp L rho d) ==>
    L.Mem (CL_SetTheory_app L f a)
      (CL_Semantics_interp L (CL_Semantics_cons a rho) (CL_Semantics_mkPisAV ab B))
Proof
  rpt gen_tac >>
  qspecl_then [`L`, `CL_Semantics_interp L rho d`,
    `\x. CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Semantics_mkPisAV ab B)`,
    `f`, `a`] (ACCEPT_TAC o BETA_RULE) lfpFormer_piV_app
QED

(* Lean: ConLeche.Model.foldl_app_mem_mkPisAV_pos  Model_Env_LfpFormer.lean:47 *)
Theorem CL_Model_foldl_app_mem_mkPisAV_pos:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(B:CL_Term_Term) (ab:CL_Term_Term list) (rho:num -> 'V) (bs:'V list) (f:'V).
       CL_Semantics_SpineFit L rho ab bs ==>
       L.Mem f (CL_Semantics_interp L rho (CL_Semantics_mkPisAV ab B)) ==>
       L.Mem (FOLDL (CL_SetTheory_app L) f bs) (CL_Semantics_interp L (CL_Semantics_consList bs rho) B))
Proof
  gen_tac >> disch_tac >> gen_tac >> Induct_on `ab` >>
  rpt gen_tac >> Cases_on `bs` >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_mkPisAV_def,
        CL_Semantics_consList_def, CL_Semantics_interp_def] >>
  rpt strip_tac >> first_x_assum irule >> simp [] >>
  qspecl_then [`L`, `rho`, `h`, `ab`, `B`, `f`, `h'`] mp_tac lfpFormer_tower_app >>
  simp []
QED

Theorem lfpFormer_piV_ext[local]:
  !L A B f g. CL_SetTheory L ==>
    L.Mem f (CL_SetModel_piV L A B) ==>
    L.Mem g (CL_SetModel_piV L A B) ==>
    (!a. L.Mem a A ==> CL_SetTheory_app L f a = CL_SetTheory_app L g a) ==>
    f = g
Proof
  rw [CL_SetModel_piV_def] >>
  Cases_on `CL_SetModel_propN L A B = 0` >-
    metis_tac [CL_SetModel_eq_pt_of_mem_piR_zero] >>
  fs [CL_SetModel_piR_def] >>
  `CL_SetTheory_graph L (CL_SetTheory_app L f) A = f /\
   CL_SetTheory_graph L (CL_SetTheory_app L g) A = g` by
    (conj_tac >> metis_tac [CL_SetTheory_eq_graph_app_of_mem_piSet, ETA_AX]) >>
  `CL_SetTheory_graph L (CL_SetTheory_app L f) A =
   CL_SetTheory_graph L (CL_SetTheory_app L g) A` by
    (irule CL_SetTheory_graph_congr >> simp []) >>
  metis_tac []
QED

(* Lean: ConLeche.Model.eq_of_mem_mkPisAV_pos  Model_Env_LfpFormer.lean:53 *)
Theorem CL_Model_eq_of_mem_mkPisAV_pos:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(B:CL_Term_Term) (ab:CL_Term_Term list) (rho:num -> 'V) (f:'V) (g:'V).
       L.Mem f (CL_Semantics_interp L rho (CL_Semantics_mkPisAV ab B)) ==>
       L.Mem g (CL_Semantics_interp L rho (CL_Semantics_mkPisAV ab B)) ==>
       (!(bs:'V list).
          CL_Semantics_SpineFit L rho ab bs ==>
          FOLDL (CL_SetTheory_app L) f bs = FOLDL (CL_SetTheory_app L) g bs) ==>
       f = g)
Proof
  gen_tac >> disch_tac >> gen_tac >> Induct_on `ab` >-
    (rpt strip_tac >> first_x_assum (qspec_then `[]` mp_tac) >>
     simp [CL_Semantics_SpineFit_def]) >>
  simp [CL_Semantics_mkPisAV_def, CL_Semantics_interp_def] >>
  rpt strip_tac >>
  qspecl_then [`L`, `CL_Semantics_interp L rho h`,
    `\x. CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Semantics_mkPisAV ab B)`,
    `f`, `g`] mp_tac lfpFormer_piV_ext >>
  simp [] >> disch_then match_mp_tac >> rpt strip_tac >>
  qpat_x_assum `!rho f g. _` (qspecl_then
    [`CL_Semantics_cons a rho`, `CL_SetTheory_app L f a`, `CL_SetTheory_app L g a`] mp_tac) >>
  impl_tac >- (qspecl_then [`L`, `rho`, `h`, `ab`, `B`, `f`, `a`]
                 mp_tac lfpFormer_tower_app >> simp []) >>
  impl_tac >- (qspecl_then [`L`, `rho`, `h`, `ab`, `B`, `g`, `a`]
                 mp_tac lfpFormer_tower_app >> simp []) >>
  impl_tac >- (rpt strip_tac >> first_x_assum (qspec_then `a::bs` mp_tac) >>
              simp [CL_Semantics_SpineFit_def]) >>
  simp []
QED
