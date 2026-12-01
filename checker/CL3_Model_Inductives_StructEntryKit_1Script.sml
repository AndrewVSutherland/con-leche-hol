Theory CL3_Model_Inductives_StructEntryKit_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Tower_TowerKit CLT_Term_Subst CLT_Model_Env_Laws CL_Term_Subst_1 CLT_SetModel_Ops
  CL_Semantics_Interp_1 CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs
  CLT_Semantics_WellDenoted CL_Model_Rules_RedSoundKit_2 CL_SetModel_Ops_3 CL_SetTheory_Derive_Graphs_1
  CLT_SetTheory_Core CL_Model_Rules_RedSoundKit_4 CL_SetModel_Ops_2 CLT_SetTheory_Derive_TypeU
  CL_SetTheory_Derive_Pt_1 CL_Semantics_WellDenoted_1 CLT_Verify_Denote CLT_SetTheory_Derive_Univ
  CLT_SetTheory_Derive_Sigma CL_SetTheory_Derive_Sigma_1 CL3_Model_IndTele_1 CL3_Verify_Denote_TeleOpen_1
  CL3_Model_IndFrame_1 CL3_Model_IndFrame_2 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Term_Syntax_1 CL3_Term_Syntax_2 CL3_SetTheory_Derive_Univ_1 CL3_SetTheory_Derive_Sigma_1
  CL3_SetTheory_Derive_Sigma_2 CL3_Semantics_Interp_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.piTeleAV_mkPisAV  Model_Inductives_StructEntryKit.lean:54 *)
Theorem CL_Model_piTeleAV_mkPisAV:
  !(ds:CL_Term_Term list) (b:CL_Term_Term).
    CL_Model_PiTeleAV (LENGTH ds) (CL_Semantics_mkPisAV ds b) (REVERSE ds) b
Proof
  Induct_on `ds` >> simp [CL_Semantics_mkPisAV_def, REVERSE_DEF, ADD1,
    CL_Model_PiTeleAV_nil, CL_Model_PiTeleAV_cons]
QED

(* Lean: ConLeche.Model.peelPis_of_piTeleAV  Model_Inductives_StructEntryKit.lean:63 *)
Theorem CL_Model_peelPis_of_piTeleAV:
  !(k:num) (TT:CL_Term_Term) (Gamma:CL_Term_Term list) (R:CL_Term_Term).
    CL_Model_PiTeleAV k TT Gamma R ==>
    (!(ws:CL_Term_Term list).
       LENGTH ws = k ==> CL_Term_Term_peelPis TT ws = SOME (CL_Term_Term_instSeq ws (k - 1) R))
Proof
  Induct_on `k`
  >- (simp [Once CL_Model_PiTeleAV_cases, CL_Term_Term_peelPis_def,
      CL_Term_Term_instSeq_def]) >>
  rpt strip_tac >>
  qpat_x_assum `CL_Model_PiTeleAV (SUC _) _ _ _`
    (strip_assume_tac o MATCH_MP CL_Model_PiTeleAV_succ_inv o ONCE_REWRITE_RULE [ADD1]) >>
  Cases_on `ws` >> gvs [CL_Term_Term_peelPis_def, CL_Term_Term_instSeq_def] >>
  drule_then (qspecl_then [`h`, `0`] assume_tac) CL_Model_PiTeleAV_inst >>
  fs [] >>
  qpat_x_assum `!TT Gamma R. _` (qspecl_then
    [`CL_Term_Term_inst B h 0`, `CL_Model_ctxInstAtAV h 0 Gamma'`,
     `CL_Term_Term_inst R h (LENGTH t)`] mp_tac) >>
  simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.instSeq_pi_dom  Model_Inductives_StructEntryKit.lean:93 *)
Theorem CL_Model_instSeq_pi_dom:
  !(ws:CL_Term_Term list) (t:num) (A:CL_Term_Term) (B:CL_Term_Term).
    ?(B':CL_Term_Term).
      CL_Term_Term_instSeq ws t (CL_Term_Term_pi A B) = CL_Term_Term_pi (CL_Term_Term_instSeq ws t A) B'
Proof
  Induct_on `ws` >> simp [CL_Term_Term_instSeq_def, CL_Term_Term_inst_pi]
QED

Theorem spineFit_lam_mem[local]:
  !L A FF a v. CL_SetTheory L /\ CL_SetModel_lamV L A FF = v /\
    v <> CL_SetTheory_pt L /\ CL_SetModel_AppliesTo L v a ==> L.Mem a A
Proof
  metis_tac [CL_SetModel_lamV_eq_graph, CL_SetModel_appliesTo_graph]
QED

(* Lean: ConLeche.Model.spineFit_of_wellDenoted_mkAppN_lam  Model_Inductives_StructEntryKit.lean:106 *)
Theorem CL_Model_spineFit_of_wellDenoted_mkAppN_lam:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(lds:CL_Term_Term list) (b:CL_Term_Term) (f:CL_Term_Term) (args:CL_Term_Term list) (rho:num -> 'V) (sigma:num -> 'V).
       CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN f args) ==>
       CL_Semantics_interp L rho (CL_Term_Term_mkAppN f args) <> CL_SetTheory_pt L ==>
       CL_Semantics_interp L rho f = CL_Semantics_interp L sigma (CL_Semantics_mkLamsAV lds b) ==>
       LENGTH args = LENGTH lds ==>
       CL_Semantics_SpineFit L sigma lds (MAP (CL_Semantics_interp L rho) args))
Proof
  gen_tac >> strip_tac >> Induct_on `lds` >> rpt gen_tac >>
  Cases_on `args` >> simp [CL_Semantics_SpineFit_def, CL_Term_Term_mkAppN_def] >>
  rpt disch_tac >>
  rename1 `L.Mem (CL_Semantics_interp L rho arg) (CL_Semantics_interp L sigma dom) /\
    CL_Semantics_SpineFit L _ lds (MAP _ args)` >>
  `CL_Semantics_WellDenoted L rho (CL_Term_Term_app f arg)`
    by metis_tac [CL_Model_Rules_mkAppN_head] >>
  `CL_Semantics_interp L rho f <> CL_SetTheory_pt L`
    by metis_tac [CL_Semantics_interp_app, CL_SetTheory_app_pt,
      CL_Model_Rules_interp_mkAppN_of_pt] >>
  `CL_SetModel_AppliesTo L (CL_Semantics_interp L rho f)
    (CL_Semantics_interp L rho arg)`
    by metis_tac [CL_Semantics_WellDenoted_app_clause] >>
  `CL_SetModel_lamV L (CL_Semantics_interp L sigma dom)
    (\x. CL_Semantics_interp L (CL_Semantics_cons x sigma) (CL_Semantics_mkLamsAV lds b)) =
    CL_Semantics_interp L rho f`
    by (sym_tac >> simp [CL_Semantics_mkLamsAV_def, CL_Semantics_interp_lam]) >>
  `L.Mem (CL_Semantics_interp L rho arg) (CL_Semantics_interp L sigma dom)`
    by (drule_all spineFit_lam_mem >> simp []) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `!b f args rho sigma. _` (qspecl_then
    [`b`, `CL_Term_Term_app f arg`, `args`, `rho`,
     `CL_Semantics_cons (CL_Semantics_interp L rho arg) sigma`] mp_tac) >>
  qpat_x_assum `CL_SetModel_lamV _ _ _ = _` (fn th =>
    simp [CL_Semantics_interp_app, CL_Semantics_mkLamsAV_def,
          CL_Semantics_interp_lam, GSYM th, CL_SetModel_app_lamV])
QED

(* Lean: ConLeche.Model.nat_max_self  Model_Inductives_StructEntryKit.lean:142 *)
Theorem CL_Model_nat_max_self:
  !(w:num). MAX w w = w
Proof
  simp [MAX_DEF]
QED

(* Lean: ConLeche.Model.wellDenoted_projNV_pt  Model_Inductives_StructEntryKit.lean:144 *)
Theorem CL_Model_wellDenoted_projNV_pt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(i:num) (e:CL_Term_Term) (rho:num -> 'V).
       CL_Semantics_WellDenoted L rho e ==>
       CL_Semantics_interp L rho e = CL_SetTheory_pt L ==>
       CL_Semantics_WellDenoted L rho (CL_Verify_projNV i e))
Proof
  gen_tac >> strip_tac >>
  `L.Mem (CL_SetTheory_pt L)
    (CL_SetTheory_sigmaSet L 0 (CL_SetTheory_unitSet L) (\x. CL_SetTheory_unitSet L))`
    by (irule CL_SetTheory_pt_mem_sigma >> simp [] >>
        qexistsl_tac [`CL_SetTheory_pt L`, `CL_SetTheory_pt L`] >>
        simp [CL_SetTheory_pt_mem_unitSet]) >>
  Induct_on `i` >> simp [CL_Verify_projNV_def] >> rpt strip_tac
  >- (simp [CL_Semantics_WellDenoted_fst] >>
      qexistsl_tac [`0`, `0`, `CL_SetTheory_unitSet L`, `\x. CL_SetTheory_unitSet L`] >>
      simp [CL_Model_nat_max_self, CL_SetTheory_unitSet_mem_univ]) >>
  first_x_assum irule >> simp [CL_Semantics_interp_snd, CL_SetTheory_ssnd_pt,
    CL_Semantics_WellDenoted_snd] >>
  qexistsl_tac [`0`, `0`, `CL_SetTheory_unitSet L`, `\x. CL_SetTheory_unitSet L`] >>
  simp [CL_Model_nat_max_self, CL_SetTheory_unitSet_mem_univ]
QED
