Theory CL3_Model_Inductives_GenRecRules_11
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env CLT_Verify_Denote_Lemmas CLT_Verify_Denote CL_Semantics_Kit_1
  CLT_Verify_Denote_VClosed CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs CLT_SetModel_Ops
  CLT_SetTheory_Core CL_SetModel_Ops_2 CLT_Semantics_Tower_TowerKit CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_GenRecRules_1 CL3_Model_Inductives_GenRecRules_3
  CL3_Model_Inductives_GenRecRules_5 CL3_Model_Inductives_GenRecRules_7 CL3_Model_Inductives_GenRecRules_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.denoteSpine_map  Model_Inductives_GenRecRules.lean:685 *)
Theorem CL_Model_denoteSpine_map:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (d:num) (ass:CL_Expr list) (vs:CL_Term_Term list).
    CL_Verify_DenoteSpine acval env phi d ass vs ==>
    vs =
      MAP (\(a:CL_Expr). CL_Option_getD (CL_Verify_denote acval env phi d a) CL_Term_instInhabitedTerm) ass
Proof
  rpt gen_tac >> qid_spec_tac ‘vs’ >> qid_spec_tac ‘ass’ >>
  ho_match_mp_tac CL_Verify_DenoteSpine_ind >>
  simp [CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.interp_lamsApp_congr  Model_Inductives_GenRecRules.lean:692 *)
Theorem CL_Model_interp_lamsApp_congr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(h1:CL_Term_Term) (h2:CL_Term_Term) (args:CL_Term_Term list) (tele:CL_Term_Term list) (D:num) (sigma:num -> 'V) (sigma':num -> 'V).
       CL_Semantics_DomsBelow D tele ==>
       (!(e:CL_Term_Term). MEM e args ==> CL_Term_Term_bvarsBelow (D + LENGTH tele) e) ==>
       (!(i:num). i < D ==> sigma i = sigma' i) ==>
       (!(bs:'V list).
          LENGTH bs = LENGTH tele ==>
          CL_Semantics_interp L (CL_Semantics_consList bs sigma) h1 =
            CL_Semantics_interp L (CL_Semantics_consList bs sigma') h2) ==>
       CL_Semantics_interp L sigma (CL_Semantics_mkLamsAV tele (CL_Term_Term_mkAppN h1 args)) =
         CL_Semantics_interp L sigma' (CL_Semantics_mkLamsAV tele (CL_Term_Term_mkAppN h2 args)))
Proof
  gen_tac >> strip_tac >> ntac 3 gen_tac >> Induct_on ‘tele’
  >- (rpt strip_tac >>
      first_x_assum (qspec_then ‘[]’ mp_tac) >>
      simp [CL_Semantics_consList_nil, CL_Semantics_mkLamsAV_def,
            CL_Semantics_interp_mkAppN] >>
      strip_tac >>
      irule FOLDL_CONG >> simp [] >> rpt strip_tac >>
      AP_TERM_TAC >>
      irule CL_Semantics_interp_congr_below >> simp [] >>
      qexists_tac ‘D’ >> gvs []) >>
  rpt strip_tac >>
  gvs [CL_Semantics_DomsBelow_def, CL_Semantics_mkLamsAV_def,
       CL_Semantics_interp_def] >>
  ‘CL_Semantics_interp L sigma' h = CL_Semantics_interp L sigma h’ by
    (qspecl_then [‘L’,‘h’,‘D’,‘sigma'’,‘sigma’] mp_tac
       CL_Semantics_interp_congr_below >> simp []) >>
  simp [] >>
  irule CL_SetModel_lamV_congr >> simp [] >> rpt strip_tac >>
  first_x_assum irule >> conj_tac
  >- (rpt strip_tac >>
      first_x_assum (qspec_then ‘x :: bs’ mp_tac) >>
      simp [CL_Semantics_consList_cons]) >>
  qexists_tac ‘D + 1’ >> rpt conj_tac
  >- (rpt strip_tac >> first_x_assum drule >>
      ‘D + SUC (LENGTH tele) = D + 1 + LENGTH tele’ by decide_tac >>
      simp [])
  >- (Cases >> simp [CL_Semantics_cons_def, ADD1])
  >- simp []
QED
