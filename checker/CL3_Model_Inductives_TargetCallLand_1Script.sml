Theory CL3_Model_Inductives_TargetCallLand_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CL_SetTheory_Derive_Pt_1 CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs
  CL_SetModel_Ops_3 CLT_SetModel_Ops CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Univ
  CL3_SetTheory_Derive_Graphs_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Env_LfpAcc_1 CL3_Model_Env_LfpAcc_2 CL3_Model_Env_LfpAcc_3
  CL3_Model_Env_LfpAcc_4 CL3_Model_Env_LfpAcc_5 CL3_Model_Env_LfpAcc_6 CL3_Model_Env_LfpAcc_7
  CL3_Model_Env_LfpAcc_8 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.holeFam_foldl_ne_pt  Model_Inductives_TargetCallLand.lean:39 *)
Theorem CL_Model_holeFam_foldl_ne_pt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Fs:CL_Term_Term list) (vs:'V list) (g:'V list -> 'V).
       (!(ws:'V list). CL_Semantics_SpineFit L rho Fs ws ==> g ws <> CL_SetTheory_pt L) ==>
       LENGTH vs = LENGTH Fs ==>
       (!(k:num).
          CL_Semantics_SpineFit L rho (TAKE k Fs) (TAKE k vs) ==>
          (?(ws:'V list). CL_Semantics_SpineFit L rho Fs ws /\ TAKE k ws = TAKE k vs)) ==>
       FOLDL (CL_SetTheory_app L) (CL_Model_holeFam L rho Fs g) vs <> CL_SetTheory_pt L)
Proof
  rpt gen_tac >> disch_tac >> Induct_on `Fs`
  >- (rpt gen_tac >> Cases_on `vs` >>
      simp [CL_Model_holeFam_def, CL_Semantics_SpineFit_def] >> metis_tac []) >>
  rpt gen_tac >> rename1 `CL_Model_holeFam L rho (FF::Fs) g` >>
  Cases_on `vs` >> simp [] >>
  rename1 `FOLDL _ (CL_SetTheory_app L _ a) vs` >>
  ntac 3 strip_tac >>
  `?w ws. CL_Semantics_SpineFit L rho (FF::Fs) (w::ws)` by
    (qpat_x_assum `!k. CL_Semantics_SpineFit L rho (TAKE k (FF::Fs)) _ ==> _`
       (qspec_then `0` mp_tac) >>
     simp [CL_Semantics_SpineFit_def] >>
     disch_then (qx_choose_then `us` assume_tac) >>
     Cases_on `us` >> fs [CL_Semantics_SpineFit_def] >> metis_tac []) >>
  `L.Mem w (CL_Semantics_interp L rho FF) /\
   CL_Semantics_SpineFit L (CL_Semantics_cons w rho) Fs ws` by
    fs [CL_Semantics_SpineFit_def] >>
  Cases_on `L.Mem a (CL_Semantics_interp L rho FF)`
  >- (simp [CL_Model_holeFam_def, CL_SetModel_app_lamV] >>
      qpat_x_assum `!rho1 vs1 g1. _ ==> LENGTH vs1 = LENGTH Fs ==> _` (qspecl_then [`CL_Semantics_cons a rho`, `vs`, `\us. g (a::us)`] mp_tac) >>
      impl_tac >- (simp [GSYM CONJ_ASSOC] >> metis_tac [CL_Semantics_SpineFit_def]) >>
      impl_tac >- simp [] >>
      impl_tac
      >- (rpt strip_tac >>
          qpat_x_assum `!k. CL_Semantics_SpineFit L rho (TAKE k (FF::Fs)) _ ==> _`
            (qspec_then `SUC k` mp_tac) >>
          simp [CL_Semantics_SpineFit_def] >>
          disch_then (qx_choose_then `us` strip_assume_tac) >>
          Cases_on `us` >> fs [CL_Semantics_SpineFit_def] >> metis_tac []) >>
      simp []) >>
  `CL_Model_holeFam L (CL_Semantics_cons w rho) Fs (\us. g (w::us)) <>
   CL_SetTheory_pt L` by
    (`g (w::ws) <> CL_SetTheory_pt L` by
       (qpat_x_assum `!us. CL_Semantics_SpineFit L rho (FF::Fs) us ==> _`
          (qspec_then `w::ws` mp_tac) >> simp []) >>
     `FOLDL (CL_SetTheory_app L)
        (CL_Model_holeFam L (CL_Semantics_cons w rho) Fs (\us. g (w::us))) ws = g (w::ws)` by
       (qpat_x_assum `CL_SetTheory L`
          (fn cl => mp_tac (MP (Q.SPEC `L` CL_Model_holeFam_app) cl)) >>
        disch_then (qspecl_then [`CL_Semantics_cons w rho`, `Fs`, `ws`, `\us. g (w::us)`] mp_tac) >>
        simp []) >>
     strip_tac >>
     pop_assum (fn h => qpat_x_assum `FOLDL _ _ ws = g (w::ws)`
       (mp_tac o REWRITE_RULE [h])) >>
     simp [CL_Model_foldlApp_pt] >>
     ONCE_REWRITE_TAC [EQ_SYM_EQ] >> simp []) >>
  `CL_Model_holeFam L rho (FF::Fs) g <> CL_SetTheory_pt L` by
    (mp_tac (Q.SPECL [`L`, `CL_Semantics_interp L rho FF`,
       `\x. CL_Model_holeFam L (CL_Semantics_cons x rho) Fs (\us. g (x::us))`, `w`]
       CL_SetModel_lamV_ne_pt_of) >>
     simp [CL_Model_holeFam_def]) >>
  `CL_Model_holeFam L rho (FF::Fs) g =
   CL_SetTheory_graph L
     (\x. CL_Model_holeFam L (CL_Semantics_cons x rho) Fs (\us. g (x::us)))
     (CL_Semantics_interp L rho FF)` by
    (qpat_x_assum `CL_Model_holeFam L rho (FF::Fs) g <> _`
       (assume_tac o REWRITE_RULE [CL_Model_holeFam_def]) >>
     simp [CL_Model_holeFam_def, CL_SetModel_lamV_eq_graph]) >>
  simp [CL_SetTheory_app_graph_of_not_mem, CL_Model_foldlApp_empty] >>
  ONCE_REWRITE_TAC [EQ_SYM_EQ] >> simp [CL_SetTheory_pt_ne_empty]
QED

(* Lean: ConLeche.Model.fieldsBound_take  Model_Inductives_TargetCallLand.lean:78 *)
Theorem CL_Model_fieldsBound_take:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Fs:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_FieldsBound L w rho Fs ==> (!(k:num). CL_Semantics_FieldsBound L w rho (TAKE k Fs)))
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> Induct_on `Fs`
  >- simp [CL_Semantics_FieldsBound_def] >>
  rpt gen_tac >> simp [CL_Semantics_FieldsBound_def] >>
  strip_tac >> Cases_on `k` >> simp [CL_Semantics_FieldsBound_def] >>
  metis_tac []
QED
