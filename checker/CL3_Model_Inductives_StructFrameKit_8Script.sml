Theory CL3_Model_Inductives_StructFrameKit_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Model_Env_Laws CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core
  CL_Semantics_Tower_TowerKit_1 CLT_Verify_Denote_VClosed CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Semantics_WellDenoted CLT_Kernel_Level CLT_Kernel_ExprOps CLT_Kernel_Env CLT_Model_Env_EnvModel
  CLT_Verify_Denote CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_IndTele_1 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.teleFit_mkPisAV_of_spineFit  Model_Inductives_StructFrameKit.lean:1243 *)
Theorem CL_Model_teleFit_mkPisAV_of_spineFit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(B:CL_Term_Term) (tl:CL_Term_Term list) (rho:num -> 'V) (bs:'V list).
       CL_Semantics_SpineFit L rho tl bs ==>
       CL_Model_TeleFit L rho (CL_Semantics_mkPisAV tl B) bs
         (CL_Semantics_interp L (CL_Semantics_consList bs rho) B))
Proof
  gen_tac >> disch_tac >> gen_tac >> Induct_on `tl` >>
  rpt gen_tac >> Cases_on `bs` >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_mkPisAV_def,
        CL_Semantics_consList_def, CL_Model_TeleFit_nil] >>
  strip_tac >> irule CL_Model_TeleFit_cons >> simp [] >>
  first_x_assum irule >> simp []
QED

(* Lean: ConLeche.Model.spineFit_of_teleFit  Model_Inductives_StructFrameKit.lean:1258 *)
Theorem CL_Model_spineFit_of_teleFit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(pds:CL_Term_Term list) (b:CL_Term_Term) (rho:num -> 'V) (ts:'V list) (rest:'V).
       LENGTH ts = LENGTH pds ==>
       CL_Model_TeleFit L rho (CL_Semantics_mkPisAV pds b) ts rest ==>
       CL_Semantics_SpineFit L rho pds ts)
Proof
  gen_tac >> disch_tac >> Induct_on `pds` >>
  rpt gen_tac >> Cases_on `ts` >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_mkPisAV_def] >>
  disch_tac >> simp [Once CL_Model_TeleFit_cases] >>
  strip_tac >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.mkPisAV_inj  Model_Inductives_StructFrameKit.lean:1290 *)
Theorem CL_Model_mkPisAV_inj:
  !(pps1:CL_Term_Term list) (pps2:CL_Term_Term list) (b1:CL_Term_Term) (b2:CL_Term_Term).
    LENGTH pps1 = LENGTH pps2 ==>
    CL_Semantics_mkPisAV pps1 b1 = CL_Semantics_mkPisAV pps2 b2 ==>
    pps1 = pps2 /\ b1 = b2
Proof
  Induct_on `pps1` >> rpt gen_tac >> Cases_on `pps2` >>
  simp [CL_Semantics_mkPisAV_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.stripPisAV_of_piTeleAV  Model_Inductives_StructFrameKit.lean:1304 *)
Theorem CL_Model_stripPisAV_of_piTeleAV:
  !(k:num) (TT:CL_Term_Term) (Gamma:CL_Term_Term list) (R:CL_Term_Term).
    CL_Model_PiTeleAV k TT Gamma R ==>
    (?(pps:CL_Term_Term list). CL_Semantics_stripPisAV k TT = SOME (pps, R) /\ REVERSE pps = Gamma)
Proof
  ho_match_mp_tac CL_Model_PiTeleAV_ind >> conj_tac
  >- (gen_tac >> qexists_tac `[]` >> simp [CL_Semantics_stripPisAV_def]) >>
  rpt strip_tac >> qexists_tac `A :: pps` >>
  simp [GSYM ADD1, CL_Semantics_stripPisAV_def]
QED

(* Lean: ConLeche.Model.DomsBelow.drop  Model_Inductives_StructFrameKit.lean:1320 *)
Theorem CL_Model_DomsBelow_drop:
  !(k:num) (ds:CL_Term_Term list) (j:num).
    CL_Semantics_DomsBelow k ds ==> CL_Semantics_DomsBelow (k + j) (DROP j ds)
Proof
  Induct_on `j` >> simp [] >> rpt gen_tac >> Cases_on `ds` >>
  simp [DROP_def, CL_Semantics_DomsBelow_def] >> strip_tac >>
  `k + SUC j = (k + 1) + j` by decide_tac >>
  asm_rewrite_tac [] >> first_x_assum irule >> simp []
QED

(* Lean: ConLeche.Model.FormerData  Model_Inductives_StructFrameKit.lean:1331 *)
Definition CL_Model_FormerData_def:
  CL_Model_FormerData (L:'V CL_SetTheory_ops) (env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (cvT:CL_ConstantVal)
    (nP:num)
    (resSort:CL_Level)
    (pps:(CL_Name -> num) -> CL_Term_Term list) <=>
    (!(psi:CL_Name -> num).
       CL_Verify_denote m env psi 0 cvT.type =
         SOME (CL_Semantics_mkPisAV (pps psi) (CL_Term_Term_sort (CL_Level_eval psi resSort)))) /\
    (!(psi:CL_Name -> num). LENGTH (pps psi) = nP) /\
    (!(psi:CL_Name -> num) (rho:num -> 'V).
       CL_Semantics_WellDenoted L rho
         (CL_Semantics_mkPisAV (pps psi) (CL_Term_Term_sort (CL_Level_eval psi resSort)))) /\
    (!(psi:CL_Name -> num). CL_Semantics_DomsBelow 0 (pps psi)) /\
    (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
       (!(p:CL_Name). MEM p cvT.levelParams ==> psi1 p = psi2 p) ==>
       pps psi1 = pps psi2 /\ CL_Level_eval psi1 resSort = CL_Level_eval psi2 resSort) /\
    (?(bs:CL_Expr list) (s:CL_Level). CL_Expr_stripPis nP cvT.type = SOME (bs, CL_Expr_sort s))
End
