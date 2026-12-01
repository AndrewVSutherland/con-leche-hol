Theory CL3_Semantics_Tower_SumTower_17
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_SetTheory_Core CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_SetModel_TaggedSum_1 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.sumInjAtAV  Semantics_Tower_SumTower.lean:1269 *)
Definition CL_Semantics_sumInjAtAV_def:
  (CL_Semantics_sumInjAtAV : num -> CL_Term_Term list list -> num -> CL_Term_Term -> CL_Term_Term -> CL_Term_Term)
    (w:num)
    (Fss:CL_Term_Term list list)
    (d:num)
    (tag:CL_Term_Term)
    (payload:CL_Term_Term) =
    CL_Term_Term_mkAppN (CL_Term_Term_const CL_Term_BConst_psigmaMk [w; w])
      [CL_Semantics_natAV;
       CL_Term_Term_lam CL_Semantics_natAV
         (CL_Semantics_caseAVAt w (MAP (CL_Semantics_towerBodyAV w) Fss) (d + 1) (CL_Term_Term_bvar 0));
       tag;
       payload]
End

(* Lean: ConLeche.Semantics.injW  Semantics_Tower_SumTower.lean:1276 *)
Definition CL_Semantics_injW_def:
  (CL_Semantics_injW : 'V CL_SetTheory_ops -> num -> num -> 'V -> 'V) (L:'V CL_SetTheory_ops) (w:num)
    (i:num)
    (a:'V) =
    if w = 0 then CL_SetTheory_pt L else CL_SetTheory_Tower_inj L i a
End

(* Lean: ConLeche.Semantics.injW_zero  Semantics_Tower_SumTower.lean:1279 *)
Theorem CL_Semantics_injW_zero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(i:num) (a:'V). CL_Semantics_injW L 0 i a = CL_SetTheory_pt L)
Proof
  simp [CL_Semantics_injW_def]
QED

(* Lean: ConLeche.Semantics.injW_pos  Semantics_Tower_SumTower.lean:1280 *)
Theorem CL_Semantics_injW_pos:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num). w <> 0 ==> (!(i:num) (a:'V). CL_Semantics_injW L w i a = CL_SetTheory_Tower_inj L i a))
Proof
  simp [CL_Semantics_injW_def]
QED

(* Lean: ConLeche.Semantics.injW_mem  Semantics_Tower_SumTower.lean:1282 *)
Theorem CL_Semantics_injW_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (f:num -> 'V) (i:num) (a:'V).
       L.Mem a (f i) ==> L.Mem (CL_Semantics_injW L w i a) (CL_SetTheory_Tower_sumSet L w f))
Proof
  rpt strip_tac >> Cases_on `w = 0` >> gvs [CL_Semantics_injW_def]
  >- metis_tac [CL_SetTheory_Tower_pt_mem_sumSet_zero]
  >> metis_tac [CL_SetTheory_Tower_inj_mem]
QED
