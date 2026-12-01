Theory CL3_Model_Inductives_BlockRecData_15
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_SetTheory_Core
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Env CLT_Semantics_Tower_TowerKit CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2
  CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3
  CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10
  CL3_Model_Inductives_BlockRecData_11 CL3_Model_Inductives_BlockRecData_12
  CL3_Model_Inductives_BlockRecData_13 CL3_Model_Inductives_BlockRecData_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockRuleHapp_run  Model_Inductives_BlockRecData.lean:1673 *)
Theorem CL_Model_blockRuleHapp_run:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(p:CL_BlockShape) (c:num) (ctor:CL_ConstantVal # num) (Ra:CL_Term_Term).
       (?(lds:CL_Term_Term list) (A:CL_Term_Term).
          Ra = CL_Semantics_mkLamsAV lds A /\ LENGTH lds = CL_BlockShape_rulePrefixAt p c + SND ctor) ==>
       (!(rho:num -> 'V).
          CL_Semantics_WellDenoted L rho Ra ==>
          (!(xs:CL_Term_Term list) (ys:CL_Term_Term list) (nP:num).
             (!(lds:CL_Term_Term list) (A:CL_Term_Term).
                Ra = CL_Semantics_mkLamsAV lds A ==>
                LENGTH lds = CL_BlockShape_rulePrefixAt p c + SND ctor ==>
                CL_Semantics_SpineFit L rho lds
                  (MAP (CL_Semantics_interp L rho) (TAKE (CL_BlockShape_rulePrefixAt p c) xs) ++
                     MAP (CL_Semantics_interp L rho) (DROP nP ys))) ==>
             (!(a:CL_Term_Term). MEM a xs ==> CL_Semantics_WellDenoted L rho a) ==>
             (!(b:CL_Term_Term). MEM b ys ==> CL_Semantics_WellDenoted L rho b) ==>
             CL_Semantics_WellDenoted L rho
               (CL_Term_Term_mkAppN Ra (TAKE (CL_BlockShape_rulePrefixAt p c) xs ++ DROP nP ys)))))
Proof
  rpt strip_tac >>
  drule_then (qspecl_then
    [`lds`, `A`, `Ra`,
     `TAKE (CL_BlockShape_rulePrefixAt p c) xs ++ DROP nP ys`, `rho`, `rho`] mp_tac)
    CL_Model_mkAppN_wellDenoted_of_lam >>
  simp [MEM_APPEND, MAP_APPEND] >>
  metis_tac [MEM_TAKE, MEM_DROP_IMP]
QED
