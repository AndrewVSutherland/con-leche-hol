Theory CL3_Model_Inductives_TargetClassRows_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env CLT_SetTheory_Core
  CLT3_Kernel_Inductives_BlockShape CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
  CL3_Model_Inductives_TargetClasses_7 CL3_Model_Inductives_TargetClasses_8
  CL3_Model_Inductives_BlockRecGraph_1 CL3_Model_Inductives_BlockRecPreRun_1
  CL3_Model_Inductives_BlockRecPreRun_2 CL3_Model_Inductives_BlockRecPreRun_3
  CL3_Model_Inductives_BlockRecPreRun_4 CL3_Model_Inductives_BlockRecPreRun_5
  CL3_Model_Inductives_BlockRecPreRun_6 CL3_Model_Inductives_BlockRecPreRun_7
  CL3_Model_Inductives_BlockRecPreRun_8 CL3_Model_Inductives_BlockRecPreRun_9
  CL3_Model_Inductives_BlockRecPreRun_10 CL3_Model_Inductives_BlockRecPreRun_11
  CL3_Model_Inductives_BlockRecPreRun_12 CL3_Model_Inductives_BlockRecPreRun_13
  CL3_Model_Inductives_BlockRecPreRun_14 CL3_Model_Inductives_BlockRecPreRun_15
  CL3_Model_Inductives_BlockRecPreRun_16 CL3_Model_Inductives_BlockRecPreRun_17
  CL3_Kernel_Inductives_RecCheck_1 CL3_SetModel_UnionRec_1 CL3_Model_Inductives_TargetRuleData_1
  CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3
  CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_6
  CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9
  CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecData_18 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.TgtClassIndG  Model_Inductives_TargetClassRows.lean:32 *)
Definition CL_Model_TgtClassIndG_def:
  (CL_Model_TgtClassIndG : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> 'V CL_Model_BlockData -> (num -> 'V CL_Model_LfpDatum) -> (num -> num) -> (num -> CL_ConstantVal) -> (CL_Name -> num) -> (num -> 'V) -> ('V list -> num -> num -> 'V list -> 'V -> bool) -> bool)
    (L:'V CL_SetTheory_ops)
    (envC:CL_Env)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (d:'V CL_Model_BlockData)
    (Dc:num -> 'V CL_Model_LfpDatum)
    (mc:num -> num)
    (cvc:num -> CL_ConstantVal)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (call:'V list -> num -> num -> 'V list -> 'V -> bool) <=>
    !(xs:'V list) (P:'V -> bool).
      (!(u:'V).
         L.Mem u
           (CL_SetTheory_unionSet L (LENGTH (CL_tgtRs out))
              (CL_Model_tgtClsIs L d Dc mc cvc acval envC p out psi rho xs)
              (CL_Model_tgtClsCr L d Dc mc cvc acval envC p out psi rho xs)) ==>
         (?(e:num # (num # 'V list)).
            CL_Model_graphDecG L (CL_Model_tgtClsIs L d Dc mc cvc acval envC p out psi rho)
              (CL_Model_tgtClsInj d Dc mc cvc p out psi)
              (CL_Model_blockRecNCt (CL_tgtRs out))
              (LENGTH (CL_tgtRs out))
              (CL_Model_tgtClsFit L d Dc mc cvc acval envC p out psi rho)
              xs
              u
              e /\
            (!(v:'V).
               L.Mem v
                 (CL_Model_graphPredG L (CL_Model_tgtClsIs L d Dc mc cvc acval envC p out psi rho)
                    (CL_Model_tgtClsCr L d Dc mc cvc acval envC p out psi rho)
                    (LENGTH (CL_tgtRs out))
                    call
                    xs
                    e) ==>
               P v)) ==>
         P u) ==>
      (!(u:'V).
         L.Mem u
           (CL_SetTheory_unionSet L (LENGTH (CL_tgtRs out))
              (CL_Model_tgtClsIs L d Dc mc cvc acval envC p out psi rho xs)
              (CL_Model_tgtClsCr L d Dc mc cvc acval envC p out psi rho xs)) ==>
         P u)
End

(* Lean: ConLeche.Model.tgtClsIs_pref  Model_Inductives_TargetClassRows.lean:67 *)
Theorem CL_Model_tgtClsIs_pref:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (p:CL_BlockShape) (psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list) (c:num) (i:'V).
       L.Mem i (CL_Model_tgtClsIs L d Dc mc cvc acval envC p out psi rho xs c) ==>
       CL_Semantics_SpineFit L rho (CL_Model_blockRulePdomsAV acval envC p (CL_tgtRs out) psi c) xs)
Proof
  rpt strip_tac >>
  drule_then drule CL_Model_tgtClsIs_guard >>
  simp [CL_Model_tgtClsG_def] >>
  IF_CASES_TAC >> simp []
QED
