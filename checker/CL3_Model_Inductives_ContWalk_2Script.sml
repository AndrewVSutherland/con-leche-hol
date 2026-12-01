Theory CL3_Model_Inductives_ContWalk_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Env_EnvModel
  CLT_Rules_Rel CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted CLT_SetTheory_Core
  CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT3_Kernel_Inductives_FieldTele CLT_Model_Currency
  CLT_Model_Rules_Inputs CLT_Model_Rules_Motive CLT_Semantics_Sat CLT_SetTheory_Derive_Graphs
  CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_LfpTuple CLT_Verify_Denote_Lemmas CLT_Verify_InferLeaves
  CLT_Verify_Level CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_Positivity_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_NestPosMono_1
  CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3 CL3_Semantics_Inductives_HoleMono_1
  CL3_Semantics_Inductives_HoleMono_2 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Verify_Inductives_NestContInv_1 CL3_Verify_Inductives_NestContInv_2 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_3 CL3_Kernel_TypeChecker_1 CL3_Model_CtxOkP_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_ContLeaf_1
  CL3_Model_Inductives_ContLeaf_2 CL3_Model_Inductives_ContLeaf_3 CL3_Model_Inductives_ContLeaf_5
  CL3_Model_Inductives_ContLeaf_6 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8
  CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10 CL3_Model_Inductives_FamilyRun_1
  CL3_Model_Inductives_FamilyRun_2 CL3_Model_Reading_SubstFvars_1 CL3_Semantics_Inductives_FieldsEqOn_1
  CL3_Semantics_NoBVar_1 CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2 CL3_Model_Inductives_ContWalk_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.grpTuple  Model_Inductives_ContWalk.lean:146 *)
Definition CL_Model_grpTuple_def:
  (CL_Model_grpTuple : 'V CL_SetTheory_ops -> 'V CL_Model_LfpDatum -> (CL_Name -> num) -> (CL_Name # CL_Expr) list -> (num -> 'V) -> (num -> 'V) -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (D:'V CL_Model_LfpDatum)
    (psi:CL_Name -> num)
    (grp:(CL_Name # CL_Expr) list)
    (rhop:num -> 'V)
    (rhop':num -> 'V)
    (c:num) =
    if CL_Model_InGrp D grp c then
      CL_Model_LfpDatum_carrier L D psi rhop' c
    else
      CL_Model_LfpDatum_carrier L D psi rhop c
End

(* Lean: ConLeche.Model.frameRel  Model_Inductives_ContWalk.lean:152 *)
Definition CL_Model_frameRel_def:
  (CL_Model_frameRel : 'V CL_SetTheory_ops -> ((num -> 'V) -> (num -> 'V) -> bool) -> 'V CL_Model_LfpDatum -> (CL_Name -> num) -> (CL_Name # CL_Expr) list -> CL_Term_Term list -> num -> (num -> 'V) -> (num -> 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (R0:(num -> 'V) -> (num -> 'V) -> bool)
    (D:'V CL_Model_LfpDatum)
    (psi:CL_Name -> num)
    (grp:(CL_Name # CL_Expr) list)
    (dsa:CL_Term_Term list)
    (hi:num)
    (sigma:num -> 'V)
    (sigma':num -> 'V) =
    ?(rho:num -> 'V) (rho':num -> 'V).
      (R0 rho rho' /\ CL_Model_KeyFit L D psi dsa hi rho /\ CL_Model_KeyFit L D psi dsa hi rho') /\
      sigma =
        CL_Semantics_consList
          (CL_Model_grpVals L D psi grp (CL_Model_keyFrame L dsa hi rho)
             (CL_Model_grpTuple L D psi grp (CL_Model_keyFrame L dsa hi rho)
                (CL_Model_keyFrame L dsa hi rho')))
          rho /\
      sigma' =
        CL_Semantics_consList
          (CL_Model_grpVals L D psi grp (CL_Model_keyFrame L dsa hi rho')
             (CL_Model_LfpDatum_carrier L D psi (CL_Model_keyFrame L dsa hi rho')))
          rho'
End
