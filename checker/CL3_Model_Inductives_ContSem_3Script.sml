Theory CL3_Model_Inductives_ContSem_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT_Rules_Rel
  CLT_Kernel_Level CLT_Term_Syntax CLT_Semantics_Interp CLT_Term_Subst CLT_SetTheory_Core
  CL3_Model_Inductives_ContLeaf_1 CL3_Model_Inductives_ContLeaf_2 CL3_Model_Inductives_ContLeaf_3
  CL3_Model_Inductives_ContLeaf_5 CL3_Model_Inductives_ContLeaf_6 CL3_Kernel_Inductives_Positivity_1
  CL3_Kernel_CheckerBase_1 CL3_Model_Inductives_ContFrame_1 CL3_Model_Inductives_ContFrame_2
  CL3_Model_Inductives_ContFrame_3 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8
  CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_ContSem_1 CL3_Model_Inductives_ContSem_2
  CL3_Semantics_Tower_BlockRecTower_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.familyKeyCheck_run  Model_Inductives_ContSem.lean:108 *)
Theorem CL_Model_familyKeyCheck_run:
  !(env:CL_Env) (findQ:CL_Name -> CL_ConstantInfo option) (FF:num) (d:num) (c:CL_Name) (cv:CL_ConstantVal) (caps:CL_IndCaps).
    findQ c = SOME (CL_ConstantInfo_indInfo cv caps) ==>
    (!(us:CL_Level list) (ds:CL_Expr list).
       CL_familyKeyCheck_CheckM (CL_fueledOps CL_CheckMode_verified FF) env findQ d c us ds =
         CL_Except_ok () ==>
       (?(ty:CL_Expr).
          CL_familyTelescope_CheckM (CL_fueledOps CL_CheckMode_verified FF) env cv caps = CL_Except_ok ty /\
          LENGTH us = LENGTH cv.levelParams /\
          CL_Rules_CertsF env d (CL_Expr_instantiateLevelParams cv.levelParams us ty) ds))
Proof
  rpt strip_tac >>
  drule_all CL_Model_familyKeyCheck_inv >> strip_tac >>
  qexists_tac `tyC` >>
  asm_simp_tac std_ss [] >>
  metis_tac [CL_Model_checkSpineAt_certs]
QED

(* Lean: ConLeche.Model.keyFrame_lift  Model_Inductives_ContSem.lean:121 *)
Theorem CL_Model_keyFrame_lift:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(dsa:CL_Term_Term list) (h:num) (vs:'V list) (rho:num -> 'V).
       CL_Model_keyFrame L (MAP (\(x:CL_Term_Term). CL_Term_Term_liftN (LENGTH vs) x 0) dsa) (h + LENGTH vs)
         (CL_Semantics_consList vs rho) =
         CL_Model_keyFrame L dsa h rho)
Proof
  rpt strip_tac >>
  asm_simp_tac std_ss
    [CL_Model_keyFrame_def, MAP_MAP_o, combinTheory.o_DEF,
     CL_Semantics_interp_liftN_consList, ADD_ASSOC,
     CL_Semantics_consList_apply_add] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> REFL_TAC
QED
