Theory CL3_Model_Inductives_TargetOutChain_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT_Term_Subst CLT_SetTheory_Core CL3_Model_Inductives_TargetIhData_1
  CL3_Model_Inductives_TargetIhData_2 CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecData_18 CL3_Kernel_Inductives_RecCheck_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2
  CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5
  CL3_Semantics_Tower_BlockRecTower_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.tgtFdomsK  Model_Inductives_TargetOutChain.lean:46 *)
Definition CL_Model_tgtFdomsK_def:
  (CL_Model_tgtFdomsK : num -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_Name -> num) -> num -> num -> CL_Term_Term list)
    (KK:num)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (envC:CL_Env)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (psi:CL_Name -> num)
    (c:num)
    (i:num) =
    CL_Model_liftDomsK KK (LENGTH (CL_Model_blockRulePdomsAV acval envC p (CL_tgtRs out) psi c))
      (CL_Model_tgtFdomsAV p out acval envC psi c i)
End

(* Lean: ConLeche.Model.tgtMkK  Model_Inductives_TargetOutChain.lean:53 *)
Definition CL_Model_tgtMkK_def:
  (CL_Model_tgtMkK : num -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> CL_BlockShape -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> (CL_Name -> num) -> num -> num -> CL_Term_Term)
    (KK:num)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (envC:CL_Env)
    (p:CL_BlockShape)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (psi:CL_Name -> num)
    (c:num)
    (i:num) =
    CL_Term_Term_liftN KK (CL_Model_tgtMkAV p out acval envC psi c i)
      (LENGTH (CL_Model_blockRulePdomsAV acval envC p (CL_tgtRs out) psi c) +
         LENGTH (CL_Model_tgtFdomsAV p out acval envC psi c i))
End

(* Lean: ConLeche.Model.liftEsK  Model_Inductives_TargetOutChain.lean:61 *)
Definition CL_Model_liftEsK_def:
  (CL_Model_liftEsK : num -> num -> CL_Term_Term list -> CL_Term_Term list) (KK:num) (n:num)
    (es:CL_Term_Term list) =
    MAP (\(e:CL_Term_Term). CL_Term_Term_liftN KK e n) es
End

(* Lean: ConLeche.Model.chainFit_base  Model_Inductives_TargetOutChain.lean:65 *)
Theorem CL_Model_chainFit_base:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (a:num -> 'V) (rho:num -> 'V) (pd:CL_Term_Term list) (fd:CL_Term_Term list).
       CL_Model_liftDomsK KK 0 pd = pd ==>
       (!(xs:'V list) (fs:'V list).
          LENGTH xs = LENGTH pd ==>
          CL_Semantics_SpineFit L (CL_Semantics_chainFrame KK a rho)
            (pd ++ CL_Model_liftDomsK KK (LENGTH pd) fd)
            (xs ++ fs) ==>
          CL_Semantics_SpineFit L rho (pd ++ fd) (xs ++ fs)))
Proof
  rpt strip_tac >>
  drule_then assume_tac CL_Semantics_spineFit_append_inv >>
  first_x_assum (qspecl_then [`pd`, `CL_Model_liftDomsK KK (LENGTH pd) fd`,
                              `CL_Semantics_chainFrame KK a rho`, `xs ++ fs`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then `ys` (qx_choose_then `gs` strip_assume_tac)) >>
  `LENGTH ys = LENGTH pd` by
    (drule_then (qspecl_then [`pd`, `CL_Semantics_chainFrame KK a rho`, `ys`] match_mp_tac)
       CL_Semantics_SpineFit_length_eq >> first_assum ACCEPT_TAC) >>
  `LENGTH xs = LENGTH ys` by fs [] >>
  qpat_x_assum `xs ++ fs = ys ++ gs` mp_tac >>
  simp [APPEND_11_LENGTH] >>
  disch_then (CONJUNCTS_THEN (SUBST_ALL_TAC o SYM)) >>
  drule_then assume_tac CL_Model_spineFit_liftDomsK >>
  qpat_x_assum `!k b r ds ws vs. _` (fn th =>
    qspecl_then [`KK`, `a`, `rho`, `pd`, `[]`, `xs`] mp_tac th >>
    qspecl_then [`KK`, `a`, `rho`, `fd`, `xs`, `fs`] mp_tac th) >>
  simp [CL_Semantics_consList_def] >>
  rpt strip_tac >>
  irule CL_Semantics_SpineFit_append >> simp []
QED
