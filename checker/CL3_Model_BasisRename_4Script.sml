Theory CL3_Model_BasisRename_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Basis CLT_Verify_EnvPreds CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Level
  CLT_Verify_Denote_Pinned CLT_Kernel_Basis_Names CLT_Term_Syntax CL_Model_Reading_Levels_2 CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Verify_Level CLT_Verify_Denote CL_Kernel_Name_1 CLT_Kernel_ExprOps
  CL_Verify_EnvWF_1 CLT_Semantics_WellDenoted CLT_Verify_Denote_VClosed CLT_Verify_EnvWF CLT_Kernel_CoreDefs
  CLT3_Kernel_CoreDefs CL3_Verify_PinRen_1 CL3_Verify_PinRen_2 CL3_Verify_PinRen_3 CL3_Verify_Level_1
  CLT_Kernel_Basis_Nat CLT_Kernel_Basis_Empty CLT_Kernel_Basis_False
  CLT_Kernel_Basis_Quot CLT_Kernel_Basis_Builder CL_EvalLemmas
  CL3_Model_BasisRename_1 CL3_Model_BasisRename_2 CL3_Model_BasisRename_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Verify.PinCopy.recr  Model_BasisRename.lean:475 *)
Theorem CL_Verify_PinCopy_recr:
  !(pin:CL_ConstantInfo) (c':CL_ConstantInfo) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
    CL_Verify_PinCopy (CL_ConstantInfo_recInfo cv mI rP isK rules) pin ==>
    CL_Verify_PinCopy c' pin ==>
    CL_Verify_pinShapeOk pin ==>
    (?(cv':CL_ConstantVal) (rules':CL_RecRule list).
       c' = CL_ConstantInfo_recInfo cv' mI rP isK rules' /\
       (!(rl':CL_RecRule).
          MEM rl' rules' ==>
          (?(rl:CL_RecRule).
             MEM rl rules /\
             rl'.ctor = rl.ctor /\
             rl'.nfields = rl.nfields /\
             (rl'.fire = CL_RecRuleFire_plain /\ rl.fire = CL_RecRuleFire_plain \/
              (?(ls:CL_Level list).
                 rl.fire = CL_RecRuleFire_levels ls /\
                 rl'.fire =
                   CL_RecRuleFire_levels
                     (MAP (CL_Level_subst cv.levelParams (MAP CL_Level_param cv'.levelParams)) ls) /\
                 (!(l:CL_Level). MEM l ls ==> CL_Level_allParamsDefined cv.levelParams l) /\
                 LENGTH ls = LENGTH (CL_ConstantInfo_toConstantVal (CL_pinnedInfo rl.ctor)).levelParams)) /\
             rl'.rhs =
               CL_Expr_instantiateLevelParams cv.levelParams (MAP CL_Level_param cv'.levelParams) rl.rhs)))
Proof
  rpt gen_tac >>
  qabbrev_tac `ps = (CL_ConstantInfo_toConstantVal c').levelParams` >>
  Cases_on `pin` >>
  simp [CL_Verify_PinCopy_def, CL_ConstantInfo_atLps_def,
        CL_ConstantInfo_toConstantVal_def, CL_Verify_pinShapeOk_def,
        LET_THM, EVERY_MEM] >>
  rpt strip_tac >>
  gvs [CL_ConstantVal_atLps_def, MEM_MAP] >>
  qpat_x_assum `!r. MEM r l ==> _` (drule_then strip_assume_tac) >>
  qexists_tac `<| ctor := rl.ctor; nfields := rl.nfields;
       fire := CL_RecRuleFire_atLps C.levelParams (MAP CL_Level_param cv.levelParams) rl.fire;
       rhs := CL_Expr_instantiateLevelParams C.levelParams (MAP CL_Level_param cv.levelParams) rl.rhs |>` >>
  conj_tac >- (qexists_tac `rl` >> simp []) >> simp [] >>
  conj_tac
  >- (Cases_on `rl.fire` >> gvs [CL_RecRuleFire_atLps_def, EVERY_MEM] >>
      conj_tac
      >- (simp [MAP_MAP_o, combinTheory.o_DEF] >> irule MAP_CONG >> simp [] >>
          metis_tac [CL_Verify_level_subst_ren, LENGTH_MAP])
      >- (simp [MEM_MAP, PULL_EXISTS] >> metis_tac [CL_Verify_level_defined_ren]))
  >- metis_tac [CL_Verify_inst_ren, LENGTH_MAP]
QED

(* Lean: ConLeche.Verify.ConstRen.len  Model_BasisRename.lean:540 *)
Theorem CL_Verify_ConstRen_len:
  !(c:CL_ConstantInfo) (c':CL_ConstantInfo).
    CL_Verify_ConstRen c c' ==>
    LENGTH (CL_ConstantInfo_toConstantVal c').levelParams =
      LENGTH (CL_ConstantInfo_toConstantVal c).levelParams
Proof
  rw [CL_Verify_ConstRen_def, CL_Verify_PinCopy_def] >> metis_tac []
QED

(* Lean: ConLeche.Verify.ConstRen.inst  Model_BasisRename.lean:546 *)
Theorem CL_Verify_ConstRen_inst:
  !(c:CL_ConstantInfo) (c':CL_ConstantInfo).
    CL_Verify_ConstRen c c' ==>
    (!(us:CL_Level list).
       LENGTH us = LENGTH (CL_ConstantInfo_toConstantVal c).levelParams ==>
       CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal c').levelParams us
         (CL_ConstantInfo_toConstantVal c').type =
         CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal c).levelParams us
           (CL_ConstantInfo_toConstantVal c).type)
Proof
  rw [CL_Verify_ConstRen_def] >>
  metis_tac [CL_Verify_PinCopy_inst, CL_Verify_pinnedInfo_wf]
QED

(* Lean: ConLeche.Verify.ConstRen.ctor  Model_BasisRename.lean:554 *)
Theorem CL_Verify_ConstRen_ctor:
  !(cv:CL_ConstantVal) (nP:num) (nF:num) (TT:CL_Name) (c':CL_ConstantInfo).
    CL_Verify_ConstRen (CL_ConstantInfo_ctorInfo cv nP nF TT) c' ==>
    (?(cv':CL_ConstantVal). c' = CL_ConstantInfo_ctorInfo cv' nP nF TT)
Proof
  rw [CL_Verify_ConstRen_def] >> metis_tac [CL_Verify_PinCopy_ctor]
QED

(* Lean: ConLeche.Model.denote_pair  Model_BasisRename.lean:568 *)
Theorem CL_Model_denote_pair:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(c:CL_ConstantInfo) (c':CL_ConstantInfo).
          CL_Verify_ConstRen c c' ==>
          (!(psi:CL_Name -> num) (d:num).
             CL_Verify_denote m env psi d (CL_ConstantInfo_toConstantVal c').type =
               CL_Verify_denote m env
                 (CL_Level_substFn psi (CL_ConstantInfo_toConstantVal c).levelParams
                    (MAP CL_Level_param (CL_ConstantInfo_toConstantVal c').levelParams))
                 d
                 (CL_ConstantInfo_toConstantVal c).type)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >>
  rewrite_tac [CL_Verify_ConstRen_def] >>
  strip_tac >> rpt gen_tac
  >- gvs [CL_Level_substFn_param_self]
  >- (
    drule_then strip_assume_tac CL_Verify_pinnedInfo_wf >>
    ` (CL_ConstantInfo_toConstantVal c').type =
       CL_Expr_instantiateLevelParams (CL_ConstantInfo_toConstantVal c).levelParams
         (MAP CL_Level_param (CL_ConstantInfo_toConstantVal c').levelParams)
         (CL_ConstantInfo_toConstantVal c).type`
      by metis_tac [CL_Verify_PinCopy_type_eq] >>
    metis_tac [CL_Model_denotePInstLevels])
QED

(* Lean: ConLeche.Model.renTr_pair  Model_BasisRename.lean:579 *)
Theorem CL_Model_renTr_pair:
  !(env:CL_Env) (env':CL_Env) (n:CL_Name) (c:CL_ConstantInfo) (c':CL_ConstantInfo).
    CL_Env_findQ env n = SOME c ==>
    CL_Env_findQ env' n = SOME c' ==>
    (!(psi:CL_Name -> num).
       CL_Model_renTr env env' n psi =
         CL_Level_substFn psi (CL_ConstantInfo_toConstantVal c).levelParams
           (MAP CL_Level_param (CL_ConstantInfo_toConstantVal c').levelParams))
Proof
  rw [CL_Model_renTr_def]
QED

(* Lean: ConLeche.Model.pinnedStructT_congr  Model_BasisRename.lean:586 *)
Theorem CL_Model_pinnedStructT_congr:
  !(n:CL_Name) (psi1:CL_Name -> num) (psi2:CL_Name -> num).
    MEM n CL_reservedBasisNames ==>
    (!(p:CL_Name). MEM p (CL_ConstantInfo_toConstantVal (CL_pinnedInfo n)).levelParams ==> psi1 p = psi2 p) ==>
    CL_Verify_pinnedStructT n psi1 = CL_Verify_pinnedStructT n psi2
Proof
  rw [CL_reservedBasisNames_def, MEM] >>
  fs [CL_Verify_pinnedStructT_def, CL_pinnedInfo_def, CL_ConstantInfo_toConstantVal_def,
      CL_eqName_def, CL_eqReflName_def, CL_natName_def, CL_natZeroName_def, CL_natSuccName_def,
      CL_emptyName_def, CL_falseName_def, CL_quotName_def, CL_quotMkName_def, CL_quotLiftName_def,
      CL_quotIndName_def, CL_quotSoundName_def, CL_Str_11,
      CL_natRecA_def, CL_emptyRecA_def, CL_falseRecA_def,
      CL_quotA_def, CL_quotMkA_def, CL_quotLiftA_def, CL_quotIndA_def,
      CL_uN_def, CL_vN_def, CL_BasisDSL_uN_def, CL_BasisDSL_vN_def, CL_BasisDSL_bn_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.substFn_map_param_agree  Model_BasisRename.lean:603 *)
Theorem CL_Model_substFn_map_param_agree:
  !(psi1:CL_Name -> num) (psi2:CL_Name -> num) (ks:CL_Name list) (ps:CL_Name list).
    LENGTH ks = LENGTH ps ==>
    (!(q:CL_Name). MEM q ps ==> psi1 q = psi2 q) ==>
    (!(p:CL_Name).
       MEM p ks ==>
       CL_Level_substFn psi1 ks (MAP CL_Level_param ps) p =
         CL_Level_substFn psi2 ks (MAP CL_Level_param ps) p)
Proof
  ntac 2 gen_tac >> Induct_on `ks` >> Cases_on `ps` >>
  rw [CL_Level_substFn_def, CL_Level_eval_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.projOk_ren  Model_BasisRename.lean:629 *)
Theorem CL_Model_projOk_ren:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env':CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==> CL_Verify_RenEnv env env' ==> CL_ProjOkT env')
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  drule CL_Verify_RenEnv_findTable >> strip_tac >>
  drule CL_Verify_RenEnv_find_nonres >> strip_tac >>
  fs [CL_Model_EnvModel_def, CL_ProjOkT_def] >> rpt strip_tac >>
  first_x_assum (drule_then mp_tac) >>
  rw [CL_TableHead_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.find_ctor_ren  Model_BasisRename.lean:636 *)
Theorem CL_Model_find_ctor_ren:
  !(env:CL_Env) (env':CL_Env).
    CL_Verify_RenEnv env env' ==>
    (!(x:CL_Name) (cvj:CL_ConstantVal) (a:num) (b:num) (TT:CL_Name).
       CL_Env_findQ env x = SOME (CL_ConstantInfo_ctorInfo cvj a b TT) ==>
       (?(cvj':CL_ConstantVal). CL_Env_findQ env' x = SOME (CL_ConstantInfo_ctorInfo cvj' a b TT)))
Proof
  rpt gen_tac >> disch_then (strip_assume_tac o MATCH_MP CL_Verify_RenEnv_find) >>
  rpt strip_tac >> first_x_assum (qspec_then `x` strip_assume_tac) >> gvs [] >>
  metis_tac [CL_Verify_ConstRen_ctor]
QED

(* Lean: ConLeche.Model.recCtors_ren  Model_BasisRename.lean:646 *)
Theorem CL_Model_recCtors_ren:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env':CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==> CL_Verify_RenEnv env env' ==> CL_RecCtorsStored env')
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  drule CL_Verify_RenEnv_find >> strip_tac >>
  fs [CL_Model_EnvModel_def, CL_RecCtorsStored_def] >>
  rpt strip_tac >> qpat_x_assum `!n. _ \/ _` (qspec_then `n` strip_assume_tac) >> gvs [] >>
  qpat_x_assum `CL_Verify_ConstRen _ _` (strip_assume_tac o REWRITE_RULE [CL_Verify_ConstRen_def]) >>
  gvs []
  >- (
    qpat_x_assum `!n cv mI rP isK rules. _` (drule_then (drule_then strip_assume_tac)) >>
    drule_all CL_Model_find_ctor_ren >> metis_tac [])
  >- (
    qpat_assum `CL_Verify_PinCopy c _` (assume_tac o MATCH_MP CL_Verify_PinCopy_kind) >>
    qpat_assum `CL_Verify_PinCopy (CL_ConstantInfo_recInfo _ _ _ _ _) _`
      (assume_tac o REWRITE_RULE [CL_Model_conKind_def] o MATCH_MP CL_Verify_PinCopy_kind) >>
    Cases_on `c` >> fs [CL_Model_conKind_def] >>
    drule_then (assume_tac o CONJUNCT2) CL_Verify_pinnedInfo_wf >>
    qspecl_then [`CL_pinnedInfo (CL_ConstantInfo_name (CL_ConstantInfo_recInfo C n' n0 b l))`,
       `CL_ConstantInfo_recInfo cv mI rP isK rules`,`C`,`n'`,`n0`,`b`,`l`] mp_tac
      CL_Verify_PinCopy_recr >> simp [] >> strip_tac >> gvs [] >>
    qpat_x_assum `!rr. MEM rr rules ==> _` (drule_then strip_assume_tac) >>
    qpat_x_assum `!n cv mI rP isK rules. _` (drule_then (drule_then strip_assume_tac)) >>
    drule_all CL_Model_find_ctor_ren >> metis_tac [])
QED

(* Lean: ConLeche.Model.acvalParams_ren  Model_BasisRename.lean:667 *)
Theorem CL_Model_acvalParams_ren:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env':CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Verify_RenEnv env env' ==>
       (!(n:CL_Name) (ci:CL_ConstantInfo).
          CL_Env_findQ env' n = SOME ci ==>
          (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
             (!(p:CL_Name). MEM p (CL_ConstantInfo_toConstantVal ci).levelParams ==> psi1 p = psi2 p) ==>
             CL_Model_renAcval m env env' n psi1 = CL_Model_renAcval m env env' n psi2)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  drule CL_Verify_RenEnv_find >> strip_tac >>
  rpt strip_tac >> qpat_x_assum `!n. _ \/ _` (qspec_then `n` strip_assume_tac) >> gvs [] >>
  simp [CL_Model_renAcval_def] >>
  fs [CL_Model_EnvModel_def] >>
  qpat_x_assum `!n ci. CL_Env_findQ env n = SOME ci ==> _` (drule_then irule) >>
  simp [CL_Model_renTr_def] >> rpt strip_tac >>
  irule CL_Model_substFn_map_param_agree >> metis_tac [CL_Verify_ConstRen_len]
QED

(* Lean: ConLeche.Model.basisPinned_ren  Model_BasisRename.lean:686 *)
Theorem CL_Model_basisPinned_ren:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (env':CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       CL_Verify_RenEnv env env' ==>
       (!(n:CL_Name) (ci:CL_ConstantInfo).
          CL_Env_findQ env' n = SOME ci ==> MEM n CL_reservedBasisNames ==> CL_Verify_PinLinked env' n ci) ==>
       CL_Verify_BasisPinnedTT env' (CL_Model_renAcval m env env'))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >> strip_tac >>
  drule CL_Verify_RenEnv_find >> strip_tac >>
  fs [CL_Model_EnvModel_def, CL_Verify_BasisPinnedTT_def] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  qpat_x_assum `!n. _ \/ _` (qspec_then `n` strip_assume_tac) >> gvs [] >>
  qpat_x_assum `!n ci. CL_Env_findQ env n = SOME ci ==> MEM n CL_reservedBasisNames ==> _`
    (qspecl_then [`n`,`c`] mp_tac) >> simp [] >> strip_tac >>
  `CL_ConstantInfo_name c = n` by metis_tac [CL_Env_findQ_name] >>
  `LENGTH (CL_ConstantInfo_toConstantVal c').levelParams =
   LENGTH (CL_ConstantInfo_toConstantVal c).levelParams`
    by metis_tac [CL_Verify_ConstRen_len] >>
  qpat_x_assum `CL_Verify_ConstRen _ _` (strip_assume_tac o REWRITE_RULE [CL_Verify_ConstRen_def]) >>
  gvs []
  >- (rw [CL_Model_renAcval_def, CL_Model_renTr_def, CL_Level_substFn_param_self] >> metis_tac [])
  >- (
    rpt strip_tac >> simp [CL_Model_renAcval_def, CL_Model_renTr_def] >>
    qpat_x_assum `!t psi. CL_Verify_pinnedStructT _ _ = SOME t ==> _` irule >>
    qpat_x_assum `CL_Verify_pinnedStructT _ _ = SOME _` (SUBST1_TAC o SYM) >>
    irule CL_Model_pinnedStructT_congr >> simp [CL_Verify_pinVal_def] >> rpt strip_tac >>
    irule CL_Verify_substFn_ren >> fs [CL_Verify_PinCopy_def] >> metis_tac [])
QED

(* Lean: ConLeche.Model.EnvModel.rename  Model_BasisRename.lean:714 *)
Definition CL_Model_EnvModel_rename_def:
  (CL_Model_EnvModel_rename : 'V CL_SetTheory_ops -> CL_Env -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (env':CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term) =
    CL_Model_renAcval m env env'
End

(* Lean: ConLeche.Model.natOpDeps_nonres  Model_BasisRename.lean:735 *)
Theorem CL_Model_natOpDeps_nonres:
  !(c:CL_Name).
    MEM c (CL_natOpNames ++ CL_natDivModNames) ==>
    (!(n:CL_Name). MEM n (CL_natOpDeps c) ==> ~MEM n CL_reservedBasisNames)
Proof
  rw [CL_natOpNames_def, CL_natDivModNames_def, CL_reservedBasisNames_def, MEM] >>
  fs [CL_natOpDeps_def, CL_natPredName_def, CL_natAddName_def, CL_natSubName_def,
      CL_natMulName_def, CL_natPowName_def, CL_natBeqName_def, CL_natBleName_def,
      CL_natDivName_def, CL_natModName_def, CL_natGcdName_def, CL_natLandName_def,
      CL_natLorName_def, CL_natXorName_def, CL_natShiftLeftName_def, CL_natShiftRightName_def,
      CL_eqName_def, CL_eqReflName_def, CL_natName_def, CL_natZeroName_def, CL_natSuccName_def,
      CL_emptyName_def, CL_falseName_def, CL_quotName_def, CL_quotMkName_def, CL_quotLiftName_def,
      CL_quotIndName_def, CL_quotSoundName_def, CL_Str_11]
QED
