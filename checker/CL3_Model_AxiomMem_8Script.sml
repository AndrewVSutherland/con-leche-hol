Theory CL3_Model_AxiomMem_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_StdAxioms CLT_SetTheory_Derive_Pt CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT_SetModel_Value CL_SetModel_Ops_1
  CL_SetTheory_Basic_1 CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_SetTheory_Derive_Empty CLT_SetModel_Ops
  CLT_Verify_EnvPreds CL_SetTheory_Derive_Empty_1 CL_SetTheory_Derive_Univ_1 CL3_SetTheory_Basic_1
  CL3_SetModel_Value_1 CL3_SetModel_Value_2 CL3_SetModel_Value_3 CL3_SetModel_Value_4
  CL3_SetTheory_Derive_Univ_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_AxiomMem_1 CL3_Model_AxiomMem_2 CL3_Model_AxiomMem_3 CL3_Model_AxiomMem_4
  CL3_Model_AxiomMem_5 CL3_Model_AxiomMem_6 CL3_Model_AxiomMem_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.dneg_eq_nonempty  Model_AxiomMem.lean:547 *)
Theorem CL_Model_dneg_eq_nonempty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (isK:bool) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(cvN:CL_ConstantVal) (capsN:CL_IndCaps) (cvNi:CL_ConstantVal) (cvNr:CL_ConstantVal) (Ti:CL_Name) (mI:num) (rP:num) (rulesN:CL_RecRule list).
          CL_Env_findQ env CL_nonemptyName = SOME (CL_ConstantInfo_indInfo cvN capsN) ==>
          cvN.levelParams = (CL_ConstantInfo_toConstantVal CL_nonemptyA).levelParams ==>
          cvN.type = (CL_ConstantInfo_toConstantVal CL_nonemptyA).type ==>
          CL_Env_findQ env CL_nonemptyIntroName = SOME (CL_ConstantInfo_ctorInfo cvNi 1 1 Ti) ==>
          cvNi.levelParams = (CL_ConstantInfo_toConstantVal CL_nonemptyIntroA).levelParams ==>
          cvNi.type = (CL_ConstantInfo_toConstantVal CL_nonemptyIntroA).type ==>
          CL_Env_findQ env CL_nonemptyRecName = SOME (CL_ConstantInfo_recInfo cvNr mI rP isK rulesN) ==>
          cvNr.type = (CL_ConstantInfo_toConstantVal CL_nonemptyRecA).type ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V) (A:'V).
             L.Mem A (CL_SetTheory_univ L (psi CL_uN)) ==>
             CL_SetModel_dnegSpace L A =
               CL_SetTheory_app L (CL_Semantics_interp L rho (FST mp CL_nonemptyName psi)) A)))
Proof
  rpt strip_tac >>
  `L.Mem (CL_SetTheory_app L (CL_Semantics_interp L rho (FST mp CL_nonemptyName psi)) A)
      (CL_SetTheory_univ L 0)` by metis_tac [CL_Model_nonemptyVal_app_mem] >>
  `L.Mem (CL_SetModel_dnegSpace L A) (CL_SetTheory_univ L 0)`
    by simp [CL_SetTheory_univ_zero, CL_SetModel_dnegSpace_def,
             CL_SetModel_piR_zero_mem_univZero] >>
  sg `L.Mem (CL_SetTheory_pt L) (CL_SetModel_dnegSpace L A) ==>
      L.Mem (CL_SetTheory_pt L)
        (CL_SetTheory_app L (CL_Semantics_interp L rho (FST mp CL_nonemptyName psi)) A)`
  >- (strip_tac >>
      `?x. L.Mem x A` by metis_tac [CL_SetModel_exists_mem_of_dneg] >>
      `L.Mem (CL_SetTheory_app L
                (CL_SetTheory_app L (CL_Semantics_interp L rho (FST mp CL_nonemptyIntroName psi)) A) x)
             (CL_SetTheory_app L (CL_Semantics_interp L rho (FST mp CL_nonemptyName psi)) A)`
        by metis_tac [CL_Model_nonemptyIntroVal_app2_memP] >>
      metis_tac [CL_SetTheory_mem_univ_zero]) >>
  sg `L.Mem (CL_SetTheory_pt L)
        (CL_SetTheory_app L (CL_Semantics_interp L rho (FST mp CL_nonemptyName psi)) A) ==>
      L.Mem (CL_SetTheory_pt L) (CL_SetModel_dnegSpace L A)`
  >- (strip_tac >>
      `?x. L.Mem x A` by metis_tac [CL_Model_nonemptyVal_forces] >>
      simp [CL_SetModel_dnegSpace_def] >>
      irule CL_SetModel_pt_mem_piR_zero >> simp [] >> rpt strip_tac >>
      rename1 `L.Mem g (CL_SetModel_piR L 0 A _)` >>
      qspecl_then [`L`, `0`, `A`, `g`, `x`, `\y. CL_SetTheory_empty L`] mp_tac
        CL_SetModel_app_mem_piR >>
      simp [GSYM CL_SetTheory_univ_zero, CL_SetTheory_empty_mem_univ,
            CL_SetTheory_not_mem_empty]) >>
  metis_tac [CL_SetTheory_prop_ext]
QED
