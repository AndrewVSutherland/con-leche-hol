Theory CL3_Verify_Cached_KnotCongr_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_CoreC CLT3_Cached_StateC CLT3_Kernel_Env
  CLT3_Kernel_FEnv CLT_Kernel_Env CLT_Kernel_Expr CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CLT3_Kernel_Error CLT_Kernel_Name CLT_Kernel_CoreDefs CLT3_Kernel_CoreDefs CLT_Kernel_ExprOps
  CLT3_Cached_ExprOpsC CLT_Kernel_PropRead CLT_Kernel_Basis_Names CLT3_Kernel_Core CLT3_Kernel_PropRead
  CL3_Kernel_FEnv_1 CL3_Verify_Cached_KnotCongr_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem fenv_natLit_of_find_eq[local]:
  !fe1 fe2. CL_FEnv_ok fe1 /\ CL_FEnv_ok fe2 /\
            CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==> fe1.natLit = fe2.natLit
Proof
  `!fe. CL_FEnv_findQ fe = CL_findIn fe.idx fe.base fe.ovl`
    by simp [FUN_EQ_THM, CL_FEnv_findQ_def] >>
  fs [CL_FEnv_ok_def] >> metis_tac []
QED

(* Lean: ConLeche.Cached.litToCtorIfNatI_congr  Verify_Cached_KnotCongr.lean:168 *)
Theorem CL_Cached_litToCtorIfNatI_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_Cached_litToCtorIfNatI fe1 = CL_Cached_litToCtorIfNatI fe2)
Proof
  rpt strip_tac >>
  `fe1.natLit = fe2.natLit` by metis_tac [fenv_natLit_of_find_eq] >>
  rw [FUN_EQ_THM] >> Cases_on `x` >>
  TRY (rename1 `CL_Expr_lit l` >> Cases_on `l`) >>
  asm_simp_tac std_ss [CL_Cached_litToCtorIfNatI_def]
QED

(* Lean: ConLeche.Cached.projCertAtF_congr  Verify_Cached_KnotCongr.lean:173 *)
Theorem CL_Cached_projCertAtF_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_Cached_projCertAtF fe1 = CL_Cached_projCertAtF fe2)
Proof
  rpt strip_tac >>
  asm_simp_tac std_ss [FUN_EQ_THM, CL_Cached_projCertAtF_def, CL_Cached_projCertF_def]
QED

(* Lean: ConLeche.Cached.etaCtorPartialC_congr  Verify_Cached_KnotCongr.lean:179 *)
Theorem CL_Cached_etaCtorPartialC_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
       CL_Cached_etaCtorPartialC fe1 = CL_Cached_etaCtorPartialC fe2)
Proof
  rpt strip_tac >>
  asm_simp_tac std_ss [FUN_EQ_THM, CL_Cached_etaCtorPartialC_def]
QED

(* Lean: ConLeche.Cached.unitLikeShapeF_congr  Verify_Cached_KnotCongr.lean:185 *)
Theorem CL_Cached_unitLikeShapeF_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
       CL_Cached_unitLikeShapeF fe1 = CL_Cached_unitLikeShapeF fe2)
Proof
  rpt strip_tac >>
  asm_simp_tac std_ss [FUN_EQ_THM, CL_Cached_unitLikeShapeF_def]
QED

(* Lean: ConLeche.Cached.ctorViewC_congr  Verify_Cached_KnotCongr.lean:191 *)
Theorem CL_Cached_ctorViewC_congr:
  !(fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
       CL_Cached_ctorViewC fe1 = CL_Cached_ctorViewC fe2)
Proof
  rpt strip_tac >>
  asm_simp_tac std_ss [FUN_EQ_THM, CL_Cached_ctorViewC_def]
QED

(* Lean: ConLeche.Cached.SlotsEq  Verify_Cached_KnotCongr.lean:196 *)
Definition CL_Cached_SlotsEq_def:
  (CL_Cached_SlotsEq : CL_CheckMode -> CL_FEnv -> CL_FEnv -> num -> bool) (mode:CL_CheckMode) (fe1:CL_FEnv)
    (fe2:CL_FEnv)
    (lv:num) <=>
    (!(eager:bool). CL_Cached_whnfCoreI mode fe1 eager lv = CL_Cached_whnfCoreI mode fe2 eager lv) /\
    (!(eager:bool). CL_Cached_whnfI mode fe1 eager lv = CL_Cached_whnfI mode fe2 eager lv) /\
    (!(eager:bool). CL_Cached_inferI mode fe1 eager lv = CL_Cached_inferI mode fe2 eager lv) /\
    (!(eager:bool). CL_Cached_defeqI mode fe1 eager lv = CL_Cached_defeqI mode fe2 eager lv) /\
    (!(eager:bool). CL_Cached_defeqEI mode fe1 eager lv = CL_Cached_defeqEI mode fe2 eager lv)
End

(* Lean: ConLeche.Cached.reduceNatI_congr  Verify_Cached_KnotCongr.lean:209 *)
Theorem CL_Cached_reduceNatI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_reduceNatI mode fe1 eager lv = CL_Cached_reduceNatI mode fe2 eager lv))
Proof
  REWRITE_TAC [CL_Cached_SlotsEq_def] >> rpt strip_tac >>
  `fe1.natLit = fe2.natLit` by metis_tac [fenv_natLit_of_find_eq] >>
  REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
  ONCE_REWRITE_TAC [CL_Cached_reduceNatI_def] >> asm_simp_tac std_ss []
QED

(* Lean: ConLeche.Cached.iotaCertsFullIAux_congr  Verify_Cached_KnotCongr.lean:215 *)
Theorem CL_Cached_iotaCertsFullIAux_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          (!(depth:num) (args:CL_Expr list) (ty:CL_Expr) (acc:CL_Expr list).
             CL_Cached_iotaCertsFullIAux mode fe1 eager lv depth ty acc args =
               CL_Cached_iotaCertsFullIAux mode fe2 eager lv depth ty acc args)))
Proof
  REWRITE_TAC [CL_Cached_SlotsEq_def] >> rpt strip_tac >>
  qid_spec_tac `acc` >> qid_spec_tac `ty` >> Induct_on `args`
  >- (rpt gen_tac >> ONCE_REWRITE_TAC [CL_Cached_iotaCertsFullIAux_def] >> simp []) >>
  gen_tac >>
  `!ty. CL_Cached_iotaCertsFullIAux mode fe1 eager lv depth ty [] (h::args) =
        CL_Cached_iotaCertsFullIAux mode fe2 eager lv depth ty [] (h::args)` by
    (gen_tac >> Cases_on `ty` >>
     ONCE_REWRITE_TAC [CL_Cached_iotaCertsFullIAux_def] >> asm_simp_tac (srw_ss ()) []) >>
  rpt gen_tac >> Cases_on `ty` >> Cases_on `acc` >>
  ONCE_REWRITE_TAC [CL_Cached_iotaCertsFullIAux_def] >> asm_simp_tac (srw_ss ()) []
QED

(* Lean: ConLeche.Cached.iotaCertsFullI_congr  Verify_Cached_KnotCongr.lean:235 *)
Theorem CL_Cached_iotaCertsFullI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_iotaCertsFullI mode fe1 eager lv = CL_Cached_iotaCertsFullI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
  ONCE_REWRITE_TAC [CL_Cached_iotaCertsFullI_def] >>
  metis_tac [CL_Cached_iotaCertsFullIAux_congr]
QED

(* Lean: ConLeche.Cached.defEqListI_congr  Verify_Cached_KnotCongr.lean:241 *)
Theorem CL_Cached_defEqListI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_defEqListI mode fe1 eager lv = CL_Cached_defEqListI mode fe2 eager lv))
Proof
  REWRITE_TAC [CL_Cached_SlotsEq_def] >> rpt strip_tac >>
  MAP_EVERY (fn q => ONCE_REWRITE_TAC [FUN_EQ_THM] >> qx_gen_tac q)
    [`depth`, `ass`, `bs`] >>
  qid_spec_tac `bs` >> Induct_on `ass` >> rpt gen_tac >> Cases_on `bs` >>
  ONCE_REWRITE_TAC [CL_Cached_defEqListI_def] >> asm_simp_tac (srw_ss ()) []
QED

(* Lean: ConLeche.Cached.iotaIndexOkI_congr  Verify_Cached_KnotCongr.lean:251 *)
Theorem CL_Cached_iotaIndexOkI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_iotaIndexOkI mode fe1 eager lv = CL_Cached_iotaIndexOkI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  `CL_Cached_defEqListI mode fe1 eager lv = CL_Cached_defEqListI mode fe2 eager lv`
    by metis_tac [CL_Cached_defEqListI_congr] >>
  REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
  ONCE_REWRITE_TAC [CL_Cached_iotaIndexOkI_def] >> asm_simp_tac std_ss []
QED

(* Lean: ConLeche.Cached.defeqSpineI_congr  Verify_Cached_KnotCongr.lean:257 *)
Theorem CL_Cached_defeqSpineI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_defeqSpineI mode fe1 eager lv = CL_Cached_defeqSpineI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  `CL_Cached_defEqListI mode fe1 eager lv = CL_Cached_defEqListI mode fe2 eager lv`
    by metis_tac [CL_Cached_defEqListI_congr] >>
  REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
  ONCE_REWRITE_TAC [CL_Cached_defeqSpineI_def] >> asm_simp_tac std_ss []
QED

(* Lean: ConLeche.Cached.proofIrrelI_congr  Verify_Cached_KnotCongr.lean:263 *)
Theorem CL_Cached_proofIrrelI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_proofIrrelI mode fe1 eager lv = CL_Cached_proofIrrelI mode fe2 eager lv))
Proof
  REWRITE_TAC [CL_Cached_SlotsEq_def] >> rpt strip_tac >>
  REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
  ONCE_REWRITE_TAC [CL_Cached_proofIrrelI_def] >> asm_simp_tac std_ss []
QED

(* Lean: ConLeche.Cached.propIrrelI_congr  Verify_Cached_KnotCongr.lean:269 *)
Theorem CL_Cached_propIrrelI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_propIrrelI mode fe1 eager lv = CL_Cached_propIrrelI mode fe2 eager lv))
Proof
  REWRITE_TAC [CL_Cached_SlotsEq_def] >> rpt strip_tac >>
  REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
  ONCE_REWRITE_TAC [CL_Cached_propIrrelI_def] >> asm_simp_tac std_ss []
QED

(* Lean: ConLeche.Cached.structEtaCertWithI_congr  Verify_Cached_KnotCongr.lean:275 *)
Theorem CL_Cached_structEtaCertWithI_congr:
  !(mode:CL_CheckMode) (eager:bool) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(fe2:CL_FEnv).
       CL_FEnv_ok fe2 ==>
       (!(lv:num).
          CL_FEnv_findQ fe1 = CL_FEnv_findQ fe2 ==>
          CL_FEnv_findTableQ fe1 = CL_FEnv_findTableQ fe2 ==>
          CL_Cached_SlotsEq mode fe1 fe2 lv ==>
          CL_Cached_structEtaCertWithI mode fe1 eager lv = CL_Cached_structEtaCertWithI mode fe2 eager lv))
Proof
  rpt strip_tac >>
  `CL_Cached_defEqListI mode fe1 eager lv = CL_Cached_defEqListI mode fe2 eager lv`
    by metis_tac [CL_Cached_defEqListI_congr] >>
  REWRITE_TAC [FUN_EQ_THM] >> rpt gen_tac >>
  ONCE_REWRITE_TAC [CL_Cached_structEtaCertWithI_def] >> asm_simp_tac std_ss []
QED
