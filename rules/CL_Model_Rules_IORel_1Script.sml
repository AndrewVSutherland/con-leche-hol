Theory CL_Model_Rules_IORel_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Kernel_Basis CLT_Kernel_Basis_And CLT_Kernel_Basis_Builder CLT_Kernel_Basis_Empty CLT_Kernel_Basis_Eq
  CLT_Kernel_Basis_False CLT_Kernel_Basis_Names CLT_Kernel_Basis_Nat CLT_Kernel_Basis_Quot CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Inductives_IotaEq CLT_Kernel_Level
  CLT_Kernel_MixHash CLT_Kernel_Name CLT_Kernel_NatHash CLT_Kernel_PropRead CLT_Kernel_PropWhen
  CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Model_Env_Laws CLT_Model_Rules_IORel CLT_Model_Rules_Inputs
  CLT_Model_Rules_Motive CLT_Prelude CLT_Rules_Rel CLT_Semantics_Interp CLT_Semantics_Sat
  CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted CLT_SetModel_Ops CLT_SetModel_Tower
  CLT_SetModel_TupleTower CLT_SetModel_Value CLT_SetTheory_Basic CLT_SetTheory_Core CLT_SetTheory_Derive_Choice
  CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpFam
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Natrec CLT_SetTheory_Derive_Omega
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Quot CLT_SetTheory_Derive_Sep
  CLT_SetTheory_Derive_Sigma CLT_SetTheory_Derive_Tg CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Univ
  CLT_Term_Const CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Denote_Lemmas
  CLT_Verify_Denote_OpenVars CLT_Verify_Denote_Pinned CLT_Verify_Denote_VClosed CLT_Verify_EnvPreds
  CLT_Verify_EnvWF CLT_Verify_Inductives_NestedRead CLT_Verify_InferLeaves CLT_Verify_Level CLT_Verify_ProjTele
  CLT_Verify_Shift CL_EvalLemmas CL_Kernel_Name_1 CL_SetTheory_Core_1 CL_Term_Syntax_1 CL_Kernel_Expr_1
  CL_Kernel_Expr_2 CL_Kernel_PropWhen_1 CL_SetTheory_Derive_Empty_1 CL_SetTheory_Derive_Pair_1 CL_Term_Subst_1
  CL_Term_Subst_2 CL_Kernel_ExprOps_1 CL_SetTheory_Derive_Sep_1 CL_Verify_Denote_VClosed_1
  CL_SetTheory_Derive_Universe_1 CL_Verify_Level_1 CL_Verify_Level_2 CL_Verify_Shift_1 CL_Verify_Shift_2
  CL_Kernel_CoreDefs_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CL_Verify_Subst_1 CL_Verify_Subst_2
  CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1 CL_Verify_Denote_1
  CL_Verify_EnvWF_1 CL_Rules_Rigid_1 CL_SetTheory_Derive_Sigma_1 CL_SetTheory_Derive_TypeU_1
  CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1 CL_Verify_Denote_Depth_2 CL_Verify_Denote_Depth_3
  CL_Verify_EnvPreds_1 CL_SetModel_TupleTower_1 CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Inst_1
  CL_Verify_Denote_Inst_2 CL_Verify_Denote_Inst_3 CL_Verify_Denote_Pinned_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2
  CL_SetModel_Ops_3 CL_SetTheory_Basic_1 CL_Semantics_Interp_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1
  CL_Semantics_WellDenoted_1 CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Model_WellDenotedTransport_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.IOHered_forallE  Model_Rules_IORel.lean:89 *)
Theorem CL_Model_Rules_IOHered_forallE:
  !L env m phi d ty body rho v.
    CL_SetTheory L /\ CL_Model_EnvModel L env m ==>
    (CL_Model_Rules_IOHered L env m phi d (CL_Expr_forallE ty body) rho v <=>
     ?tya.
       CL_Verify_denote m env phi d ty = SOME tya /\
       CL_Model_WellDenotedTy L rho tya /\
       (?FF. v = CL_SetTheory_graph L FF (CL_Semantics_interp L rho tya)) /\
       (?x. L.Mem x (CL_Semantics_interp L rho tya) /\
            CL_SetTheory_app L v x <> CL_SetTheory_pt L) /\
       (!x. L.Mem x (CL_Semantics_interp L rho tya) ==>
            CL_Model_Rules_IORel L env m phi (d + 1)
              (CL_Expr_instantiate1 body (CL_Expr_fvar d ty) 0)
              (CL_Semantics_cons x rho) (CL_SetTheory_app L v x)))
Proof
  simp [Once CL_Model_Rules_IOHered_def, CL_Model_Rules_IORel_def]
QED

(* Lean: ConLeche.Model.Rules.IOHered.forallE  Model_Rules_IORel.lean:100 *)
Theorem CL_Model_Rules_IOHered__forallE:
  !L env m phi d TT rho v.
    CL_SetTheory L /\ CL_Model_EnvModel L env m ==>
    CL_Model_Rules_IOHered L env m phi d TT rho v ==>
    ?ty body. TT = CL_Expr_forallE ty body
Proof
  rpt gen_tac >> Cases_on `TT` >> simp [Once CL_Model_Rules_IOHered_def]
QED

(* Lean: ConLeche.Model.Rules.IOMem.of_reading  Model_Rules_IORel.lean:108 *)
Theorem CL_Model_Rules_IOMem_of_reading:
  !L env m phi d TT ta rho v.
    CL_SetTheory L /\ CL_Model_EnvModel L env m ==>
    CL_Verify_denote m env phi d TT = SOME ta ==>
    CL_Model_Rules_IOMem L env m phi d TT rho v ==>
    CL_Model_WellDenotedTy L rho ta /\ L.Mem v (CL_Semantics_interp L rho ta)
Proof
  rw [CL_Model_Rules_IOMem_def] >> gvs []
QED

(* Lean: ConLeche.Model.Rules.IORelN.of_mem  Model_Rules_IORel.lean:116 *)
Theorem CL_Model_Rules_IORelN_of_mem:
  !L env m phi d e TT ta rho v.
    CL_SetTheory L /\ CL_Model_EnvModel L env m ==>
    CL_Verify_denote m env phi d TT = SOME ta ==>
    CL_Model_WellDenotedTy L rho ta ==>
    L.Mem v (CL_Semantics_interp L rho ta) ==>
    CL_Model_Rules_IORelN L env m phi d e TT rho v
Proof
  rw [CL_Model_Rules_IORelN_def, CL_Model_Rules_IORel_def] >>
  `CL_Model_Rules_IOMem L env m phi d TT rho v` by
    (rw [CL_Model_Rules_IOMem_def] >> qexists_tac `ta` >> simp []) >> simp []
QED

(* Lean: ConLeche.Model.Rules.IORelN.pt  Model_Rules_IORel.lean:122 *)
Theorem CL_Model_Rules_IORelN_pt:
  !L env m phi d e TT rho.
    CL_SetTheory L /\ CL_Model_EnvModel L env m ==>
    CL_Model_Rules_IORelN L env m phi d e TT rho (CL_SetTheory_pt L)
Proof
  simp [CL_Model_Rules_IORelN_def, CL_Model_Rules_IORel_def]
QED

(* Lean: ConLeche.Model.Rules.IORel.of_not_forallE  Model_Rules_IORel.lean:127 *)
Theorem CL_Model_Rules_IORel_of_not_forallE:
  !L env m phi d TT rho v.
    CL_SetTheory L /\ CL_Model_EnvModel L env m ==>
    CL_Model_Rules_IORel L env m phi d TT rho v ==>
    (!ty body. TT <> CL_Expr_forallE ty body) ==>
    v = CL_SetTheory_pt L \/ CL_Model_Rules_IOMem L env m phi d TT rho v
Proof
  rw [CL_Model_Rules_IORel_def] >> metis_tac [CL_Model_Rules_IOHered__forallE]
QED

(* Lean: ConLeche.Model.Rules.IORel.mem_of_red  Model_Rules_IORel.lean:137 *)
Theorem CL_Model_Rules_IORel_mem_of_red:
  !L env m phi d TT TT' rho v.
    CL_SetTheory L /\ CL_Model_EnvModel L env m ==>
    CL_Model_Rules_IORel L env m phi d TT rho v ==>
    v <> CL_SetTheory_pt L ==>
    CL_Rules_Red env d TT TT' ==>
    (!ty body. TT' <> CL_Expr_forallE ty body) ==>
    CL_Model_Rules_IOMem L env m phi d TT rho v
Proof
  rpt strip_tac >>
  `!ty body. TT <> CL_Expr_forallE ty body` by
    (rpt strip_tac >> gvs [] >>
     drule CL_Rules_Red_rigid >> simp [CL_Rules_IsRigid_def] >>
     metis_tac []) >>
  metis_tac [CL_Model_Rules_IORel_of_not_forallE]
QED

(* Lean: ConLeche.Model.Rules.not_forallE_of_getAppFn  Model_Rules_IORel.lean:152 *)
Theorem CL_Model_Rules_not_forallE_of_getAppFn:
  !TT c us.
    CL_Expr_getAppFn TT = CL_Expr_const c us ==>
    !ty body. TT <> CL_Expr_forallE ty body
Proof
  rpt strip_tac >> gvs [CL_Expr_getAppFn_def]
QED

Theorem io_denote_subst:
  !L env m phi p a x e D ta.
    CL_SetTheory L /\ CL_Model_EnvModel L env m /\
    CL_Expr_WScoped p a /\ CL_Expr_looseBVarsBounded 0 a /\
    CL_Verify_denote m env phi p a = SOME x /\ p <= D /\
    CL_Expr_fvarsBelow (D + 1) e /\
    CL_Verify_denote m env phi (D + 1) e = SOME ta ==>
    CL_Verify_denote m env phi D (CL_Expr_substFvarAt p a e) =
    SOME (CL_Term_Term_inst ta x (D - p))
Proof
  rpt strip_tac >>
  `!n psi k. CL_Term_Term_liftN 1 (m n psi) k = m n psi` by
    metis_tac [CL_Model_EnvModel_acval_closed] >>
  `!n psi y k. CL_Term_Term_inst (m n psi) y k = m n psi` by
    metis_tac [CL_Model_acval_inst_self] >>
  imp_res_tac CL_Verify_denote_substFvarAt >> fs []
QED

Theorem io_WellDenotedTy_inst:
  !L ta x k rho. CL_SetTheory L ==>
    CL_Semantics_WellDenoted L (CL_Semantics_shiftE k 0 rho) x ==>
    (CL_Model_WellDenotedTy L rho (CL_Term_Term_inst ta x k) <=>
     CL_Model_WellDenotedTy L
       (CL_Semantics_instE k
         (CL_Semantics_interp L (CL_Semantics_shiftE k 0 rho) x) rho) ta)
Proof
  simp [CL_Model_WellDenotedTy_def, CL_Semantics_WellDenoted_inst,
        CL_Semantics_interp_inst]
QED

(* Lean: ConLeche.Model.Rules.IOMem_substFvarAt  Model_Rules_IORel.lean:159 *)
Theorem CL_Model_Rules_IOMem_substFvarAt:
  !L env m phi p a x.
    CL_SetTheory L /\ CL_Model_EnvModel L env m ==>
    CL_Expr_WScoped p a ==>
    CL_Expr_looseBVarsBounded 0 a ==>
    CL_Verify_denote m env phi p a = SOME x ==>
    !e D rho v.
      p <= D ==>
      CL_Expr_fvarsBelow (D + 1) e ==>
      CL_Semantics_WellDenoted L (CL_Semantics_shiftE (D - p) 0 rho) x ==>
      CL_Model_Rules_IOMem L env m phi (D + 1) e
        (CL_Semantics_instE (D - p)
          (CL_Semantics_interp L (CL_Semantics_shiftE (D - p) 0 rho) x) rho) v ==>
      CL_Model_Rules_IOMem L env m phi D (CL_Expr_substFvarAt p a e) rho v
Proof
  rw [CL_Model_Rules_IOMem_def] >>
  qexists_tac `CL_Term_Term_inst ta x (D - p)` >>
  simp [io_WellDenotedTy_inst, CL_Semantics_interp_inst] >> metis_tac [io_denote_subst]
QED

(* Lean: ConLeche.Model.Rules.IORel_substFvarAt  Model_Rules_IORel.lean:181 *)
Theorem CL_Model_Rules_IORel_substFvarAt:
  !L env m phi p a x.
    CL_SetTheory L /\ CL_Model_EnvModel L env m ==>
    CL_Expr_WScoped p a ==>
    CL_Expr_looseBVarsBounded 0 a ==>
    CL_Verify_denote m env phi p a = SOME x ==>
    !e D rho v.
      p <= D ==>
      CL_Expr_fvarsBelow (D + 1) e ==>
      CL_Semantics_WellDenoted L (CL_Semantics_shiftE (D - p) 0 rho) x ==>
      CL_Model_Rules_IORel L env m phi (D + 1) e
        (CL_Semantics_instE (D - p)
          (CL_Semantics_interp L (CL_Semantics_shiftE (D - p) 0 rho) x) rho) v ==>
      CL_Model_Rules_IORel L env m phi D (CL_Expr_substFvarAt p a e) rho v
Proof
  rpt gen_tac >> strip_tac >> disch_tac >> disch_tac >> disch_tac >>
  measureInduct_on `CL_Expr_sizeB e` >> rpt strip_tac >>
  qpat_x_assum `CL_Model_Rules_IORel _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_Rules_IORel_def]) >>
  PURE_REWRITE_TAC [CL_Model_Rules_IORel_def]
  >- simp []
  >- metis_tac [CL_Model_Rules_IOMem_substFvarAt] >>
  DISJ2_TAC >> DISJ2_TAC >>
  `?ty body. e = CL_Expr_forallE ty body` by
    metis_tac [CL_Model_Rules_IOHered__forallE] >>
  gvs [CL_Expr_fvarsBelow_def, CL_Expr_substFvarAt_def] >>
  qpat_x_assum `CL_Model_Rules_IOHered _ _ _ _ _ _ _ _` mp_tac >>
  simp [CL_Model_Rules_IOHered_forallE] >> strip_tac >>
  qexists_tac `CL_Term_Term_inst tya x (D - p)` >>
  conj_tac >- metis_tac [io_denote_subst] >>
  conj_tac >- simp [io_WellDenotedTy_inst] >>
  conj_tac >- (qexists_tac `FF` >> simp [CL_Semantics_interp_inst]) >>
  conj_tac >- (qexists_tac `x'` >> simp [CL_Semantics_interp_inst]) >>
  qpat_x_assum `v = CL_SetTheory_graph _ _ _` (K ALL_TAC) >>
  simp [CL_Semantics_interp_inst] >> qx_gen_tac `y` >> disch_tac >>
  `CL_Expr_sizeB (CL_Expr_instantiate1 body (CL_Expr_fvar (D + 1) ty) 0) <
   CL_Expr_sizeB (CL_Expr_forallE ty body)` by
    simp [CLT_sizeB_instantiate1, CL_Expr_sizeB_def] >>
  qpat_x_assum `!q. CL_Expr_sizeB q < _ ==> _`
    (qspec_then `CL_Expr_instantiate1 body (CL_Expr_fvar (D + 1) ty) 0` mp_tac) >>
  impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
  disch_then (qspecl_then [`D + 1`, `CL_Semantics_cons y rho`, `CL_SetTheory_app L v y`] mp_tac) >>
  `p <= D + 1 /\ D + 1 - p = D - p + 1` by decide_tac >>
  `CL_Expr_fvarsBelow (D + 1 + 1)
     (CL_Expr_instantiate1 body (CL_Expr_fvar (D + 1) ty) 0)` by
    metis_tac [CL_Expr_fvarsBelow_instantiate1] >>
  `CL_Expr_substFvarAt p a (CL_Expr_instantiate1 body (CL_Expr_fvar (D + 1) ty) 0) =
   CL_Expr_instantiate1 (CL_Expr_substFvarAt p a body)
     (CL_Expr_fvar D (CL_Expr_substFvarAt p a ty)) 0` by
    metis_tac [CL_Expr_substFvarAt_instantiate1] >>
  qpat_x_assum `D + 1 - p = D - p + 1` (fn ar =>
    qpat_x_assum `CL_Expr_substFvarAt _ _ (CL_Expr_instantiate1 _ _ _) = _`
      (fn sub => PURE_REWRITE_TAC [ar, sub, CL_Semantics_shiftE_succ_cons,
                                   GSYM CL_Semantics_cons_instE])) >>
  disch_then irule >> rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC) >>
  simp [] >> metis_tac []
QED
