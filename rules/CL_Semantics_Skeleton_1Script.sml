Theory CL_Semantics_Skeleton_1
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
  CLT_Verify_Shift CL_EvalLemmas CL_SetTheory_Core_1 CL_Term_Syntax_1 CL_SetTheory_Derive_Empty_1
  CL_SetTheory_Derive_Pair_1 CL_Term_Subst_1 CL_Term_Subst_2 CL_SetTheory_Derive_Sep_1
  CL_Verify_Denote_VClosed_1 CL_SetTheory_Derive_Universe_1 CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2
  CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1
  CL_SetTheory_Derive_Sigma_1 CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_SetModel_TupleTower_1
  CL_SetTheory_Derive_Univ_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1
  CL_Semantics_Interp_1 CL_Semantics_Kit_1 CL_Semantics_WellDenoted_1 CL_Semantics_WellDenoted_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.sound_sort  Semantics_Skeleton.lean:49 *)
Theorem CL_Semantics_sound_sort:
  !L rho u. CL_SetTheory L ==>
    CL_Semantics_WellDenoted L rho (CL_Term_Term_sort u) /\
    L.Mem (CL_Semantics_interp L rho (CL_Term_Term_sort u))
          (CL_Semantics_interp L rho (CL_Term_Term_sort (u + 1)))
Proof
  rpt strip_tac >> simp [CL_Semantics_WellDenoted_sort, CL_Semantics_interp_sort,
                         CL_SetTheory_univ_mem_univ]
QED

(* Lean: ConLeche.Semantics.sound_pi  Semantics_Skeleton.lean:60 *)
Theorem CL_Semantics_sound_pi:
  !L u v rho Aa Ba. CL_SetTheory L ==>
    CL_Semantics_WellDenoted L rho Aa ==>
    (!x. L.Mem x (CL_Semantics_interp L rho Aa) ==>
         CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) Ba) ==>
    L.Mem (CL_Semantics_interp L rho Aa) (CL_SetTheory_univ L u) ==>
    (!x. L.Mem x (CL_Semantics_interp L rho Aa) ==>
         L.Mem (CL_Semantics_interp L (CL_Semantics_cons x rho) Ba)
               (CL_SetTheory_univ L v)) ==>
    CL_Semantics_WellDenoted L rho (CL_Term_Term_pi Aa Ba) /\
    L.Mem (CL_Semantics_interp L rho (CL_Term_Term_pi Aa Ba))
          (CL_Semantics_interp L rho (CL_Term_Term_sort (CL_Term_imax u v)))
Proof
  rpt gen_tac >> rpt disch_tac >> conj_tac
  >- (simp [CL_Semantics_WellDenoted_pi] >> metis_tac [CL_SetTheory_IsTy_of_mem_univ])
  >> simp [CL_Semantics_interp_pi, CL_Semantics_interp_sort, CL_Term_imax_def]
  >> irule CL_SetModel_piV_mem_univ >> simp []
QED

(* Lean: ConLeche.Semantics.sound_lam  Semantics_Skeleton.lean:78 *)
Theorem CL_Semantics_sound_lam:
  !L rho Aa ba Ba. CL_SetTheory L ==>
    CL_Semantics_WellDenoted L rho Aa ==>
    CL_SetTheory_IsTy L (CL_Semantics_interp L rho Aa) ==>
    (!x. L.Mem x (CL_Semantics_interp L rho Aa) ==>
         CL_Semantics_WellDenoted L (CL_Semantics_cons x rho) ba) ==>
    (!x. L.Mem x (CL_Semantics_interp L rho Aa) ==>
         L.Mem (CL_Semantics_interp L (CL_Semantics_cons x rho) ba)
               (CL_Semantics_interp L (CL_Semantics_cons x rho) Ba)) ==>
    (!x. L.Mem x (CL_Semantics_interp L rho Aa) ==>
         CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_cons x rho) Ba)) ==>
    CL_Semantics_WellDenoted L rho (CL_Term_Term_lam Aa ba) /\
    L.Mem (CL_Semantics_interp L rho (CL_Term_Term_lam Aa ba))
          (CL_Semantics_interp L rho (CL_Term_Term_pi Aa Ba))
Proof
  rpt gen_tac >> rpt disch_tac >> conj_tac
  >- simp [CL_Semantics_WellDenoted_lam]
  >> simp [CL_Semantics_interp_lam, CL_Semantics_interp_pi]
  >> irule CL_SetModel_lamV_mem >> simp []
QED

(* Lean: ConLeche.Semantics.sound_app  Semantics_Skeleton.lean:98 *)
Theorem CL_Semantics_sound_app:
  !L rho fa aa Aa Ba. CL_SetTheory L ==>
    CL_Semantics_WellDenoted L rho fa ==>
    CL_Semantics_WellDenoted L rho aa ==>
    L.Mem (CL_Semantics_interp L rho fa)
          (CL_Semantics_interp L rho (CL_Term_Term_pi Aa Ba)) ==>
    L.Mem (CL_Semantics_interp L rho aa) (CL_Semantics_interp L rho Aa) ==>
    CL_SetTheory_IsTy L (CL_Semantics_interp L rho Aa) ==>
    CL_Semantics_WellDenoted L rho (CL_Term_Term_app fa aa) /\
    L.Mem (CL_Semantics_interp L rho (CL_Term_Term_app fa aa))
          (CL_Semantics_interp L rho (CL_Term_Term_inst Ba aa 0))
Proof
  rpt gen_tac >> rpt disch_tac >> conj_tac
  >- (irule CL_Semantics_WellDenoted_app_of >> metis_tac [])
  >> qpat_x_assum `L.Mem _ (CL_Semantics_interp L rho (CL_Term_Term_pi _ _))` mp_tac
  >> simp [CL_Semantics_interp_pi, CL_Semantics_interp_app, CL_Semantics_interp_inst0]
  >> disch_tac
  >> first_assum (fn hL =>
     first_assum (fn hf =>
     first_assum (fn ha => ACCEPT_TAC (BETA_RULE (MATCH_MP
       (MATCH_MP (MATCH_MP CL_SetModel_app_mem_piV hL) hf) ha)))))
QED
