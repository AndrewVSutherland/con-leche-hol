Theory CL_Model_Rules_InferSoundKit_2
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
  CL_Kernel_Expr_2 CL_Kernel_PropWhen_1 CL_Semantics_Tower_TowerKit_1 CL_SetTheory_Derive_Empty_1
  CL_SetTheory_Derive_Pair_1 CL_Term_Subst_1 CL_Term_Subst_2 CL_Kernel_ExprOps_1 CL_SetTheory_Derive_Sep_1
  CL_Verify_Denote_VClosed_1 CL_SetTheory_Derive_Universe_1 CL_Verify_InstLevels_1 CL_Verify_InstList_1
  CL_Verify_Level_1 CL_Verify_Level_2 CL_Verify_Shift_1 CL_Verify_Shift_2 CL_Kernel_CoreDefs_1
  CL_SetTheory_Derive_Pt_1 CL_SetTheory_Derive_Pt_2 CL_Verify_Abstract_1 CL_Verify_Leaves_1 CL_Verify_Subst_1
  CL_Verify_Subst_2 CL_SetTheory_Derive_Graphs_1 CL_SetTheory_Derive_Graphs_2 CL_SetTheory_Derive_Tg_1
  CL_Verify_Denote_1 CL_Verify_Denote_OpenVars_1 CL_Verify_Denote_StrLit_1 CL_Verify_EnvWF_1
  CL_Verify_InstSpine_1 CL_Verify_StrLitExpr_1 CL_Rules_Rigid_1 CL_SetTheory_Derive_Sigma_1
  CL_SetTheory_Derive_TypeU_1 CL_SetTheory_Derive_TypeU_2 CL_Verify_Denote_Depth_1 CL_Verify_Denote_Depth_2
  CL_Verify_Denote_Depth_3 CL_Verify_Denote_Lemmas_1 CL_Verify_Denote_Lemmas_2 CL_Verify_Denote_OpenRevDenote_1
  CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2 CL_Verify_Denote_Shift_3 CL_Verify_EnvGuards_1
  CL_Verify_EnvGuards_2 CL_Verify_EnvPreds_1 CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2
  CL_SetModel_TupleTower_1 CL_SetTheory_Derive_Univ_1 CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1
  CL_Verify_Denote_Inst_2 CL_Verify_Denote_Inst_3 CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1
  CL_Verify_InferLeaves_2 CL_Verify_ProjTele_1 CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3
  CL_SetTheory_Basic_1 CL_Semantics_Interp_1 CL_Semantics_BasisOk_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1
  CL_Semantics_WellDenoted_1 CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Semantics_LitStep_1
  CL_Model_Reading_Levels_1 CL_Model_Reading_Levels_2 CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1
  CL_Model_CtxOkKit_1 CL_Model_CtxOkKit_2 CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1
  CL_Model_Rules_RedSoundKit_1 CL_Model_Rules_RedSoundKit_2 CL_Model_Rules_RedSoundKit_3
  CL_Model_Rules_RedSoundKit_4 CL_Model_Rules_InferSoundKit_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem charList_cons_indices[local]:
  CL_Semantics_cons x rho 1 = rho 0 /\
  CL_Semantics_cons x rho 2 = rho 1
Proof
  REWRITE_TAC [TWO, ONE, CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Model.Rules.charList_facts  Model_Rules_InferSoundKit.lean:96 *)
Theorem CL_Model_Rules_charList_facts:
  CL_SetTheory L ==>
  (!sigma. CL_Semantics_interp L sigma KL = CL_Semantics_interp L rho KL) ==>
  (!sigma. CL_Semantics_interp L sigma KH = CL_Semantics_interp L rho KH) ==>
  CL_Semantics_WellDenoted L rho KH ==>
  CL_Semantics_WellDenoted L rho KN ==>
  CL_Semantics_WellDenoted L rho KC ==>
  CL_Semantics_WellDenoted L rho KF ==>
  CL_Semantics_WellDenoted L rho Kz ==>
  CL_Semantics_WellDenoted L rho Ks ==>
  L.Mem (CL_Semantics_interp L rho KH) (CL_SetTheory_univ L 1) ==>
  CL_Semantics_WellDenoted L rho
    (CL_Term_Term_pi (CL_Term_Term_sort 1) (CL_Term_Term_app KL (CL_Term_Term_bvar 0))) ==>
  L.Mem (CL_Semantics_interp L rho KN) (CL_Semantics_interp L rho
    (CL_Term_Term_pi (CL_Term_Term_sort 1) (CL_Term_Term_app KL (CL_Term_Term_bvar 0)))) ==>
  CL_Semantics_WellDenoted L rho
    (CL_Term_Term_pi (CL_Term_Term_sort 1) (CL_Term_Term_pi (CL_Term_Term_bvar 0)
      (CL_Term_Term_pi (CL_Term_Term_app KL (CL_Term_Term_bvar 1))
        (CL_Term_Term_app KL (CL_Term_Term_bvar 2))))) ==>
  L.Mem (CL_Semantics_interp L rho KC) (CL_Semantics_interp L rho
    (CL_Term_Term_pi (CL_Term_Term_sort 1) (CL_Term_Term_pi (CL_Term_Term_bvar 0)
      (CL_Term_Term_pi (CL_Term_Term_app KL (CL_Term_Term_bvar 1))
        (CL_Term_Term_app KL (CL_Term_Term_bvar 2)))))) ==>
  CL_Semantics_WellDenoted L rho (CL_Term_Term_pi KNat KH) ==>
  L.Mem (CL_Semantics_interp L rho KF) (CL_Semantics_interp L rho (CL_Term_Term_pi KNat KH)) ==>
  L.Mem (CL_Semantics_interp L rho Kz) (CL_Semantics_interp L rho KNat) ==>
  L.Mem (CL_Semantics_interp L rho Ks)
    (CL_SetModel_piR L 1 (CL_Semantics_interp L rho KNat) (\x. CL_Semantics_interp L rho KNat)) ==>
  !cs. CL_Semantics_WellDenoted L rho
    (CL_Verify_charListT (CL_Term_Term_app KN KH) (CL_Term_Term_app KC KH) KF Kz Ks cs) /\
  L.Mem (CL_Semantics_interp L rho
    (CL_Verify_charListT (CL_Term_Term_app KN KH) (CL_Term_Term_app KC KH) KF Kz Ks cs))
    (CL_Semantics_interp L rho (CL_Term_Term_app KL KH))
Proof
  rpt disch_tac
  >> ‘L.Mem (CL_Semantics_interp L rho KH)
            (CL_Semantics_interp L rho (CL_Term_Term_sort 1))’ by
       fs [CL_Semantics_interp_sort]
  >> ‘CL_SetTheory_IsTy L (CL_Semantics_interp L rho KNat)’ by
       (qpat_x_assum ‘CL_Semantics_WellDenoted L rho (CL_Term_Term_pi KNat KH)’ mp_tac
        >> simp [CL_Semantics_WellDenoted_pi])
  >> ‘!n. CL_Semantics_WellDenoted L rho (CL_Verify_natLitT Kz Ks n) /\
          L.Mem (CL_Semantics_interp L rho (CL_Verify_natLitT Kz Ks n))
            (CL_Semantics_interp L rho KNat)’ by
       (mp_tac (Q.SPECL [‘L’, ‘rho’, ‘Kz’, ‘Ks’, ‘KNat’] CL_Semantics_natLit_factsAV)
        >> simp [])
  >> ‘!c. CL_Semantics_WellDenoted L rho
            (CL_Term_Term_app KF (CL_Verify_natLitT Kz Ks (CL_Char_toNat c))) /\
          L.Mem (CL_Semantics_interp L rho
            (CL_Term_Term_app KF (CL_Verify_natLitT Kz Ks (CL_Char_toNat c))))
            (CL_Semantics_interp L rho KH)’ by
       (gen_tac 
        >> qpat_x_assum ‘!n. CL_Semantics_WellDenoted L rho (CL_Verify_natLitT Kz Ks n) /\ _’
             (qspec_then ‘CL_Char_toNat c’ strip_assume_tac)
        >> qabbrev_tac ‘u = CL_Verify_natLitT Kz Ks (CL_Char_toNat c)’
        >> ‘CL_Model_TeleFit L rho (CL_Term_Term_pi KNat KH) [CL_Semantics_interp L rho u]
             (CL_Semantics_interp L (CL_Semantics_cons (CL_Semantics_interp L rho u) rho) KH)’ by
             (irule CL_Model_TeleFit_cons >> simp [CL_Model_TeleFit_nil])
        >> mp_tac (Q.INST [‘Ta’ |-> ‘CL_Term_Term_pi KNat KH’, ‘f’ |-> ‘KF’,
             ‘sigma’ |-> ‘rho’, ‘vs’ |-> ‘[u]’,
             ‘rest’ |-> ‘CL_Semantics_interp L (CL_Semantics_cons (CL_Semantics_interp L rho u) rho) KH’]
             CL_Model_Rules_wellDenoted_mkAppN_of_fit)
        >> simp [CL_Term_Term_mkAppN_def]
        >> metis_tac [])
  >> Induct_on ‘cs’
  >- (‘CL_Model_TeleFit L rho
         (CL_Term_Term_pi (CL_Term_Term_sort 1) (CL_Term_Term_app KL (CL_Term_Term_bvar 0)))
         [CL_Semantics_interp L rho KH]
         (CL_Semantics_interp L (CL_Semantics_cons (CL_Semantics_interp L rho KH) rho)
            (CL_Term_Term_app KL (CL_Term_Term_bvar 0)))’ by
        (irule CL_Model_TeleFit_cons >> simp [CL_Model_TeleFit_nil])
      >> mp_tac (Q.INST [‘Ta’ |-> ‘CL_Term_Term_pi (CL_Term_Term_sort 1)
            (CL_Term_Term_app KL (CL_Term_Term_bvar 0))’, ‘sigma’ |-> ‘rho’,
           ‘f’ |-> ‘KN’, ‘vs’ |-> ‘[KH]’,
           ‘rest’ |-> ‘CL_Semantics_interp L (CL_Semantics_cons (CL_Semantics_interp L rho KH) rho)
                         (CL_Term_Term_app KL (CL_Term_Term_bvar 0))’]
           CL_Model_Rules_wellDenoted_mkAppN_of_fit)
      >> simp [CL_Term_Term_mkAppN_def, CL_Verify_charListT_def]
      >> simp [CL_Semantics_interp_app, CL_Semantics_interp_bvar, CL_Semantics_cons_def])
  >> gen_tac
  >> qpat_x_assum ‘CL_Semantics_WellDenoted L rho
         (CL_Verify_charListT (CL_Term_Term_app KN KH) (CL_Term_Term_app KC KH) KF Kz Ks cs) /\ _’
       strip_assume_tac
  >> qpat_x_assum ‘!c. CL_Semantics_WellDenoted L rho
          (CL_Term_Term_app KF (CL_Verify_natLitT Kz Ks (CL_Char_toNat c))) /\ _’
       (qspec_then ‘h’ strip_assume_tac)
  >> qabbrev_tac ‘u = CL_Term_Term_app KF (CL_Verify_natLitT Kz Ks (CL_Char_toNat h))’
  >> qabbrev_tac ‘v = CL_Verify_charListT (CL_Term_Term_app KN KH)
                         (CL_Term_Term_app KC KH) KF Kz Ks cs’
  >> qabbrev_tac ‘tyC = CL_Term_Term_pi (CL_Term_Term_sort 1) (CL_Term_Term_pi (CL_Term_Term_bvar 0)
       (CL_Term_Term_pi (CL_Term_Term_app KL (CL_Term_Term_bvar 1))
         (CL_Term_Term_app KL (CL_Term_Term_bvar 2))))’
  >> qabbrev_tac ‘S1 = CL_Semantics_cons (CL_Semantics_interp L rho KH) rho’
  >> qabbrev_tac ‘S2 = CL_Semantics_cons (CL_Semantics_interp L rho u) S1’
  >> qabbrev_tac ‘S3 = CL_Semantics_cons (CL_Semantics_interp L rho v) S2’
  >> ‘L.Mem (CL_Semantics_interp L rho u) (CL_Semantics_interp L S1 (CL_Term_Term_bvar 0))’ by
       simp [Abbr‘S1’, CL_Semantics_interp_bvar, CL_Semantics_cons_def]
  >> ‘L.Mem (CL_Semantics_interp L rho v) (CL_Semantics_interp L S2 (CL_Term_Term_app KL (CL_Term_Term_bvar 1)))’ by
       (qpat_x_assum ‘L.Mem (CL_Semantics_interp L rho v)
             (CL_Semantics_interp L rho (CL_Term_Term_app KL KH))’ mp_tac
        >> simp [Abbr‘S2’, Abbr‘S1’, CL_Semantics_interp_app, CL_Semantics_interp_bvar,
                 CL_Semantics_cons_def, charList_cons_indices])
  >> ‘CL_Model_TeleFit L rho tyC (MAP (CL_Semantics_interp L rho) [KH;u;v])
       (CL_Semantics_interp L S3 (CL_Term_Term_app KL (CL_Term_Term_bvar 2)))’ by
       (unabbrev_all_tac >> simp []
        >> rpt (irule CL_Model_TeleFit_cons >> conj_tac >- FIRST_ASSUM ACCEPT_TAC)
        >> irule CL_Model_TeleFit_nil)
  >> mp_tac (Q.INST [‘Ta’ |-> ‘tyC’, ‘sigma’ |-> ‘rho’, ‘f’ |-> ‘KC’, ‘vs’ |-> ‘[KH;u;v]’,
       ‘rest’ |-> ‘CL_Semantics_interp L S3 (CL_Term_Term_app KL (CL_Term_Term_bvar 2))’]
       CL_Model_Rules_wellDenoted_mkAppN_of_fit)
  >> simp [CL_Term_Term_mkAppN_def]
  >> impl_tac >- (gen_tac >> strip_tac >> gvs [])
  >> simp [CL_Verify_charListT_def, CL_Semantics_interp_app, CL_Semantics_interp_bvar, CL_Semantics_cons_def,
           Abbr‘S3’, Abbr‘S2’, Abbr‘S1’, Abbr‘u’, Abbr‘v’, charList_cons_indices]
QED
