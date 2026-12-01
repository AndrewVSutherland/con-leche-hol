Theory CL_Model_Rules_CertsSound_1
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
  CL_Verify_Denote_Shift_1 CL_Verify_Denote_Shift_2 CL_Verify_Denote_Shift_3 CL_Verify_EnvPreds_1
  CL_Verify_InferLemmas_1 CL_Verify_InferLemmas_2 CL_SetModel_TupleTower_1 CL_SetTheory_Derive_Univ_1
  CL_Verify_Denote_Closed_1 CL_Verify_Denote_Inst_1 CL_Verify_Denote_Inst_2 CL_Verify_Denote_Inst_3
  CL_Verify_Denote_Pinned_1 CL_Verify_InferLeaves_1 CL_Verify_InferLeaves_2 CL_Verify_ProjTele_1
  CL_SetModel_Ops_1 CL_SetModel_Ops_2 CL_SetModel_Ops_3 CL_SetTheory_Basic_1 CL_Semantics_Interp_1
  CL_Semantics_BasisOk_1 CL_Semantics_Kit_1 CL_Semantics_Sat_1 CL_Semantics_WellDenoted_1
  CL_Semantics_WellDenoted_2 CL_Model_Env_EnvModel_1 CL_Model_Reading_Levels_1 CL_Model_Reading_Levels_2
  CL_Model_Env_Laws_1 CL_Model_WellDenotedTransport_1 CL_Model_CtxOkKit_1 CL_Model_CtxOkKit_2
  CL_Model_CtxOkKit_3 CL_Model_Rules_IORel_1 CL_Model_Rules_Motive_1 CL_Model_Rules_RedSoundKit_1
  CL_Model_Rules_RedSoundKit_2 CL_Model_Rules_RedSoundKit_3 CL_Model_Rules_RedSoundKit_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.Rules.stripPis_isSome_of_peelPis  Model_Rules_CertsSound.lean:33 *)
Theorem CL_Model_Rules_stripPis_isSome_of_peelPis:
  !n TT. IS_SOME (CL_Expr_peelPis n TT) ==> IS_SOME (CL_Expr_stripPis n TT)
Proof
  Induct_on `n` >> Cases_on `TT` >> fs[CL_Expr_peelPis_def, CL_Expr_stripPis_def, IS_SOME_MAP]
QED

(* Lean: ConLeche.Model.Rules.teleFitPA_of_peel_ne_pt  Model_Rules_CertsSound.lean:47 *)
Theorem CL_Model_Rules_teleFitPA_of_peel_ne_pt:
  !L rho vs TT f r.
    CL_SetTheory L ==>
    CL_Term_Term_peelPis TT vs = SOME r ==>
    CL_Semantics_WellDenoted L rho TT ==>
    L.Mem (CL_Semantics_interp L rho f) (CL_Semantics_interp L rho TT) ==>
    CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN f vs) ==>
    CL_Semantics_interp L rho (CL_Term_Term_mkAppN f vs) <> CL_SetTheory_pt L ==>
    CL_Model_TeleFitPA L rho TT vs r
Proof
  rpt gen_tac >> disch_tac >>
  map_every qid_spec_tac [`r`, `f`, `TT`, `vs`] >>
  Induct_on `vs` >> Cases_on `TT` >>
  simp[CL_Term_Term_peelPis_def, CL_Term_Term_mkAppN_def] >>
  rpt strip_tac >> gvs[CL_Model_TeleFitPA_nil] >>
  rename1 `CL_Model_TeleFitPA L rho (CL_Term_Term_pi A B) (x::xs) r` >>
  `CL_Semantics_interp L rho f <> CL_SetTheory_pt L` by
    (strip_tac >>
     `CL_Semantics_interp L rho (CL_Term_Term_app f x) = CL_SetTheory_pt L` by
       simp[CL_Semantics_interp_app, CL_SetTheory_app_pt] >>
     metis_tac[CL_Model_Rules_interp_mkAppN_of_pt]) >>
  `CL_Semantics_WellDenoted L rho (CL_Term_Term_app f x)` by
    metis_tac[CL_Model_Rules_mkAppN_head] >>
  `CL_Semantics_WellDenoted L rho x` by metis_tac[CL_Semantics_WellDenoted_app_arg] >>
  `L.Mem (CL_Semantics_interp L rho f)
      (CL_SetModel_piV L (CL_Semantics_interp L rho A)
        (\z. CL_Semantics_interp L (CL_Semantics_cons z rho) B))` by
    metis_tac[CL_Semantics_interp_pi] >>
  `L.Mem (CL_Semantics_interp L rho f)
      (CL_SetTheory_piSet L (CL_Semantics_interp L rho A)
        (\z. CL_Semantics_interp L (CL_Semantics_cons z rho) B))` by
    (drule CL_SetModel_mem_piSet_of_mem_piV >> disch_then drule >> simp[]) >>
  `L.Mem (CL_Semantics_interp L rho x) (CL_Semantics_interp L rho A)` by
    (`CL_SetModel_AppliesTo L (CL_Semantics_interp L rho f) (CL_Semantics_interp L rho x)` by
       metis_tac[CL_Semantics_WellDenoted_app_clause] >>
     drule CL_SetModel_AppliesTo_mem >> disch_then drule >> disch_then drule >> simp[]) >>
  `CL_Semantics_WellDenoted L rho (CL_Term_Term_inst B x 0)` by
    (simp[CL_Semantics_WellDenoted_inst0] >> metis_tac[CL_Semantics_WellDenoted_pi_body]) >>
  `L.Mem (CL_Semantics_interp L rho (CL_Term_Term_app f x))
      (CL_Semantics_interp L rho (CL_Term_Term_inst B x 0))` by
    (simp[CL_Semantics_interp_inst0, CL_Semantics_interp_app] >>
     drule CL_SetModel_app_mem_piV >> disch_then drule >> simp[]) >>
  irule CL_Model_TeleFitPA_cons >> simp[] >> metis_tac[]
QED

(* Lean: ConLeche.Model.Rules.teleArity_sound  Model_Rules_CertsSound.lean:87 *)
Theorem CL_Model_Rules_teleArity_sound:
  !L env m phi d TT args.
    CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
    IS_SOME (CL_Expr_peelPis (LENGTH args) TT) ==>
    CL_Model_Rules_TeleAritySem L env m phi d TT args
Proof
  rw[CL_Model_Rules_TeleAritySem_def] >>
  `LENGTH args = LENGTH vs` by metis_tac[CL_Verify_DenoteSpine_length] >>
  `CL_Model_Rules_PiChain (LENGTH vs) Ta` by
    metis_tac[CL_Model_Rules_stripPis_isSome_of_peelPis, CL_Model_Rules_piChain_of_stripPis] >>
  drule CL_Model_Rules_peelPis_of_piChain >> strip_tac >>
  qexists_tac `rest` >> rpt strip_tac >>
  `CL_Model_TeleFitPA L rho Ta vs rest` by metis_tac[CL_Model_Rules_teleFitPA_of_peel_ne_pt] >>
  metis_tac[CL_Model_Rules_teleFitPA_rest_graded]
QED

(* Lean: ConLeche.Model.Rules.CertsF.nil_sound  Model_Rules_CertsSound.lean:108 *)
Theorem CL_Model_Rules_CertsF_nil_sound:
  !L env m phi d TT.
    CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
    CL_Model_Rules_CertsFSem L env m phi d TT []
Proof
  rw[CL_Model_Rules_CertsFSem_def] >>
  qpat_x_assum `CL_Verify_DenoteSpine _ _ _ _ [] _` mp_tac >>
  simp[Once CL_Verify_DenoteSpine_cases] >> strip_tac >>
  qexists_tac `Ta` >> simp[CL_Model_TeleFitPA_nil]
QED

(* Lean: ConLeche.Model.Rules.CertsF.cert_sound  Model_Rules_CertsSound.lean:113 *)
Theorem CL_Model_Rules_CertsF_cert_sound:
  !L env m phi d ty body arg ta rest.
    CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
    CL_Model_Rules_InferSemFull L env m phi d arg ta ==>
    CL_Model_Rules_DefEqSem L env m phi d ta ty ==>
    CL_Model_Rules_CertsFSem L env m phi d (CL_Expr_instantiate1 body arg 0) rest ==>
    CL_Model_Rules_CertsFSem L env m phi d (CL_Expr_forallE ty body) (arg :: rest)
Proof
  simp[CL_Model_Rules_CertsFSem_def, CL_Model_Rules_InferSemFull_def,
       CL_Model_Rules_DefEqSem_def] >> rpt gen_tac >> ntac 6 disch_tac >>
  rpt gen_tac >> ntac 3 disch_tac >>
  simp[Once CL_Verify_DenoteSpine_cases] >> strip_tac >>
  drule CL_Verify_denote_forallE_inv >> strip_tac >> gvs[] >>
  `CL_Model_Rules_Frame d arg /\ CL_Model_CtxOkS L env m phi d Deltaa arg` by
    (first_x_assum (qspec_then `arg` mp_tac) >> simp[]) >>
  `CL_Model_Rules_Frame d ty` by
    fs[CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def,
       CL_Expr_LeavesBounded_def, CL_Expr_fvarLeaves_def] >>
  `CL_Model_CtxOkS L env m phi d Deltaa ty` by metis_tac[CL_Model_CtxOkS_forallE_ty] >>
  `!l. MEM l (CL_Expr_fvarLeaves (CL_Expr_instantiate1 body arg 0)) ==>
       MEM l (CL_Expr_fvarLeaves (CL_Expr_forallE ty body)) \/ MEM l (CL_Expr_fvarLeaves arg)` by
     (simp[CL_Expr_fvarLeaves_def] >> metis_tac[CL_Expr_fvarLeaves_instantiate1]) >>
  `CL_Model_Rules_Frame d (CL_Expr_instantiate1 body arg 0)` by
    (fs[CL_Model_Rules_Frame_def, CL_Expr_WScoped_def, CL_Expr_looseBVarsBounded_def] >>
     rpt conj_tac
     >- metis_tac[CL_Expr_WScoped_instantiate1_gen]
     >- (irule CL_Expr_looseBVarsBounded_instantiate1_gen >> simp[]) >>
     metis_tac[CL_Expr_LeavesBounded_def]) >>
  `CL_Model_CtxOkS L env m phi d Deltaa (CL_Expr_instantiate1 body arg 0)` by
    (qpat_assum `CL_Model_CtxOkS _ _ _ _ _ _ (CL_Expr_forallE _ _)` mp_tac >>
     qpat_assum `CL_Model_CtxOkS _ _ _ _ _ _ arg` mp_tac >>
     qpat_assum `!l. MEM l (CL_Expr_fvarLeaves (CL_Expr_instantiate1 _ _ _)) ==> _` mp_tac >>
     rpt (pop_assum (K ALL_TAC)) >> simp[CL_Model_CtxOkS_def] >> metis_tac[]) >>
  `CL_Verify_denote m env phi d (CL_Expr_instantiate1 body arg 0) =
     SOME (CL_Term_Term_inst ba v 0)` by
    (`!n psi k. CL_Term_Term_liftN 1 (m n psi) k = m n psi` by metis_tac[CL_Model_EnvModel_acval_closed] >>
     `!n psi y k. CL_Term_Term_inst (m n psi) y k = m n psi` by metis_tac[CL_Model_acval_inst_self] >>
     `CL_Expr_fvarsBelow d body /\ CL_Expr_WScoped d arg /\ CL_Expr_looseBVarsBounded 0 arg` by
        (fs[CL_Model_Rules_Frame_def, CL_Expr_WScoped_def] >> metis_tac[CL_Expr_WScoped_fvarsBelow]) >>
     qpat_x_assum `!n psi k. CL_Term_Term_liftN _ _ _ = _` (fn hc =>
       qpat_x_assum `!n psi y k. CL_Term_Term_inst _ _ _ = _` (fn hi =>
         mp_tac (Q.SPECL [`d`, `ty`, `body`, `arg`, `v`]
           (MP (MP (Q.SPECL [`env`, `phi`, `m`] CL_Verify_denote_beta) hc) hi)))) >>
     simp[]) >>
  qpat_x_assum `CL_Model_Rules_Frame _ (CL_Expr_instantiate1 _ _ _) ==> _`
    (mp_tac o Q.SPECL [`Deltaa`, `CL_Term_Term_inst ba v 0`, `vs'`] o UNDISCH) >>
  simp[] >> strip_tac >>
  qpat_x_assum `!Deltaa. CL_Model_CtxOkS _ _ _ _ _ Deltaa arg ==> _`
    (qspec_then `Deltaa` mp_tac) >>
  simp[] >> strip_tac >>
  qexists_tac `resta` >> rpt (gen_tac ORELSE disch_tac) >>
  `CL_Model_LeavesGr L env m phi d arg rho` by
    (first_x_assum (qspec_then `arg` mp_tac) >> simp[]) >>
  `CL_Semantics_WellDenoted L rho v /\ CL_Model_WellDenotedTy L rho ta'' /\
     L.Mem (CL_Semantics_interp L rho v) (CL_Semantics_interp L rho ta'')` by metis_tac[] >>
  `CL_Model_WellDenotedTy L rho ta'` by metis_tac[CL_Semantics_WellDenoted_pi_dom] >>
  `CL_Model_CtxOkS L env m phi d Deltaa ta /\ CL_Model_LeavesGr L env m phi d ta rho` by
    metis_tac[CL_Model_CtxOkS_of_subset, CL_Model_LeavesGr_of_subset, CL_Model_Rules_LeavesSub_def] >>
  `CL_Model_LeavesGr L env m phi d ty rho` by
    (`!l. MEM l (CL_Expr_fvarLeaves ty) ==>
          MEM l (CL_Expr_fvarLeaves (CL_Expr_forallE ty body))` by simp[CL_Expr_fvarLeaves_def] >>
     metis_tac[CL_Model_LeavesGr_of_subset]) >>
  `CL_Semantics_interp L rho ta'' = CL_Semantics_interp L rho ta'` by
    metis_tac[CL_Model_WellDenotedTy_def, CL_Model_WellDenotedTy_ne_pt] >>
  `L.Mem (CL_Semantics_interp L rho v) (CL_Semantics_interp L rho ta')` by metis_tac[] >>
  `CL_Semantics_WellDenoted L rho (CL_Term_Term_inst ba v 0)` by
    (simp[CL_Semantics_WellDenoted_inst0] >> metis_tac[CL_Semantics_WellDenoted_pi_body]) >>
  `CL_Model_LeavesGr L env m phi d (CL_Expr_instantiate1 body arg 0) rho` by
    (qpat_assum `CL_Model_LeavesGr _ _ _ _ _ (CL_Expr_forallE _ _) _` mp_tac >>
     qpat_assum `CL_Model_LeavesGr _ _ _ _ _ arg _` mp_tac >>
     qpat_assum `!l. MEM l (CL_Expr_fvarLeaves (CL_Expr_instantiate1 _ _ _)) ==> _` mp_tac >>
     rpt (pop_assum (K ALL_TAC)) >> simp[CL_Model_LeavesGr_def] >> metis_tac[]) >>
  qpat_x_assum `!rr. _ ==> _ ==> _ ==> CL_Semantics_WellDenoted _ _ (CL_Term_Term_inst _ _ _) ==> _`
    (qspec_then `rho` mp_tac) >>
  simp[] >> strip_tac >> simp[] >> metis_tac[CL_Model_TeleFitPA_cons]
QED

(* Lean: ConLeche.Model.Rules.DefEqList.nil_sound  Model_Rules_CertsSound.lean:185 *)
Theorem CL_Model_Rules_DefEqList_nil_sound:
  !L env m phi d.
    CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
    CL_Model_Rules_DefEqListSem L env m phi d [] []
Proof
  simp[CL_Model_Rules_DefEqListSem_def] >> rpt gen_tac >> disch_tac >> disch_tac >>
  rpt gen_tac >> simp[Once CL_Verify_DenoteSpine_cases] >>
  simp[Once CL_Verify_DenoteSpine_cases]
QED

(* Lean: ConLeche.Model.Rules.DefEqList.cons_sound  Model_Rules_CertsSound.lean:192 *)
Theorem CL_Model_Rules_DefEqList_cons_sound:
  !L env m phi d a b ass bs.
    CL_SetTheory L ==> CL_Model_EnvModel L env m ==>
    CL_Model_Rules_DefEqSem L env m phi d a b ==>
    CL_Model_Rules_DefEqListSem L env m phi d ass bs ==>
    CL_Model_Rules_DefEqListSem L env m phi d (a :: ass) (b :: bs)
Proof
  simp[CL_Model_Rules_DefEqListSem_def] >> rpt gen_tac >>
  ntac 4 strip_tac >> simp[] >> rpt gen_tac >> ntac 2 disch_tac >>
  simp[Once CL_Verify_DenoteSpine_cases] >> strip_tac >>
  simp[Once CL_Verify_DenoteSpine_cases] >> strip_tac >>
  gvs[DISJ_IMP_THM, FORALL_AND_THM] >> rpt strip_tac >>
  fs[CL_Model_Rules_DefEqSem_def] >> metis_tac[]
QED
