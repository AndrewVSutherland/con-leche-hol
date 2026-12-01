Theory CL3_Model_DivModCert_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_CoreDefs CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Currency
  CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_WellDenoted CLT_SetModel_Ops
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_TypeU
  CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Level CLT_Verify_Shift CLT3_Kernel_Checker
  CLT3_Kernel_Env CLT3_Kernel_NatOpPinSet CLT_SetTheory_Derive_Univ CLT_Verify_InferLeaves CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Error CL_Verify_Shift_1
  CL_Verify_Denote_VClosed_1 CL_SetTheory_Derive_Univ_1 CL_Model_Env_EnvModel_1 CLT_Kernel_Level CLT_Verify_Denote_VClosed
  CL3_Semantics_DivModEval_1 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Verify_Denote_Pinned_1
  CL3_Kernel_Checker_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_TypeChecker_1 CL3_Model_Claims_1
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Env_Laws_1 CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3 CL3_Verify_DivModInv_1
  CL3_Verify_EnvGuards_1 CL3_SetTheory_Derive_Pt_1 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3
  CL3_Model_NatEqs_4 CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8
  CL3_Model_NatEqs_9 CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_SetTheory_Derive_Univ_1 CL3_Model_DivModCert_1
  CL3_Model_DivModCert_2 CL3_Model_DivModCert_3 CL3_Model_DivModCert_4 CL3_Model_DivModCert_5
  CL3_Model_DivModCert_6 CL3_Model_DivModCert_7 CL3_Model_DivModCert_8 CL3_Model_DivModCert_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

local
  (* Supply one group of arguments at each implication boundary. *)
  fun chain th [] = mp_tac th
    | chain th [args] = qspecl_then args mp_tac th
    | chain th (args::rest) =
        qspecl_then args mp_tac th >> impl_tac >- simp [] >>
        disch_then (fn th' => chain th' rest)
  val slots_simp = [CL_List_getD_def, CL_Option_getD_def, oEL_def,
                    GSYM ADD1, CL_Semantics_cons_def]
in
(* Lean: ConLeche.Model.dmClause1  Model_DivModCert.lean:1134 *)
Theorem CL_Model_dmClause1:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (FF:num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c:CL_Name) (A:(CL_Name -> num) -> CL_Term_Term) (value':CL_Expr) (psi:CL_Name -> num).
          CL_Model_DmFrame L env (FST mp) c A value' psi ==>
          CL_Model_EqLaw L env (FST mp) ==>
          (!(d:num) (e:CL_Expr) (t:CL_Expr).
             CL_inferTypeCore CL_CheckMode_verified F env FF d e = CL_Except_ok t ==>
             CL_Expr_WScoped d e ==>
             CL_Expr_looseBVarsBounded 0 e ==>
             CL_Expr_LeavesBounded e ==>
             (?(ea:CL_Term_Term). CL_Verify_denote (FST mp) env psi d e = SOME ea)) ==>
          CL_Model_InferReads L env (FST mp) psi FF ==>
          CL_Model_InferClaim L env (FST mp) psi FF ==>
          CL_Model_DefEqClaim L env (FST mp) psi FF ==>
          (!(rho:num -> 'V) (xx:'V) (yy:'V).
             L.Mem xx (CL_Semantics_interp L rho (FST mp CL_natName psi)) ==>
             L.Mem yy (CL_Semantics_interp L rho (FST mp CL_natName psi)) ==>
             (!(t1:CL_Expr) (t2:CL_Expr) (lhs:CL_Expr) (rhs:CL_Expr) (proof:CL_Expr) (bn:CL_Name).
                bn = CL_boolTrueName \/ bn = CL_boolFalseName ==>
                CL_CertRunFacts CL_CheckMode_verified env FF c value'
                  ([CL_Expr_app
                      (CL_Expr_app
                         (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero])
                            (CL_Expr_const CL_boolName []))
                         (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBleName []) t1) t2))
                      (CL_Expr_const bn [])],
                   CL_Expr_app
                     (CL_Expr_app
                        (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero])
                           (CL_Expr_const CL_natName []))
                        lhs)
                     rhs)
                  proof ==>
                CL_Model_dmNatFrag (CL_Model_dmBinNames c) (CL_Model_dmUnNames c) t1 ==>
                CL_Model_dmNatFrag (CL_Model_dmBinNames c) (CL_Model_dmUnNames c) t2 ==>
                CL_Model_dmNatFrag (CL_Model_dmBinNames c) (CL_Model_dmUnNames c) lhs ==>
                CL_Model_dmNatFrag (CL_Model_dmBinNames c) (CL_Model_dmUnNames c) rhs ==>
                CL_SetTheory_app L
                  (CL_SetTheory_app L
                     (CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi CL_natBleName))
                     (CL_Semantics_dmEvalV L
                        (\(n:CL_Name). CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi n))
                        xx
                        yy
                        t1))
                  (CL_Semantics_dmEvalV L
                     (\(n:CL_Name). CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi n))
                     xx
                     yy
                     t2) =
                  CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi bn) ==>
                CL_Semantics_dmEvalV L
                  (\(n:CL_Name). CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi n))
                  xx
                  yy
                  lhs =
                  CL_Semantics_dmEvalV L
                    (\(n:CL_Name). CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi n))
                    xx
                    yy
                    rhs))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  (* Read the proof syntax from the certificate guard. *)
  `CL_Expr_looseBVarsBounded 0 (CL_Expr_substConstAll c value' proof) /\
   ~CL_Expr_hasFvar (CL_Expr_substConstAll c value' proof)` by
    fs [CL_CertRunFacts_def, CL_divModCertGuard_def] >>
  `~CL_Expr_hasFvar value' /\ CL_Expr_looseBVarsBounded 0 value'` by
    fs [CL_Model_DmFrame_def] >>
  `!n psi' k. CL_Term_Term_liftN k (FST mp n psi') 0 = FST mp n psi'` by
    (rpt gen_tac >> irule CL_Term_Term_liftN_eq_self >>
     fs [CL_Model_EnvModel_def, CL_Term_Term_Closed_def]) >>
  `!n psi' k. CL_Term_Term_liftN 1 (FST mp n psi') k = FST mp n psi'` by
    (rpt gen_tac >> irule CL_Term_Term_liftN_eq_self >>
     irule CL_Term_Term_bvarsBelow_mono >> qexists_tac `0` >>
     fs [CL_Model_EnvModel_def, CL_Term_Term_Closed_def]) >>
  (* Read the hypothesis at depths 2 and 4. *)
  chain CL_Model_dmGuardSpine [[`L`], [`env`,`mp`], [`c`,`A`,`value'`,`psi`],
      [], [`t1`,`t2`,`bn`], [], [], []] >>
  disch_then (fn th => mp_tac (Q.SPECL [`rho`,`2`] th) >>
                       mp_tac (Q.SPECL [`rho`,`4`] th)) >>
  disch_then (qx_choose_then `G4` strip_assume_tac) >>
  disch_then (qx_choose_then `H1a` strip_assume_tac) >>
  mp_tac (Q.SPECL [`CL_Model_dmBinNames c`,`CL_Model_dmUnNames c`,`t1`]
    CL_Model_dmNatFrag_syntax) >> simp [] >> strip_tac >>
  mp_tac (Q.SPECL [`CL_Model_dmBinNames c`,`CL_Model_dmUnNames c`,`t2`]
    CL_Model_dmNatFrag_syntax) >> simp [] >> strip_tac >>
  qabbrev_tac `guard = CL_Expr_app
    (CL_Expr_app
      (CL_Expr_app (CL_Expr_const CL_eqName [CL_Level_succ CL_Level_zero])
        (CL_Expr_const CL_boolName []))
      (CL_Expr_app (CL_Expr_app (CL_Expr_const CL_natBleName []) t1) t2))
    (CL_Expr_const bn [])` >>
  qabbrev_tac `hyp = CL_Expr_substConst0 c value' guard` >>
  `CL_Semantics_dmLeavesOk guard` by
    (qunabbrev_tac `guard` >>
     fs [CL_Semantics_dmLeavesOk_def, CL_Expr_fvarLeaves_def, EVERY_APPEND]) >>
  `CL_Expr_WScoped 2 hyp` by
    (qunabbrev_tac `hyp` >> irule CL_Model_wscoped_substConst0 >>
     simp [] >> qunabbrev_tac `guard` >> fs [CL_Expr_WScoped_def]) >>
  `CL_Expr_looseBVarsBounded 0 hyp` by
    (qunabbrev_tac `hyp` >> irule CL_Semantics_looseBVarsBounded_substConst0 >>
     simp [] >> qunabbrev_tac `guard` >> simp [CL_Expr_looseBVarsBounded_def]) >>
  `CL_Verify_denote (FST mp) env psi 4 hyp = SOME (CL_Term_Term_liftN 2 H1a 0)` by
    (chain CL_Model_denotePLift [[`env`,`FST mp`,`psi`], [`2`,`2`,`hyp`,`H1a`], [], []] >> simp []) >>
  `G4 = CL_Term_Term_liftN 2 H1a 0` by
    (qpat_x_assum `CL_Verify_denote _ _ _ 4 hyp = SOME G4` mp_tac >> simp []) >>
  pop_assum SUBST_ALL_TAC >>
  qabbrev_tac `natA = FST mp CL_natName psi` >>
  `!r. CL_Semantics_interp L r natA = CL_Semantics_interp L rho natA` by
    (qunabbrev_tac `natA` >>
     chain CL_Model_acval_interp_closed [[`L`], [`env`,`FST mp`], [`CL_natName`,`psi`]] >>
     disch_then (fn th => gen_tac >> qspecl_then [`r`,`rho`] ACCEPT_TAC th)) >>
  `!r n. CL_Semantics_interp L r (CL_Model_dmLeaf L env (FST mp) c A psi n) =
      CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi n)` by
    (fs [CL_Model_DmFrame_def]) >>
  `!r. (\n. CL_Semantics_interp L r (CL_Model_dmLeaf L env (FST mp) c A psi n)) =
       (\n. CL_Semantics_interp L rho (CL_Model_dmLeaf L env (FST mp) c A psi n))` by
    simp [FUN_EQ_THM] >>
  (* Build a satisfying valuation of the four-entry context. *)
  qabbrev_tac `delta = [natA; H1a; natA; natA]` >>
  qabbrev_tac `r2 = CL_Semantics_cons yy (CL_Semantics_cons xx rho)` >>
  qabbrev_tac `r4 = CL_Semantics_cons xx (CL_Semantics_cons (CL_SetTheory_pt L) r2)` >>
  `r2 1 = xx /\ r2 0 = yy /\ r4 3 = xx /\ r4 2 = yy /\
   r4 1 = CL_SetTheory_pt L /\ r4 0 = xx /\ (\j. r4 (j + 1 + 1)) = r2` by
    (qunabbrev_tac `r4` >> qunabbrev_tac `r2` >> PURE_REWRITE_TAC [FUN_EQ_THM, GSYM ADD1] >>
     PURE_REWRITE_TAC [ONE, TWO, GSYM (EVAL ``SUC (2:num)``), CL_Semantics_cons_def] >> simp []) >>
  `L.Mem (CL_SetTheory_pt L) (CL_Semantics_interp L r2 H1a)` by
    (qpat_x_assum `!r. _ ==> _ ==> CL_Semantics_WellDenoted L r H1a /\ _`
       (qspec_then `r2` mp_tac) >>
     simp [] >> strip_tac >> simp [] >> irule CL_SetTheory_pt_mem_eqv_self >> simp []) >>
  `CL_Semantics_Sat L delta r4` by
    (simp [CL_Semantics_Sat_def] >> qunabbrev_tac `delta` >> rpt gen_tac >>
     qspec_then `i` strip_assume_tac
       (DECIDE ``!i:num. i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ ~(i < 4)``) >>
     TRY (simp [oEL_THM] >> NO_TAC) >>
     simp [oEL_def] >> disch_then (SUBST_ALL_TAC o SYM) >> simp [CL_SetTheory_pt_mem_eqv_self]) >>
  (* Check the applied proof and the types of its free leaves. *)
  qabbrev_tac `p = CL_Expr_substConstAll c value' proof` >>
  qabbrev_tac `applied = CL_divModCertApplied p [hyp]` >>
  `CL_Expr_WScoped 4 applied /\ CL_Expr_looseBVarsBounded 0 applied` by
    (qunabbrev_tac `applied` >> irule CL_Semantics_dmApplied1_frame >> simp []) >>
  `CL_Semantics_dmLeavesOk hyp` by
    (qunabbrev_tac `hyp` >> simp [CL_Semantics_dmLeavesOk_substConst0]) >>
  `!l. MEM l (CL_Expr_fvarLeaves applied) ==>
       l = (0,CL_Expr_const CL_natName []) \/ l = (1,CL_Expr_const CL_natName []) \/ l = (2,hyp)` by
    (gen_tac >> qunabbrev_tac `applied` >> disch_tac >>
     chain CL_Semantics_divModCertApplied_mem1 [[`p`,`hyp`], [`l`], []] >>
     strip_tac >> simp [] >>
     chain CL_Semantics_dmLeavesOk_mem [[`hyp`], [`l`], []] >> strip_tac >> simp []) >>
  `CL_Expr_LeavesBounded applied` by
    (simp [CL_Expr_LeavesBounded_def] >> rpt strip_tac >>
     first_x_assum drule >> strip_tac >> simp [CL_Expr_looseBVarsBounded_def]) >>
  `LENGTH delta = 4 /\ CL_List_getD delta 3 CL_Term_instInhabitedTerm = natA /\
     CL_List_getD delta 2 CL_Term_instInhabitedTerm = natA /\
     CL_List_getD delta 1 CL_Term_instInhabitedTerm = H1a` by
    (qunabbrev_tac `delta` >> simp slots_simp) >>
  `CL_Verify_denote (FST mp) env psi 4 (CL_Expr_const CL_natName []) = SOME natA` by
    (qunabbrev_tac `natA` >>
     chain CL_Model_DmFrame_readNat [[`L`], [`env`,`mp`], [`c`,`A`,`value'`,`psi`]] >> simp []) >>
  `!rr. CL_Model_WellDenotedTy L rr natA` by
    (qunabbrev_tac `natA` >> gen_tac >> simp [CL_Model_WellDenotedTy_def] >> conj_tac >-
       fs [CL_Model_EnvModel_def] >>
     irule CL_SetTheory_IsTy_of_mem_univ >> simp [] >> qexists_tac `1` >> fs [CL_Model_DmFrame_def]) >>
  `!rr. CL_Semantics_Sat L delta rr ==>
      CL_Model_WellDenotedTy L rr (CL_Term_Term_liftN 2 H1a 0)` by
    (gen_tac >> disch_tac >>
     `L.Mem (rr 3) (CL_Semantics_interp L rho natA) /\
      L.Mem (rr 2) (CL_Semantics_interp L rho natA)` by
       (qunabbrev_tac `natA` >>
        chain CL_Model_dmSat_slots [[`L`], [`env`,`mp`], [`psi`,`delta`], [], [], [`rr`], [`rho`]] >> simp []) >>
     qpat_x_assum `!r. _ ==> _ ==> CL_Semantics_WellDenoted L r (CL_Term_Term_liftN 2 H1a 0) /\ _`
       (qspec_then `rr` mp_tac) >>
     simp [] >> strip_tac >> simp [CL_Model_WellDenotedTy_def, CL_SetTheory_IsTy_eqv]) >>
  `!k. CL_Term_Term_liftN k natA 0 = natA` by (qunabbrev_tac `natA` >> simp []) >>
  `CL_Model_CtxOk L env (FST mp) psi 4 delta applied` by
    (irule CL_Model_ctxOk_pinnedLift >> simp [] >> gen_tac >> disch_tac >>
     qpat_x_assum `!l. MEM l (CL_Expr_fvarLeaves applied) ==> _` (qspec_then `l` mp_tac) >>
     simp [] >> strip_tac >> simp [CL_Expr_fvarsBelow_def, CL_Expr_WScoped_fvarsBelow]) >>
  (* Apply the statement theorem in this context; closed heads are valuation-independent. *)
  qunabbrev_tac `applied` >> qunabbrev_tac `p` >> qunabbrev_tac `hyp` >> qunabbrev_tac `natA` >>
  chain CL_Model_dmStmtEq [[`L`], [`env`,`FF`,`mp`], [`c`,`A`,`value'`,`psi`],
    [], [], [], [], [], [`[guard]`,`lhs`,`rhs`,`proof`], [], [], [`delta`], [], [], [], [], [], [], [`r4`], []] >>
  simp []
QED
end
