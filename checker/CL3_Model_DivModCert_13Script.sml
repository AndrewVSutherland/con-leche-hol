Theory CL3_Model_DivModCert_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_EvalLemmas CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Basis_Names CLT_Term_Syntax
  CLT3_Kernel_NatOpPinSet CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs
  CLT3_Kernel_Env CLT_Semantics_WellDenoted CLT_Kernel_ExprOps CLT_Term_Subst CLT3_Kernel_Checker
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT3_Kernel_CoreDefs CLT_Verify_Shift CLT_Verify_Denote
  CLT_Verify_InferLeaves CL3_Verify_EnvGuards_1 CL3_Verify_DivModInv_1 CL3_Model_Claims_1 CL3_Kernel_Checker_1
  CL3_Kernel_CoreDefs_1 CL3_Kernel_TypeChecker_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2
  CL3_Semantics_DivModEval_1 CL3_Model_Env_Laws_1 CL3_Model_Tiers_1 CL3_Model_Tiers_2 CL3_Model_Tiers_3
  CL3_Kernel_CheckerBase_1 CL3_Model_DivMod_1 CL3_Model_DivMod_2 CL3_Model_DivModCert_1 CL3_Model_DivModCert_2
  CL3_Model_DivModCert_3 CL3_Model_DivModCert_4 CL3_Model_DivModCert_5 CL3_Model_DivModCert_6
  CL3_Model_DivModCert_7 CL3_Model_DivModCert_8 CL3_Model_DivModCert_9 CL3_Model_DivModCert_10
  CL3_Model_DivModCert_11 CL3_Model_DivModCert_12
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem divmod_runs_cons[local]:
  CL_CertRuns P (st::sts) prs <=>
  ?pr rest. prs = pr::rest /\ P st pr /\ CL_CertRuns P sts rest
Proof
  simp [Once CL_CertRuns_cases] >> metis_tac []
QED

val name_defs =
  [CL_natDivName_def, CL_natModName_def, CL_natGcdName_def,
   CL_natLandName_def, CL_natLorName_def, CL_natXorName_def,
   CL_natShiftLeftName_def, CL_natShiftRightName_def,
   CL_natPredName_def, CL_natAddName_def, CL_natSubName_def,
   CL_natMulName_def, CL_natPowName_def, CL_natBeqName_def,
   CL_natBleName_def, CL_natZeroName_def, CL_natSuccName_def,
   CL_natName_def];
val names = map (lhs o concl) name_defs;
val name_neqs = List.concat (map (fn l =>
  List.mapPartial (fn r => if aconv l r then NONE else
    SOME (EQT_ELIM (SIMP_CONV (srw_ss ()) (CL_Str_11::name_defs)
                       (mk_neg (mk_eq (l,r)))))) names) names);

val name_proj = [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def];
val known = FIRST_ASSUM (fn th => ACCEPT_TAC th ORELSE
  FIRST (map ACCEPT_TAC (CONJUNCTS th)));

(* The generated statements interleave their parameters with premises. *)
fun use_rule args th ttac (g as (asl,_)) =
  let
    fun specialize qs th =
      if is_imp (concl th) then
        let val premise = fst (dest_imp (concl th))
            val proof = TAC_PROOF ((asl,premise), known ORELSE (simp name_proj >> TRY known >> NO_TAC))
        in specialize qs (MP th proof) end
      else case qs of [] => th
                    | q::rest => specialize rest (Q.SPEC q th)
  in ttac (specialize args th) g end;

Theorem divmod_imp_swap[local]:
  (p ==> q ==> r) <=> (q ==> p ==> r)
Proof
  metis_tac []
QED

val swap_imp = REWR_CONV divmod_imp_swap;
val cert_first1 = CONV_RULE (STRIP_QUANT_CONV swap_imp);
val cert_first2 = CONV_RULE
  (STRIP_QUANT_CONV (RAND_CONV swap_imp THENC swap_imp));
val clause_simps =
  [CL_Model_dmNatFrag_def, CL_Model_dmBinNames_def, CL_Model_dmUnNames_def,
   CL_natOpDeps_def, CL_Semantics_dmEvalV_def, CL_Model_dmLeaf_def] @ name_neqs;

val solve_clause = FIRST_ASSUM (fn rule =>
  if is_forall (concl rule) andalso
     same_const (fst (strip_comb (fst (dest_imp (snd (strip_forall (concl rule)))))))
       ``CL_CertRunFacts``
  then FIRST_ASSUM (fn fact => mp_tac (MATCH_MP rule fact) >>
                               simp clause_simps >> NO_TAC)
  else NO_TAC);

(* Lean: ConLeche.Model.divMod_install  Model_DivModCert.lean:1966 *)
Theorem CL_Model_divMod_install:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (FF:num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(phi:CL_Name -> num).
          CL_Model_DivMod L env (FST mp) phi ==>
          CL_Model_EqLaw L env (FST mp) ==>
          (!(d:num) (e:CL_Expr) (t:CL_Expr).
             CL_inferTypeCore CL_CheckMode_verified F env FF d e = CL_Except_ok t ==>
             CL_Expr_WScoped d e ==>
             CL_Expr_looseBVarsBounded 0 e ==>
             CL_Expr_LeavesBounded e ==>
             (?(ea:CL_Term_Term). CL_Verify_denote (FST mp) env phi d e = SOME ea)) ==>
          CL_Model_InferReads L env (FST mp) phi FF ==>
          CL_Model_InferClaim L env (FST mp) phi FF ==>
          CL_Model_DefEqClaim L env (FST mp) phi FF ==>
          (!(c:CL_Name) (lps:CL_Name list) (type':CL_Expr) (value':CL_Expr) (hint:CL_ReducibilityHint).
             MEM c CL_natDivModNames ==>
             CL_Env_findQ env c = NONE ==>
             CL_divModEnvGuard
               <| consts := (CL_ConstantInfo_defnInfo
                             (<| name := c ; levelParams := lps ; type := type' |> : CL_ConstantVal)
                             value'
                             hint ::
                             env.consts) ;
                  tables := env.tables |>
               c ==>
             (!(ps:CL_NatOpPinSet).
                CL_checkDivModCerts_CheckM (CL_fueledOps CL_CheckMode_verified FF) env c value'
                  (CL_divModCertStmts c)
                  (CL_divModCertProofs ps c) =
                  CL_Except_ok T ==>
                (!(A:(CL_Name -> num) -> CL_Term_Term) (Ta:(CL_Name -> num) -> CL_Term_Term).
                   (!(psi:CL_Name -> num). CL_Verify_denote (FST mp) env psi 0 value' = SOME (A psi)) ==>
                   (!(psi:CL_Name -> num) (k:num). CL_Term_Term_liftN 1 (A psi) k = A psi) ==>
                   ~CL_Expr_hasFvar value' ==>
                   CL_Expr_looseBVarsBounded 0 value' ==>
                   (!(psi:CL_Name -> num). CL_Verify_denote (FST mp) env psi 0 type' = SOME (Ta psi)) ==>
                   (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (Ta psi)) ==>
                   (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (A psi)) ==>
                   (!(psi:CL_Name -> num) (rho:num -> 'V).
                      L.Mem (CL_Semantics_interp L rho (A psi)) (CL_Semantics_interp L rho (Ta psi))) ==>
                   (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
                      CL_Model_EnvModel L
                        <| consts := (CL_ConstantInfo_defnInfo
                                      (<| name := c ; levelParams := lps ; type := type' |> : CL_ConstantVal)
                                      value'
                                      hint ::
                                      env.consts) ;
                           tables := env.tables |>
                        m2 ==>
                      m2 = CL_Verify_acvalWith (FST mp) c A ==>
                      CL_Model_DivMod L
                        <| consts := (CL_ConstantInfo_defnInfo
                                      (<| name := c ; levelParams := lps ; type := type' |> : CL_ConstantVal)
                                      value'
                                      hint ::
                                      env.consts) ;
                           tables := env.tables |>
                        m2
                        phi))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  PURE_REWRITE_TAC [CL_Model_DivMod_def] >>
  qx_gen_tac `cq` >> disch_tac >> qx_gen_tac `ci` >> disch_tac >>
  Cases_on `cq = c`
  >- (qpat_x_assum `cq = c` SUBST_ALL_TAC >>
      drule CL_divModEnvGuard_inv >> strip_tac >>
      use_rule
        [`L`, `env`, `mp`,
         `CL_ConstantInfo_defnInfo <|name := c; levelParams := lps; type := type'|> value' hint`,
         `c`] CL_Model_natOpDepsOk_install assume_tac >>
      conj_tac >- known >> conj_tac >- known >>
      use_rule [`L`, `env`, `mp`, `c`, `lps`, `type'`, `value'`, `hint`, `A`, `Ta`, `phi`]
        CL_Model_dmFrame_of assume_tac >>
      drule CL_checkDivModCerts_inv >> disch_tac >>
      qpat_x_assum `m2 = _` SUBST_ALL_TAC >>
      `CL_natName <> c` by (drule CL_natDivModNames_ne_env >> metis_tac []) >>
      simp [CL_Verify_acvalWith_ne] >>
      rpt (gen_tac ORELSE disch_tac) >>
      use_rule [`L`, `env`, `FF`, `mp`, `c`, `A`, `value'`, `phi`, `rho`, `x`, `y`]
        CL_Model_dmClause1 (assume_tac o cert_first1) >>
      use_rule [`L`, `env`, `FF`, `mp`, `c`, `A`, `value'`, `phi`, `rho`, `x`, `y`]
        CL_Model_dmClause2 (assume_tac o cert_first2) >>
      qpat_x_assum `MEM c CL_natDivModNames`
        (strip_assume_tac o SIMP_RULE (srw_ss ()) [CL_natDivModNames_def]) >>
      qpat_x_assum `c = _` SUBST_ALL_TAC >>
      qpat_x_assum `CL_CertRuns _ _ _`
        (assume_tac o SIMP_RULE (srw_ss ()) (CL_divModCertStmts_def::LET_THM::name_neqs)) >>
      rpt (qpat_x_assum `CL_CertRuns _ (_::_) _`
        (strip_assume_tac o REWRITE_RULE [divmod_runs_cons])) >>
      simp (CL_Semantics_DivModClausesV_def::LET_THM::name_neqs) >>
      rpt conj_tac >> solve_clause)
  >- (use_rule
        [`L`, `env`,
         `FST (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`,
         `phi`,
         `CL_ConstantInfo_defnInfo <|name := c; levelParams := lps; type := type'|> value' hint`,
         `A`, `m2`, `cq`, `ci`] CL_Model_divMod_entry_cons
        (ACCEPT_TAC o SIMP_RULE (srw_ss ()) name_proj))
QED
