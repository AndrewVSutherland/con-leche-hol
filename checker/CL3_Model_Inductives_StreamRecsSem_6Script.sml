Theory CL3_Model_Inductives_StreamRecsSem_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Model_Env_Laws CLT_Kernel_Env CLT_Term_Syntax CLT_Verify_Denote_OpenVars CLT_Kernel_Expr
  CLT_SetTheory_Derive_Pt CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Univ
  CLT_Semantics_WellDenoted CLT_Kernel_CoreDefs CLT_Kernel_Level CLT_Kernel_ExprOps CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Kernel_Inductives_IotaEq CLT_Verify_Level CLT_Verify_Denote CL3_Model_Env_Laws_1
  CL3_Model_Inductives_StreamRecsSem_1 CL3_Model_Inductives_StreamRecsSem_2
  CL3_Model_Inductives_StreamRecsSem_3 CL3_Model_Inductives_StreamRecsSem_4
  CL3_Model_Inductives_StreamRecsSem_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem recFireComparands_rhs:
  CL_recFireComparands
    (<| ctor := rl.ctor; nfields := rl.nfields; fire := rl.fire; rhs := e |> : CL_RecRule)
    cnP lps us cvjLps args rP = CL_recFireComparands rl cnP lps us cvjLps args rP
Proof
  Cases_on `(rl:CL_RecRule).fire` >> simp [CL_recFireComparands_def]
QED

(* Lean: ConLeche.Model.recRuleLaw_stored  Model_Inductives_StreamRecsSem.lean:625 *)
Theorem CL_Model_recRuleLaw_stored:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(isK:bool) (envG:CL_Env) (envS:CL_Env) (mG:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envG mG ==>
       (!(mS:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L envS mS ==>
          mS = mG ==>
          (!(psi:CL_Name -> num) (d:num) (e:CL_Expr).
             CL_Verify_denote mG envS psi d e = CL_Verify_denote mG envG psi d e) ==>
          (!(c:CL_Name) (cvj:CL_ConstantVal) (cnP:num) (cnF:num) (iT:CL_Name).
             CL_Env_findQ envS c = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) ==>
             CL_Env_findQ envG c = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT)) ==>
          (!(cvj:CL_ConstantVal).
             CL_Model_ctorTypeFamily (CL_Env_findQ envS) cvj =
               CL_Model_ctorTypeFamily (CL_Env_findQ envG) cvj) ==>
          (!(phi:CL_Name -> num) (n:CL_Name) (cvG:CL_ConstantVal) (TT:CL_Expr) (mI:num) (rP:num) (rlG:CL_RecRule) (e:CL_Expr).
             (!(us:CL_Level list).
                LENGTH us = LENGTH cvG.levelParams ==>
                (!(TS:CL_Term_Term).
                   CL_Verify_denote mG envG phi 0 (CL_Expr_instantiateLevelParams cvG.levelParams us TT) =
                     SOME TS ==>
                   (?(TG:CL_Term_Term).
                      CL_Verify_denote mG envG phi 0
                        (CL_Expr_instantiateLevelParams cvG.levelParams us cvG.type) =
                        SOME TG /\
                      (!(rho:num -> 'V) (xs:CL_Term_Term list) (rest:CL_Term_Term).
                         LENGTH xs <= mI + 1 ==>
                         CL_Model_TeleFitPA L rho TS xs rest ==>
                         (?(rest':CL_Term_Term). CL_Model_TeleFitPA L rho TG xs rest')) /\
                      (!(rho:num -> 'V) (xs:CL_Term_Term list) (rest:CL_Term_Term).
                         LENGTH xs <= mI + 1 ==>
                         CL_Model_TeleFitPA L rho TG xs rest ==>
                         (?(rest':CL_Term_Term). CL_Model_TeleFitPA L rho TS xs rest')) /\
                      (!(rho:num -> 'V) (ws:CL_Term_Term list) (restS:CL_Term_Term) (restG:CL_Term_Term).
                         LENGTH ws = mI + 1 ==>
                         CL_Model_TeleFitPA L rho TS ws restS ==>
                         CL_Model_TeleFitPA L rho TG ws restG ==>
                         (!(pre:CL_Expr list) (idx:CL_Expr list) (rest:CL_Expr) (body:CL_Expr) (u:CL_Level).
                            CL_Expr_stripPis rP (CL_Expr_instantiateLevelParams cvG.levelParams us cvG.type) =
                              SOME (pre, rest) ==>
                            CL_Expr_stripPis (mI - rP + 1) rest = SOME (idx, body) ==>
                            CL_motiveLevelQ pre (mI - rP) body = SOME u ==>
                            L.Mem (CL_Semantics_interp L rho restG)
                              (CL_SetTheory_univ L (CL_Level_eval phi u))) ==>
                         (!(pre:CL_Expr list) (idx:CL_Expr list) (rest:CL_Expr) (body:CL_Expr) (u:CL_Level).
                            CL_Expr_stripPis rP (CL_Expr_instantiateLevelParams cvG.levelParams us TT) =
                              SOME (pre, rest) ==>
                            CL_Expr_stripPis (mI - rP + 1) rest = SOME (idx, body) ==>
                            CL_motiveLevelQ pre (mI - rP) body = SOME u ==>
                            L.Mem (CL_Semantics_interp L rho restS)
                              (CL_SetTheory_univ L (CL_Level_eval phi u))))))) ==>
             (!(us:CL_Level list).
                LENGTH us = LENGTH cvG.levelParams ==>
                (!(RaG:CL_Term_Term).
                   CL_Verify_denote mG envG phi 0
                     (CL_Expr_instantiateLevelParams cvG.levelParams us rlG.rhs) =
                     SOME RaG ==>
                   (?(RaS:CL_Term_Term).
                      CL_Verify_denote mG envG phi 0 (CL_Expr_instantiateLevelParams cvG.levelParams us e) =
                        SOME RaS /\
                      (!(rho:num -> 'V).
                         CL_Semantics_WellDenoted L rho RaS /\
                         CL_Semantics_interp L rho RaS = CL_Semantics_interp L rho RaG)))) ==>
             CL_Model_RecRuleLaw L envG mG phi n cvG mI rP isK rlG ==>
             CL_Model_RecRuleLaw L envS mS phi n
               (<| name := cvG.name ; levelParams := cvG.levelParams ; type := TT |> : CL_ConstantVal)
               mI
               rP
               isK
               (<| ctor := rlG.ctor ; nfields := rlG.nfields ; fire := rlG.fire ; rhs := e |> : CL_RecRule))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> disch_then SUBST_ALL_TAC >>
  ntac 3 disch_tac >> rpt gen_tac >> ntac 3 disch_tac >>
  qpat_x_assum `CL_Model_RecRuleLaw _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_RecRuleLaw_def]) >>
  sg `!cvj us. CL_Model_FamNZ L mG envS phi cvj us =
                CL_Model_FamNZ L mG envG phi cvj us`
  >- (asm_simp_tac (srw_ss()) [CL_Model_FamNZ_def]) >>
  rewrite_tac [CL_Model_RecRuleLaw_def] >>
  conj_tac >- asm_rewrite_tac [] >>
  conj_tac >- (
    asm_simp_tac (srw_ss()) [recFireComparands_rhs] >>
    rpt (gen_tac ORELSE disch_tac) >>
    qpat_x_assum `!us. LENGTH us = _ ==> ?Ra. _`
      (qspec_then `us` mp_tac) >> asm_rewrite_tac [] >> strip_tac >>
    qpat_x_assum `!us. LENGTH us = _ ==> !RaG.
      CL_Verify_denote _ _ _ _ (CL_Expr_instantiateLevelParams _ us (rr:CL_RecRule).rhs) = SOME RaG ==> _`
      (qspec_then `us` mp_tac) >> asm_rewrite_tac [] >>
    disch_then (qspec_then `Ra` mp_tac) >> asm_rewrite_tac [] >> strip_tac >>
    qexists_tac `RaS` >> conj_tac >- asm_rewrite_tac [] >>
    conj_tac >- (gen_tac >> asm_rewrite_tac []) >>
    conj_tac
    >- (rpt (gen_tac ORELSE disch_tac) >>
        qpat_x_assum `!lvls pins. _` (qspecl_then [`lvls`,`pins`] mp_tac) >>
        asm_rewrite_tac [] >> disch_then (qspec_then `i` mp_tac) >>
        asm_rewrite_tac [] >> strip_tac >>
        qexists_tac `vpa` >> asm_rewrite_tac [] >>
        rpt (gen_tac ORELSE disch_tac) >>
        qpat_x_assum `!us. LENGTH us = _ ==> !TS. _ ==> ?TG. _ /\
        (!rho xs rest. LENGTH xs <= _ ==> CL_Model_TeleFitPA _ rho TS xs rest ==> _) /\ _`
      (qspec_then `us` mp_tac) >> asm_rewrite_tac [] >>
    disch_then (qspec_then `TVa` mp_tac) >> asm_rewrite_tac [] >> strip_tac >>
        `LENGTH zs <= mI + 1` by decide_tac >>
        qpat_x_assum `!rho xs rest. LENGTH xs <= _ ==> CL_Model_TeleFitPA _ _ TVa _ _ ==> _`
          (qspecl_then [`rho`,`zs`,`restR`] mp_tac) >> asm_rewrite_tac [] >>
        strip_tac >> metis_tac []) >>
    rpt (gen_tac ORELSE disch_tac) >>
    qpat_x_assum `!us. LENGTH us = _ ==> !TS. _ ==> ?TG. _ /\
        (!rho xs rest. LENGTH xs <= _ ==> CL_Model_TeleFitPA _ rho TS xs rest ==> _) /\ _`
      (qspec_then `us` mp_tac) >> asm_rewrite_tac [] >>
    disch_then (qspec_then `TVa` mp_tac) >> asm_rewrite_tac [] >> strip_tac >>
    qpat_x_assum `!rho xs rest. LENGTH xs <= _ ==> CL_Model_TeleFitPA _ _ TVa _ _ ==> _`
      (qspecl_then [`rho`,`xs ++ [CL_Term_Term_mkAppN
        (mG rlG.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys]`,`restR`] mp_tac) >>
    asm_simp_tac (srw_ss()) [] >> strip_tac >>
    qpat_x_assum `!cvj cnP cnF iT. _ ==> !usj rho xs ys TVa TVja restR restC. _`
      (qspecl_then [`cvj`,`cnP`,`cnF`,`iT`] mp_tac) >>
    impl_tac >- metis_tac [] >>
    disch_then (qspecl_then [`usj`,`rho`,`xs`,`ys`,`TG`,`TVja`,`rest'`,`restC`] mp_tac) >>
    asm_rewrite_tac [] >> strip_tac >>
    conj_tac >- metis_tac [CL_Model_interp_mkAppN_head_congr] >>
    metis_tac [CL_Model_wellDenoted_mkAppN_head_congr]) >>
  conj_tac >- (
    asm_simp_tac (srw_ss()) [CL_Model_RecRuleExtra_def, recFireComparands_rhs] >>
    rpt (gen_tac ORELSE disch_tac) >>
    qpat_x_assum `!us. LENGTH us = _ ==> !TS. _ ==> ?TG. _ /\
        (!rho xs rest. LENGTH xs <= _ ==> CL_Model_TeleFitPA _ rho TS xs rest ==> _) /\ _`
      (qspec_then `us` mp_tac) >> asm_rewrite_tac [] >>
    disch_then (qspec_then `TVa` mp_tac) >> asm_rewrite_tac [] >> strip_tac >>
    qpat_x_assum `CL_Model_RecRuleExtra _ _ _ _ _ _ _ _ _ _`
      (qspec_then `us` mp_tac o REWRITE_RULE [CL_Model_RecRuleExtra_def]) >>
    asm_rewrite_tac [] >> disch_then (qspec_then `TG` mp_tac) >>
    asm_rewrite_tac [] >> strip_tac >>
    sg `!rho xs a restR. LENGTH xs = mI ==>
            CL_Model_TeleFitPA L rho TVa (xs ++ [a]) restR ==>
            ?r. CL_Model_TeleFitPA L rho TG (xs ++ [a]) r`
    >- (rpt (gen_tac ORELSE disch_tac) >>
        qpat_x_assum `!rho xs rest. LENGTH xs <= _ ==> CL_Model_TeleFitPA _ _ TVa _ _ ==> _`
          (qspecl_then [`rho`,`xs ++ [a]`,`restR`] mp_tac) >>
        asm_simp_tac (srw_ss()) []) >>
    conj_tac
    >- (disch_tac >> qpat_x_assum `isK ==> _` mp_tac >> asm_rewrite_tac [] >> strip_tac >>
        conj_tac >- asm_rewrite_tac [] >>
        qpat_x_assum `!us. LENGTH us = _ ==> ?Ra. _`
          (qspec_then `us` mp_tac) >> asm_rewrite_tac [] >> strip_tac >>
        qpat_x_assum `!us. LENGTH us = _ ==> !RaG.
          CL_Verify_denote _ _ _ _ (CL_Expr_instantiateLevelParams _ us (rr:CL_RecRule).rhs) = SOME RaG ==> _`
          (qspec_then `us` mp_tac) >> asm_rewrite_tac [] >>
        disch_then (qspec_then `Ra` mp_tac) >> asm_rewrite_tac [] >> strip_tac >>
        rpt (gen_tac ORELSE disch_tac) >>
        `Ra' = RaS` by metis_tac [SOME_11] >>
        qpat_x_assum `!rho xs a restR. LENGTH xs = _ ==> CL_Model_TeleFitPA _ _ TVa _ _ ==> _`
          (qspecl_then [`rho`,`xs`,`a`,`restR`] mp_tac) >> asm_rewrite_tac [] >> strip_tac >>
        qpat_x_assum `!Ra. _ ==> !rho xs a restR. _` (qspec_then `Ra` mp_tac) >>
        asm_rewrite_tac [] >> disch_then (qspecl_then [`rho`,`xs`,`a`,`r`] mp_tac) >>
        asm_rewrite_tac [] >> strip_tac >>
        conj_tac >- metis_tac [CL_Model_interp_mkAppN_head_congr] >>
        metis_tac [CL_Model_wellDenoted_mkAppN_head_congr]) >>
    rpt (gen_tac ORELSE disch_tac) >>
    qpat_x_assum `!cvj cnP cnF iT. _ ==> IS_SOME _ /\ _`
      (qspecl_then [`cvj`,`cnP`,`cnF`,`iT`] mp_tac) >>
    impl_tac >- metis_tac [] >> strip_tac >>
    conj_tac >- asm_rewrite_tac [] >>
    disch_tac >> qpat_x_assum `~isK ==> _` mp_tac >> asm_rewrite_tac [] >> strip_tac >>
    conj_tac
    >- (rpt (gen_tac ORELSE disch_tac) >>
        qpat_x_assum `!rho xs a restR. LENGTH xs = _ ==> CL_Model_TeleFitPA _ _ TVa _ _ ==> _`
          (qspecl_then [`rho`,`xs`,`a`,`restR`] mp_tac) >> asm_rewrite_tac [] >> strip_tac >>
        qpat_x_assum `_ ==> !rho xs a restR. _ ==> _ ==> CL_Semantics_interp _ _ a <> _`
          mp_tac >> asm_rewrite_tac [] >>
        disch_then (qspecl_then [`rho`,`xs`,`a`,`r`] mp_tac) >> asm_rewrite_tac []) >>
    conj_tac
    >- (rpt (gen_tac ORELSE disch_tac) >>
        qpat_x_assum `!rho xs a restR. LENGTH xs = _ ==> CL_Model_TeleFitPA _ _ TVa _ _ ==> _`
          (qspecl_then [`rho`,`xs`,`CL_Term_Term_mkAppN
             (mG rlG.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys`,`restR`] mp_tac) >>
        asm_rewrite_tac [] >> strip_tac >>
        qpat_x_assum `CL_Model_FamNZ _ _ _ _ _ _ ==> !usj. _` mp_tac >> asm_rewrite_tac [] >>
        disch_then (qspec_then `usj` mp_tac) >> asm_rewrite_tac [] >>
        disch_then (qspec_then `TVja` mp_tac) >> asm_rewrite_tac [] >>
        disch_then (qspecl_then [`rho`,`xs`,`ys`,`r`,`restC`] mp_tac) >>
        asm_rewrite_tac []) >>
    rpt (gen_tac ORELSE disch_tac) >>
    qpat_x_assum `!usj. LENGTH usj = _ ==> _ ==> !TVja. _`
      (qspec_then `usj` mp_tac) >> asm_rewrite_tac [] >>
    disch_then (qspec_then `TVja` mp_tac) >> asm_rewrite_tac [] >> strip_tac >>
    conj_tac
    >- (rpt (gen_tac ORELSE disch_tac) >>
        qpat_x_assum `!rho xs a restR. LENGTH xs = _ ==> CL_Model_TeleFitPA _ _ TVa _ _ ==> _`
          (qspecl_then [`rho`,`xs`,`a`,`restR`] mp_tac) >> asm_rewrite_tac [] >> strip_tac >>
        qpat_x_assum `!rho xs a restR. _ ==> _ ==> _ ==> !ys restC. _`
          (qspecl_then [`rho`,`xs`,`a`,`r`] mp_tac) >> asm_rewrite_tac [] >>
        disch_then (qspecl_then [`ys`,`restC`] mp_tac) >> asm_rewrite_tac []) >>
    rpt (gen_tac ORELSE disch_tac) >>
    qpat_x_assum `!rho xs a restR. LENGTH xs = _ ==> CL_Model_TeleFitPA _ _ TVa _ _ ==> _`
      (qspecl_then [`rho`,`xs`,`CL_Term_Term_mkAppN
         (mG rlG.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys`,`restR`] mp_tac) >>
    asm_rewrite_tac [] >> strip_tac >>
    qpat_x_assum `!rho xs ys restR restC. _`
      (qspecl_then [`rho`,`xs`,`ys`,`r`,`restC`] mp_tac) >> asm_rewrite_tac []) >>
  qspec_then `L` mp_tac CL_Model_recRuleFit_stored >> asm_rewrite_tac [] >>
  disch_then (qspecl_then [`envG`,`envS`,`mG`] mp_tac) >> asm_rewrite_tac [] >>
  disch_then (qspec_then `mG` mp_tac) >> asm_rewrite_tac [] >>
  disch_then (qspecl_then [`phi`,`cvG`,`TT`,`mI`,`rP`,`rlG`,`e`] mp_tac) >>
  asm_rewrite_tac []
QED
