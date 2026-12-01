Theory CL3_Model_Inductives_GenClsData_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_StructParts CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Env_Laws CLT_Semantics_Interp
  CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote_VClosed CL_Model_Rules_RedSoundKit_3 CLT3_Kernel_Env
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Env CLT_Kernel_Expr CLT_Model_Env_EnvModel CLT3_Kernel_FEnv
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_GenRec CLT3_Cached_Decls CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Inductives_Positivity
  CLT_Verify_Denote_OpenVars CLT_Kernel_CoreDefs CLT_Verify_Inductives_NestedRead CL_Verify_Denote_IndFrame_1
  CLT_Kernel_ExprOps CL_Verify_InstSpine_1 CL_Verify_Denote_ErasedEq_1 CL_Verify_Subst_1 CLT_Term_Subst
  CL_Verify_Shift_2 CL_Model_Env_EnvModel_1 CL_Verify_Denote_Lemmas_1 CLT_Verify_Level CLT_Verify_Shift
  CLT_Verify_Denote CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10
  CL3_Model_Inductives_BlockRecData_11 CL3_Model_Inductives_BlockRecData_12
  CL3_Model_Inductives_BlockRecData_13 CL3_Model_Inductives_BlockRecData_14
  CL3_Model_Inductives_BlockRecData_15 CL3_Model_Inductives_BlockRecData_16
  CL3_Model_Inductives_BlockRecData_17 CL3_Model_Inductives_BlockRecData_18 CL3_Model_Inductives_BlockRecMem_1
  CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4
  CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11 CL3_Model_Inductives_BlockRecPreRun_12
  CL3_Model_Inductives_BlockRecPreRun_13 CL3_Model_Inductives_BlockRecPreRun_14
  CL3_Model_Inductives_BlockRecPreRun_15 CL3_Model_Inductives_BlockRecPreRun_16
  CL3_Model_Inductives_BlockRecPreRun_17 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Inductives_GenRecPre_1 CL3_Model_Inductives_GenRecPre_2 CL3_Model_Inductives_GenRecPre_3
  CL3_Model_Inductives_GenRecPre_4 CL3_Model_Inductives_GenRecPre_5 CL3_Model_Inductives_GenRecPre_6
  CL3_Model_Inductives_GenRecPre_7 CL3_Model_Inductives_GenRecPre_8 CL3_Model_Inductives_GenRecPre_9
  CL3_Model_Inductives_GenRecPre_10 CL3_Model_Inductives_GenRecPre_11 CL3_Model_Inductives_GenRecPre_12
  CL3_Model_Inductives_GenRecPre_13 CL3_Model_Inductives_GenRecPre_14 CL3_Model_Inductives_TargetClasses_1
  CL3_Model_Inductives_TargetClasses_2 CL3_Model_Inductives_TargetClasses_3
  CL3_Model_Inductives_TargetClasses_4 CL3_Model_Inductives_TargetClasses_5
  CL3_Model_Inductives_TargetClasses_6 CL3_Model_Inductives_TargetClasses_7
  CL3_Model_Inductives_TargetClasses_8 CL3_Model_Inductives_TargetIhData_1 CL3_Model_Inductives_TargetIhData_2
  CL3_Model_Inductives_TargetRuleData_1 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_Inductives_GenClsSem_1 CL3_Model_Inductives_GenClsSem_2
  CL3_Model_Inductives_GenClsSem_3 CL3_Model_Inductives_GenClsSem_4 CL3_Model_Inductives_GenClsSem_5
  CL3_Model_Inductives_GenClsSem_6 CL3_Model_Inductives_GenClsSem_7 CL3_Model_Inductives_GenClsSem_8
  CL3_Model_Inductives_GenClsSem_9 CL3_Model_Inductives_GenClsSem_10 CL3_Model_Inductives_GenClsSem_11
  CL3_Model_Inductives_GenClsSem_12 CL3_Model_Inductives_GenRecRules_1 CL3_Model_Inductives_GenRecRules_2
  CL3_Model_Inductives_GenRecRules_3 CL3_Model_Inductives_GenRecRules_4 CL3_Model_Inductives_GenRecRules_5
  CL3_Model_Inductives_GenRecRules_6 CL3_Model_Inductives_GenRecRules_7 CL3_Model_Inductives_GenRecRules_8
  CL3_Model_Inductives_GenRecRules_9 CL3_Model_Inductives_GenRecRules_10 CL3_Model_Inductives_GenRecRules_11
  CL3_Model_Inductives_GenRecRules_12 CL3_Model_Inductives_GenRecRules_13 CL3_Model_Inductives_GenRecRules_14
  CL3_Model_Inductives_GenRecRules_15 CL3_Model_Inductives_GenRecRules_16 CL3_Model_Inductives_GenRecRules_17
  CL3_Model_Inductives_GenRecRules_18 CL3_Model_Inductives_GenRecRules_19 CL3_Model_Inductives_GenRecRules_20
  CL3_Model_Inductives_GenRecRules_21 CL3_Model_Inductives_GenRecRules_22 CL3_Model_Inductives_GenRecRules_23
  CL3_Model_Inductives_GenRecRules_24 CL3_Model_Inductives_GenRecRules_25 CL3_Model_Inductives_GenRecRules_26
  CL3_Model_Inductives_GenRecRules_27 CL3_Model_Inductives_GenRecRules_28
  CL3_Model_Inductives_BlockStageCtors_1 CL3_Model_Inductives_BlockStageCtors_2
  CL3_Model_Inductives_BlockStageCtors_3 CL3_Model_Inductives_BlockStageCtors_4
  CL3_Model_Inductives_BlockDatum_1 CL3_Model_Inductives_BlockDatum_2 CL3_Model_Inductives_BlockDatum_3
  CL3_Model_Inductives_BlockDatum_4 CL3_Model_Inductives_BlockDatum_5 CL3_Model_Inductives_TargetOutRows_1
  CL3_Model_Inductives_TargetOutRows_2 CL3_Model_Inductives_ContInst_1 CL3_Model_Inductives_ContInst_2
  CL3_Model_Inductives_ContInst_3 CL3_Model_Inductives_ContInst_4 CL3_Model_Cover_1 CL3_Model_Cover_2
  CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Model_Inductives_ContN2_1
  CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4
  CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7
  CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10
  CL3_Model_Inductives_BlockDeclRun_1 CL3_Model_Inductives_BlockDeclRun_2 CL3_Model_Inductives_BlockDeclRun_3
  CL3_Model_Inductives_BlockDeclRun_4 CL3_Model_Inductives_BlockAssembly_1 CL3_Model_Inductives_BlockAssembly_2
  CL3_Model_Inductives_BlockAssembly_3 CL3_Model_Inductives_BlockAssembly_4
  CL3_Model_Inductives_BlockAssembly_5 CL3_Model_Inductives_BlockAssembly_6
  CL3_Model_Inductives_BlockAssembly_7 CL3_Model_Inductives_BlockAssembly_8
  CL3_Model_Inductives_BlockAssembly_9 CL3_Model_IndOpenRev_1 CL3_Model_IndOpenRev_2
  CL3_Verify_Denote_TeleOpen_1 CL3_Verify_Inductives_RecCheckRun_1 CL3_Verify_Inductives_RecCheckRun_2
  CL3_Kernel_ExprOps_1 CL3_Kernel_ExprOps_2 CL3_Verify_Inductives_BlockRecRun_1
  CL3_Verify_Inductives_BlockRecRun_2 CL3_Model_Inductives_NestedRecPins_1 CL3_Model_Inductives_NestedRecPins_2
  CL3_Model_Levels_1 CL3_Model_Levels_2 CL3_Model_Inductives_BlockRecRule_1 CL3_Model_IndPinGrade_1
  CL3_Model_Inductives_GenRecPins_1 CL3_Model_Inductives_GenRecPins_2 CL3_Model_Inductives_GenRecPins_3
  CL3_Model_Inductives_GenRecPins_4 CL3_Model_IndSubst_1 CL3_Model_IndSubst_2
  CL3_Verify_Inductives_TargetAuxFire_1 CL3_Verify_Inductives_TargetAuxFire_2
  CL3_Verify_Inductives_TargetAuxFire_3 CL3_Verify_Inductives_TargetAuxFire_4
  CL3_Verify_Inductives_TargetAuxFire_5 CL3_Verify_Inductives_TargetAuxFire_6 CL3_Model_IndFrame_1
  CL3_Model_IndFrame_2 CL3_Model_Inductives_GenClsData_1 CL3_Model_Inductives_GenClsData_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem out_pin_getD:
  !xs i d. i < LENGTH xs ==> CL_List_getD xs i d = EL i xs
Proof
  simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def]
QED

Theorem out_pin_getD_mem:
  !xs i d. i < LENGTH xs ==> MEM (CL_List_getD xs i d) xs
Proof
  simp [out_pin_getD, EL_MEM]
QED

Theorem out_pin_round:
  !os k p y D.
    LENGTH os = k /\
    (!i x. oEL i os = SOME x ==> ?ty. x = CL_Expr_fvar i ty) /\
    p = CL_Expr_abstractRange y 0 k 0 /\
    CL_Expr_WScoped D y /\ CL_Expr_looseBVarsBounded 0 y /\
    ~CL_Expr_hasFvar p ==>
    CL_Expr_ErasedEq (CL_Expr_instSpine os (k - 1) p) y
Proof
  rpt gen_tac >> strip_tac >>
  `!i. i < LENGTH os ==> ?ty. EL i os = CL_Expr_fvar i ty` by
    (rpt strip_tac >> first_x_assum (qspecl_then [`i`,`EL i os`] mp_tac) >>
     simp [oEL_THM] >> metis_tac []) >>
  `CL_Expr_WScoped k y` by metis_tac [CL_WScoped_of_abstractRange_noFvar] >>
  qspecl_then [`os`] mp_tac CL_instSeq_abstractRange_open >>
  simp [CL_Expr_instSpine_eq_instSeq] >> disch_then (qspecl_then [`y`,`0`] mp_tac) >>
  simp [] >> metis_tac [CL_Expr_fvarLeaves_lt_of_wscoped]
QED

(* Supply arguments to the curried lemmas without simplifying away binders. *)
fun out_pin_apply th args tt =
  if boolSyntax.is_imp (concl th) then
    mp_tac th >> impl_tac >- simp [TAKE_LENGTH_ID_rwt] >>
    disch_then (fn h => out_pin_apply h args tt)
  else
    case args of
      [] => tt th
    | a :: rest => out_pin_apply (Q.SPEC a th) rest tt;

Theorem out_pin_sem:
  !(L:'V CL_SetTheory_ops) env ac phi ks us k os p w.
    CL_SetTheory L /\ CL_Model_EnvModel L env ac /\ LENGTH os = k /\
    (!i x. oEL i os = SOME x ==> ?ty. x = CL_Expr_fvar i ty) /\
    (!x. MEM x os ==> CL_Expr_WScoped k x) /\
    ~CL_Expr_hasFvar p /\ CL_Expr_looseBVarsBounded k p /\
    CL_Verify_denote ac env (CL_Level_substFn phi ks us) k
      (CL_Expr_instSpine os (k - 1) p) = SOME w ==>
    ?vp. CL_Verify_denote ac env phi k
           (CL_Verify_openRev 0 k (CL_Expr_instantiateLevelParams ks us p)) = SOME vp /\
         !rho zs. LENGTH zs = k ==>
          CL_Semantics_interp L rho (CL_Term_Term_instRevChain zs vp) =
          CL_Semantics_interp L (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) zs) rho) w
Proof
  rpt gen_tac >> strip_tac >>
  `!n psi t. CL_Term_Term_liftN 1 (ac n psi) t = ac n psi` by
    (rpt gen_tac >>
     qspecl_then [`L`,`env`,`ac`,`n`,`psi`,`t`] mp_tac CL_Model_EnvModel_acval_closed >> simp []) >>
  `!n psi. CL_Term_Term_Closed (ac n psi)` by fs [CL_Model_EnvModel_def] >>
  `!n psi a t. CL_Term_Term_inst (ac n psi) a t = ac n psi` by
    (rpt gen_tac >> qspec_then `ac n psi` mp_tac CL_Model_AVExprSubst_inst_eq_self_of_closed >> simp []) >>
  `CL_Model_AcvalParamsAt env ac` by
    fs [CL_Model_AcvalParamsAt_def, CL_Model_EnvModel_def] >>
  `!x. MEM x os ==> CL_Expr_looseBVarsBounded 0 x` by
    (rpt strip_tac >> fs [MEM_EL] >>
     `oEL n os = SOME (EL n os)` by simp [oEL_THM] >>
     res_tac >> gvs [CL_Expr_looseBVarsBounded_def]) >>
  qabbrev_tac `psi = CL_Level_substFn phi ks us` >>
  out_pin_apply CL_Model_pinOpenRevReads [`ac`,`env`,`psi`,`k`,`0`,`os`,`p`,`w`] strip_assume_tac >>
  qexists_tac `vpa` >> conj_tac
  >- fs [CL_openRev_instantiateLevelParams, CL_Model_denote_instLevels, Abbr `psi`] >>
  rpt strip_tac >>
  out_pin_apply CL_Model_pinCross
    [`ac`,`env`,`psi`,`k`,`0`,`w`,`os`,`p`,`vpa`,`zs`,`zs`,`k`] strip_assume_tac >>
  gvs [] >>
  qpat_x_assum `CL_Term_Term_instSeq _ _ _ = CL_Term_Term_instRevChain _ _`
    (ONCE_REWRITE_TAC o single o GSYM) >>
  out_pin_apply CL_Model_interp_instSeq [`L`,`zs`,`w`,`rho`] mp_tac >>
  simp [CL_Model_chain_eq_consList]
QED

(* Lean: ConLeche.Model.genOutPinVal  Model_Inductives_GenClsData.lean:269 *)
Theorem CL_Model_genOutPinVal:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list)
       (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
       (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
       (d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
          CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nb pos block out (FST (R)) (FST (SND (R))) (FST (SND (SND (R)))) (FST (SND (SND (SND (R))))) (FST (SND (SND (SND (SND (R)))))) (FST (SND (SND (SND (SND (SND (R))))))) (FST (SND (SND (SND (SND (SND (SND (R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (R))))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (R)))))))))))) ==>
          CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
          (!(c:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL c (CL_tgtRs out) = SOME r ==>
             (!(cvI:CL_ConstantVal).
                CL_Model_GenClsRd L envC mpC d Dc mc cvc pp out c cvI ==>
                (!(lvls:CL_Level list) (pins:CL_Expr list).
                   CL_tgtFireOf pp (CL_tgtMajorsOf out) c r = CL_RecRuleFire_nested lvls pins ==>
                   (!(phi:CL_Name -> num) (us:CL_Level list).
                      lvls = (CL_Model_tgtMajor out c).lvls /\
                      (!(q:num).
                         q < (CL_Model_tgtMajor out c).nPc ==>
                         (?(vpa:CL_Term_Term).
                            CL_Verify_denote (FST mpC) envC phi (CL_BlockShape_rulePrefixAt pp c)
                              (CL_Verify_openRev 0 (CL_BlockShape_rulePrefixAt pp c)
                                 (CL_Expr_instantiateLevelParams (FST r).levelParams us
                                    (CL_List_getD pins q CL_instInhabitedExpr))) = SOME vpa /\
                            (!(rho:num -> 'V) (zs:CL_Term_Term list).
                               LENGTH zs = CL_BlockShape_rulePrefixAt pp c ==>
                               CL_Semantics_interp L rho (CL_Term_Term_instRevChain zs vpa) =
                               CL_Semantics_interp L (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) zs) rho)
                                 (CL_List_getD
                                    (CL_Model_tgtOutDsa (FST mpC) envC pp out
                                       (CL_Level_substFn phi (FST r).levelParams us) c)
                                    q CL_Term_instInhabitedTerm))))))))))
Proof
  rpt gen_tac >> rpt (disch_then strip_assume_tac) >>
  rpt gen_tac >> rpt (disch_then strip_assume_tac) >>
  rpt gen_tac >> rpt (disch_then strip_assume_tac) >>
  rpt gen_tac >> rpt (disch_then strip_assume_tac) >>
  rpt gen_tac >> rpt (disch_then strip_assume_tac) >>
  rpt gen_tac >> rpt (disch_then strip_assume_tac) >>
  rpt gen_tac >>
  `CL_FEnv_ok (CL_mkFEnv env1)` by simp [CL_FEnv_ok_mkFEnv] >>
  out_pin_apply CL_GenRecRun_fire_nestedRead
    [`CL_CheckMode_verified`,`FF`,`CL_mkFEnv env1`,`env1`,`envC`,`pp`,`nb`,`pos`,`block`,`out`,`R`,`c`,`r`,`lvls`,`pins`]
    (strip_assume_tac o REWRITE_RULE [CL_NestedRead_def]) >>
  `CL_tgtMajorsOf out c = CL_Model_tgtMajor out c` by
    simp [CL_Model_tgtMajor_def, CL_tgtMajorsOf_def] >>
  out_pin_apply CL_tgtFireOf_nested_eq [`pp`,`CL_tgtMajorsOf out`,`c`,`r`,`lvls`,`pins`]
    (strip_assume_tac o REWRITE_RULE [ASSUME ``CL_tgtMajorsOf out c = CL_Model_tgtMajor out c``]) >>
  conj_tac >- simp [] >> gen_tac >> strip_tac >>
  out_pin_apply CL_recStageG_tyGen
    [`CL_CheckMode_verified`,`FF`,`envC`,`pp`,`CL_tgtRs out`,`c`,`r`]
    (strip_assume_tac o REWRITE_RULE [CL_RecTyGen_def]) >>
  qabbrev_tac `k = CL_BlockShape_rulePrefixAt pp c` >>
  `?b. CL_openPisAtFvars k (FST r).type 0 = SOME (TAKE k (FST x), b)` by
    (irule CL_openPisAtFvars_prefix >>
     qexists_tac `CL_BlockShape_majorIdxAt pp c + 1` >> qexists_tac `FST (SND x)` >> simp []) >>
  qabbrev_tac `os = TAKE k (FST x)` >>
  `LENGTH os = k` by metis_tac [CL_Verify_openPisAtFvars_length] >>
  `!i z. oEL i os = SOME z ==> ?ty. z = CL_Expr_fvar i ty` by
    (qpat_x_assum `CL_openPisAtFvars k _ _ = SOME (os,_)` (mp_tac o MATCH_MP CL_openPisAtFvars_index) >> simp []) >>
  `CL_Expr_WScoped 0 (FST r).type` by
    (out_pin_apply CL_Model_recStage_tyClosed [`envC`,`pp`,`CL_tgtRs out`,`FF`,`c`,`r`] mp_tac >> simp []) >>
  `!z. MEM z os ==> CL_Expr_WScoped k z` by
    (qpat_x_assum `CL_openPisAtFvars k _ _ = SOME (os,_)` (mp_tac o MATCH_MP CL_openPisAtFvars_WScoped) >> simp []) >>
  qabbrev_tac `ds = (CL_Model_tgtMajor out c).ds` >>
  `q < LENGTH ds` by fs [CL_Model_GenClsRd_def, Abbr `ds`] >>
  qabbrev_tac `y = EL q ds` >>
  `MEM y ds` by simp [Abbr `y`, EL_MEM] >>
  `pins = MAP (CL_Expr_abstractPrefix k 0) ds` by
    fs [CL_Model_tgtMajor_def, CL_tgtMajorsOf_def, Abbr `k`, Abbr `ds`] >>
  qabbrev_tac `pin = CL_List_getD pins q CL_instInhabitedExpr` >>
  `pin = CL_Expr_abstractRange y 0 k 0 /\ MEM pin pins` by
    (conj_tac
     >- simp [Abbr `pin`, out_pin_getD, EL_MAP, CL_abstractPrefix_eq, Abbr `y`] >>
     qspecl_then [`pins`,`q`,`CL_instInhabitedExpr`] mp_tac out_pin_getD_mem >>
     simp [Abbr `pin`]) >>
  `~CL_Expr_hasFvar pin /\ CL_Expr_looseBVarsBounded k pin` by metis_tac [] >>
  `CL_Expr_WScoped pp.nP y /\ CL_Expr_looseBVarsBounded 0 y` by
    fs [CL_Model_GenClsRd_def, Abbr `ds`] >>
  `CL_Expr_ErasedEq (CL_Expr_instSpine os (k - 1) pin) y` by
    (qspecl_then [`os`,`k`,`pin`,`y`,`pp.nP`] mp_tac out_pin_round >> fs []) >>
  qabbrev_tac `psi = CL_Level_substFn phi (FST r).levelParams us` >>
  qabbrev_tac `w = CL_List_getD (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c) q CL_Term_instInhabitedTerm` >>
  `CL_Verify_DenoteSpine (FST mpC) envC psi k ds (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c)` by
    fs [CL_Model_GenClsRd_def, CL_Model_tgtRP_def, CL_BlockShape_rulePrefixAt_def, Abbr `ds`, Abbr `k`] >>
  `CL_Verify_denote (FST mpC) envC psi k y = SOME w` by
    (drule CL_Verify_DenoteSpine_getD >> disch_then (qspecl_then [`CL_instInhabitedExpr`,`q`] mp_tac) >>
     simp [out_pin_getD, Abbr `y`, Abbr `w`]) >>
  `CL_Verify_denote (FST mpC) envC psi k (CL_Expr_instSpine os (k - 1) pin) = SOME w` by
    (drule CL_Verify_denote_erasedEq >> simp []) >>
  qspecl_then [`L`,`envC`,`FST mpC`,`phi`,`(FST r).levelParams`,`us`,`k`,`os`,`pin`,`w`] mp_tac out_pin_sem >>
  impl_tac >- simp [Abbr `psi`] >> simp [Abbr `k`, Abbr `pin`, Abbr `w`, Abbr `psi`]
QED
