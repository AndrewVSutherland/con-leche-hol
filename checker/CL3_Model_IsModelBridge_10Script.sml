Theory CL3_Model_IsModelBridge_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_IsModel CLT3_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Basis CLT_SetTheory_Core
  CL_Verify_EnvWF_1 CLT_Model_Env_EnvModel CLT_SetTheory_Derive_Empty CLT_Kernel_Basis_Names
  CLT3_Kernel_Inductives_IotaEq CL3_Verify_IsModelRecords_1 CL3_Verify_IsModelRecords_2
  CL3_Verify_IsModelRecords_3 CL3_Verify_Inductives_IotaRead_1 CL3_Verify_Inductives_IotaRead_2
  CL3_Verify_Inductives_IotaRead_3 CL3_Denotes_1 CL3_Model_Denotes_1 CL3_Model_Denotes_2
  CL3_Model_OfEnvModelM_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_IsModelBridge_1 CL3_Model_IsModelBridge_2 CL3_Model_IsModelBridge_3
  CL3_Model_IsModelBridge_4 CL3_Model_IsModelBridge_5 CL3_Model_IsModelBridge_6 CL3_Model_IsModelBridge_7
  CL3_Model_IsModelBridge_8 CL3_Model_IsModelBridge_9
  CL3_Verify_Close_1 CL3_Semantics_Interp_1 CLT_Verify_EnvWF CLT_Model_Env_Laws
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem bridge_denote_closed[local]:
  CL_SetTheory L /\ (!n psi. CL_Term_Term_Closed (acval n psi)) /\
  CL_Verify_denote acval env phi 0 e = SOME ta /\
  ~CL_Expr_hasFvar e /\ CL_Expr_looseBVarsBounded 0 e ==>
  CL_Denotes L (CL_Model_cvalOf L acval) env phi rho e
    (CL_Semantics_interp L rho ta)
Proof
  strip_tac >>
  `CL_Denotes L (CL_Model_cvalOf L acval) env phi rho (CL_Expr_closeN 0 e 0)
     (CL_Semantics_interp L rho ta)` by
    metis_tac [CL_Model_Denotes_of_denote, CL_Model_fvarsBelow_zero_of_not_hasFvar] >>
  metis_tac [CL_Expr_closeN_of_hasFvar]
QED

Theorem bridge_type[local]:
  CL_SetTheory L /\ CL_Model_EnvModel L env acval /\
  CL_Model_EnvModelM L env acval blocks /\ MEM ci env.consts ==>
  ?T0. CL_Denotes L (CL_Model_cvalOf L acval) env phi rho
          (CL_ConstantInfo_toConstantVal ci).type T0 /\
       L.Mem (CL_Model_cvalOf L acval (CL_ConstantInfo_name ci) phi) T0
Proof
  strip_tac >>
  `CL_ConstWF env ci /\ (!n psi. CL_Term_Term_Closed (acval n psi))` by
    fs [CL_Model_EnvModel_def, CL_EnvWF_def] >>
  `?ta. CL_Verify_denote acval env phi 0 (CL_ConstantInfo_toConstantVal ci).type = SOME ta` by
    fs [CL_Model_EnvModelM_def] >>
  qexists_tac `CL_Semantics_interp L rho ta` >> conj_tac
  >- (irule bridge_denote_closed >> fs [CL_ConstWF_def]) >>
  `L.Mem (CL_Semantics_interp L rho (acval (CL_ConstantInfo_name ci) phi))
         (CL_Semantics_interp L rho ta)` by fs [CL_Model_EnvModelM_def] >>
  metis_tac [CL_Model_interp_cvalOf]
QED

Theorem bridge_value[local]:
  CL_SetTheory L /\ CL_Model_EnvModel L env acval /\
  CL_Model_EnvModelM L env acval blocks /\ MEM (CL_ConstantInfo_defnInfo cv value hint) env.consts ==>
  CL_Denotes L (CL_Model_cvalOf L acval) env phi rho value
    (CL_Model_cvalOf L acval cv.name phi)
Proof
  strip_tac >>
  `CL_ConstWF env (CL_ConstantInfo_defnInfo cv value hint) /\
     (!n psi. CL_Term_Term_Closed (acval n psi))` by
    fs [CL_Model_EnvModel_def, CL_EnvWF_def] >>
  `CL_Model_AcvalDefnInst L env acval` by fs [CL_Model_EnvModelM_def] >>
  `?t. CL_Verify_denote acval env phi 0 value = SOME t /\
       CL_Model_LeafReads L (acval cv.name phi) t` by
    (qpat_x_assum `CL_Model_AcvalDefnInst _ _ _` mp_tac >>
     simp [CL_Model_AcvalDefnInst_def] >> metis_tac []) >>
  `CL_Semantics_interp L rho t = CL_Model_cvalOf L acval cv.name phi` by
    (fs [CL_Model_LeafReads_def] >> metis_tac [CL_Model_interp_cvalOf, CL_Semantics_interp_prf]) >>
  `~CL_Expr_hasFvar value /\ CL_Expr_looseBVarsBounded 0 value` by fs [CL_ConstWF_def] >>
  metis_tac [bridge_denote_closed]
QED

Theorem bridge_oEL_map[local]:
  !xs i. oEL i (MAP f xs) = OPTION_MAP f (oEL i xs)
Proof
  simp [oEL_THM, EL_MAP] >> rw []
QED

Theorem bridge_iota_lookup[local]:
  MAP CL_RecRule_unfired rules' = MAP CL_RecRule_unfired rules /\
  oEL i rules = SOME rl /\ CL_iotaEqOf cv mI rP i rl = SOME e ==>
  ?rl'. oEL i rules' = SOME rl' /\ CL_iotaEqOf cv mI rP i rl' = SOME e
Proof
  strip_tac >>
  `OPTION_MAP CL_RecRule_unfired (oEL i rules') = SOME (CL_RecRule_unfired rl)` by
    metis_tac [bridge_oEL_map, optionTheory.OPTION_MAP_DEF] >>
  Cases_on `oEL i rules'` >> fs [] >>
  metis_tac [CL_RecRule_unfired_def, CL_iotaEqOf_unfired]
QED

(* Lean: ConLeche.isModel_of_agree  Model_IsModelBridge.lean:663 *)
Theorem CL_isModel_of_agree:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:CL_ConstantInfo -> bool) (env:CL_Env) (m:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST m) /\ CL_Model_EnvModelM L env (FST m) (SND m) ==>
       CL_RecordsStored R env ==>
       (!(model:CL_Name -> num list -> 'V).
          CL_AgreesOn L model (CL_Model_cvalOf L (FST m)) env ==>
          CL_EqReads L model ==>
          CL_IsModel L model R))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  `CL_CvalLocal (CL_Model_cvalOf L (FST m)) env` by metis_tac [CL_cvalLocal_ofEnvModelM] >>
  simp [CL_IsModel_def, CL_ModelOf_def] >> rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_RecordsStored R env`
    (mp_tac o Q.SPEC `c` o REWRITE_RULE [CL_RecordsStored_def]) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `MEM ci env.consts` by metis_tac [CL_Env_findQ_mem] >>
  `CL_ConstantInfo_name ci = CL_ConstantInfo_name c` by metis_tac [CL_findQ_name] >>
  `CL_ConstantInfo_toConstantVal ci = CL_ConstantInfo_toConstantVal c` by (fs [CL_StoredAs_def] >> metis_tac []) >>
  qabbrev_tac `phi = CL_Level_assign (CL_ConstantInfo_toConstantVal c).levelParams vals` >>
  `model (CL_ConstantInfo_name c) vals = CL_Model_cvalOf L (FST m) (CL_ConstantInfo_name c) phi` by
    (`model (CL_ConstantInfo_name c) = CL_posModel L (CL_Model_cvalOf L (FST m)) env (CL_ConstantInfo_name c)` by
       metis_tac [CL_AgreesOn_def] >>
     simp [CL_posModel_def, Abbr `phi`]) >>
  conj_tac
  >- (`?T0. CL_Denotes L (CL_Model_cvalOf L (FST m)) env phi (CL_rho0 L)
           (CL_ConstantInfo_toConstantVal ci).type T0 /\
           L.Mem (CL_Model_cvalOf L (FST m) (CL_ConstantInfo_name ci) phi) T0` by
        metis_tac [bridge_type] >>
      `CL_Expr_eval L model phi (CL_rho0 L) (CL_ConstantInfo_toConstantVal c).type = T0` by
        metis_tac [CL_eval_of_Denotes] >>
      metis_tac []) >>
  Cases_on `c` >> simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]
  >- (rename1 `CL_StoredAs ci (CL_ConstantInfo_defnInfo cv value hint)` >>
      `ci = CL_ConstantInfo_defnInfo cv value hint` by (fs [CL_StoredAs_def] >> metis_tac []) >>
      gvs [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
      `CL_Denotes L (CL_Model_cvalOf L (FST m)) env phi (CL_rho0 L) value
         (CL_Model_cvalOf L (FST m) cv.name phi)` by metis_tac [bridge_value] >>
      metis_tac [CL_eval_of_Denotes]) >>
  rename1 `CL_StoredAs ci (CL_ConstantInfo_recInfo cv mI rP isK rules)` >>
  simp [CL_RuleHolds_def] >> rpt strip_tac >>
  `?isK' rules'. ci = CL_ConstantInfo_recInfo cv mI rP isK' rules' /\
     MAP CL_RecRule_unfired rules' = MAP CL_RecRule_unfired rules` by (fs [CL_StoredAs_def] >> metis_tac []) >>
  `?rl'. oEL i rules' = SOME rl' /\ CL_iotaEqOf cv mI rP i rl' = SOME e` by
    metis_tac [bridge_iota_lookup] >>
  `CL_Env_findQ env cv.name = SOME (CL_ConstantInfo_recInfo cv mI rP isK' rules')` by
    fs [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  `CL_ruleReadsB (CL_Env_findQ env) cv mI rP i rl'` by
    (qpat_x_assum `!cv0 mi0 rp0 isk0 rs0. _ ==> _ \/ _`
       (mp_tac o Q.SPECL [`cv`, `mI`, `rP`, `isK`, `rules`]) >>
     simp [] >> strip_tac
     >- (fs [CL_RecReads_def] >> metis_tac []) >>
     metis_tac [CL_quot_reads]) >>
  metis_tac [CL_iotaEqOf_holds]
QED

(* Lean: ConLeche.isModel_of_envModelM  Model_IsModelBridge.lean:713 *)
Theorem CL_isModel_of_envModelM:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:CL_ConstantInfo -> bool) (env:CL_Env) (m:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST m) /\ CL_Model_EnvModelM L env (FST m) (SND m) ==>
       CL_RecordsStored R env ==>
       CL_IsModel L (CL_posModel L (CL_Model_cvalOf L (FST m)) env) R)
Proof
  metis_tac [CL_isModel_of_agree, CL_agreesOn_posModel, CL_eqReads_envModelM]
QED
