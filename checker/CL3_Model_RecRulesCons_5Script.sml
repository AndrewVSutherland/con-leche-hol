Theory CL3_Model_RecRulesCons_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Name CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Model_Env_Laws
  CLT_Verify_Denote CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_Verify_ProjTele
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Level CL_Verify_EnvWF_1 CLT_Verify_Level
  CLT_Model_Currency CL_Verify_InferLemmas_1 CLT_SetModel_TupleTower CLT_Verify_EnvPreds
  CLT_SetTheory_Derive_Graphs CLT_Kernel_Basis_Names CL3_Model_Install_1 CL3_Model_Install_2
  CL3_Model_Install_3 CL3_Model_Install_4 CL3_Model_Install_5 CL3_Model_Install_6 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2
  CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Verify_ProjTele_1 CL3_Model_Env_Laws_1
  CL3_Model_RecRulesCons_1 CL3_Model_RecRulesCons_2 CL3_Model_RecRulesCons_3 CL3_Model_RecRulesCons_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem reccons_find:
  CL_Env_findQ <|consts := c :: env.consts; tables := env.tables|> n =
    (if CL_ConstantInfo_name c = n then SOME c else CL_Env_findQ env n)
Proof
  simp [CL_Env_findQ_def, FIND_thm]
QED

(* Lean: ConLeche.Model.recRules_cons_fresh  Model_RecRulesCons.lean:378 *)
Theorem CL_Model_recRules_cons_fresh:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
             c0 = CL_ConstantInfo_recInfo cv mI rP isK rules ==> rules = []) ==>
          (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 ==>
             m2 = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A ==>
             (!(phi:CL_Name -> num).
                CL_Model_RecRules L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 phi))))
Proof
  rpt strip_tac
  >> ‘CL_Model_ModelExt L env (FST mp) <|consts := c0 :: env.consts; tables := env.tables|> m2’
     by (drule_then (qspecl_then [‘env’,‘mp’,‘c0’,‘A’] mp_tac) CL_Model_ModelExt_cons
         >> gvs [])
  >> fs [CL_Model_RecRules_def]
  >> rpt strip_tac
  >> Cases_on ‘CL_ConstantInfo_name c0 = n’ >> fs [reccons_find]
  >- gvs []
  >> drule_then (qspecl_then [‘env’,‘isK’,‘mp’] mp_tac) CL_Model_recRuleLaw_ext
  >> simp []
  >> disch_then (qspecl_then [‘<|consts := c0 :: env.consts; tables := env.tables|>’,‘m2’] mp_tac)
  >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.Model.recRules_cons_rec  Model_RecRulesCons.lean:405 *)
Theorem CL_Model_recRules_cons_rec:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term) (cv0:CL_ConstantVal) (mI0:num) (rP0:num) (isK0:bool) (rules0:CL_RecRule list).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          c0 = CL_ConstantInfo_recInfo cv0 mI0 rP0 isK0 rules0 ==>
          (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 ==>
             m2 = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A ==>
             (!(phi:CL_Name -> num).
                (!(rl:CL_RecRule).
                   MEM rl rules0 ==>
                   CL_Model_RecRuleLaw L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 phi
                     (CL_ConstantInfo_name c0)
                     cv0
                     mI0
                     rP0
                     isK0
                     rl) ==>
                CL_Model_RecRules L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 phi))))
Proof
  rpt strip_tac
  >> ‘CL_Model_ModelExt L env (FST mp) <|consts := c0 :: env.consts; tables := env.tables|> m2’
     by (drule_then (qspecl_then [‘env’,‘mp’,‘c0’,‘A’] mp_tac) CL_Model_ModelExt_cons
         >> gvs [])
  >> fs [CL_Model_RecRules_def]
  >> rpt strip_tac
  >> Cases_on ‘CL_ConstantInfo_name c0 = n’ >> fs [reccons_find]
  >- gvs []
  >> drule_then (qspecl_then [‘env’,‘isK’,‘mp’] mp_tac) CL_Model_recRuleLaw_ext
  >> simp []
  >> disch_then (qspecl_then [‘<|consts := c0 :: env.consts; tables := env.tables|>’,‘m2’] mp_tac)
  >> gvs [] >> metis_tac []
QED

Theorem reccons_ctor_reading:
  CL_EnvWF env /\ CL_Model_ModelExt L env m env' m2 /\
  CL_Env_findQ env n = SOME (CL_ConstantInfo_ctorInfo cv p f it) /\
  CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) = SOME ta ==>
  CL_Verify_denote m2 env' phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) = SOME ta
Proof
  strip_tac
  >> ‘MEM (CL_ConstantInfo_ctorInfo cv p f it) env.consts’ by metis_tac [CL_Env_findQ_mem]
  >> ‘CL_Verify_ConstsBound env (CL_Expr_instantiateLevelParams cv.levelParams us cv.type)’
       by (drule_all CL_Model_constsBound_instType >> simp [CL_ConstantInfo_toConstantVal_def])
  >> fs [CL_Model_ModelExt_def] >> metis_tac []
QED

Theorem reccons_former_reading:
  CL_EnvWF env /\ CL_Model_ModelExt L env m env' m2 /\
  CL_Env_findQ env n = SOME (CL_ConstantInfo_indInfo cv caps) /\
  CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) = SOME ta ==>
  CL_Verify_denote m2 env' phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) = SOME ta
Proof
  strip_tac
  >> ‘MEM (CL_ConstantInfo_indInfo cv caps) env.consts’ by metis_tac [CL_Env_findQ_mem]
  >> ‘CL_Verify_ConstsBound env (CL_Expr_instantiateLevelParams cv.levelParams us cv.type)’
       by (drule_all CL_Model_constsBound_instType >> simp [CL_ConstantInfo_toConstantVal_def])
  >> fs [CL_Model_ModelExt_def] >> metis_tac []
QED

Theorem reccons_proj_reading:
  CL_EnvWF env /\ CL_Model_ModelExt L env m env' m2 /\
  CL_Env_findProjQ env tt i = SOME entry /\
  CL_Verify_denote m env phi 0
     (CL_projTele (entry.numParams + 1) (CL_Expr_instantiateLevelParams entry.levelParams us entry.body)) = SOME ta ==>
  CL_Verify_denote m2 env' phi 0
     (CL_projTele (entry.numParams + 1) (CL_Expr_instantiateLevelParams entry.levelParams us entry.body)) = SOME ta
Proof
  strip_tac
  >> ‘CL_Verify_ConstsBound env
     (CL_projTele (entry.numParams + 1) (CL_Expr_instantiateLevelParams entry.levelParams us entry.body))’
       by (irule CL_Verify_constsBound_of_constsResolve
           >> simp [CL_projTele_constsResolve, CL_Expr_constsResolve_instantiateLevelParams]
           >> metis_tac [CL_projEntry_body_wf])
  >> fs [CL_Model_ModelExt_def] >> metis_tac []
QED

Theorem reccons_tower_guard:
  CL_SetTheory L /\ CL_Model_EnvModel L env m /\ CL_Model_EnvModel L env' m2 /\
  CL_Model_ModelExt L env m env' m2 /\
  CL_Env_findQ env entry.structName = SOME (CL_ConstantInfo_indInfo cvT caps) /\
  CL_Env_findQ env entry.ctor = SOME (CL_ConstantInfo_ctorInfo cvC p f it) /\
  CL_Model_TowerGuardAt L env' m2 phi entry us cvC ==>
  CL_Model_TowerGuardAt L env m phi entry us cvC
Proof
  strip_tac
  >> ‘CL_EnvWF env’ by fs [CL_Model_EnvModel_def]
  >> irule CL_Model_TowerGuardAt_mono >> simp []
  >> qexistsl_tac [‘env'’,‘m2’]
  >> simp [] >> rpt conj_tac
  >- metis_tac [reccons_former_reading]
  >- metis_tac [reccons_ctor_reading]
  >> fs [CL_Model_ModelExt_def]
QED

(* Lean: ConLeche.Model.towerEntryLaw_ext  Model_RecRulesCons.lean:447 *)
Theorem CL_Model_towerEntryLaw_ext:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(env':CL_Env) (m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L env' m2 ==>
          CL_Model_ModelExt L env (FST mp) env' m2 ==>
          (!(phi:CL_Name -> num) (TT:CL_Name) (i:num) (entry:CL_ProjEntry).
             CL_Env_findProjQ env TT i = SOME entry ==> CL_Model_TowerEntryLaw L env' m2 phi TT i entry)))
Proof
  rpt strip_tac
  >> ‘CL_EnvWF env’ by fs [CL_Model_EnvModel_def]
  >> ‘CL_Model_TowerEntryLaw L env (FST mp) phi TT i entry’
       by (fs [CL_Model_EnvModelM_def, CL_Model_TowerOk_def] >> metis_tac [])
  >> qpat_x_assum ‘CL_Model_TowerEntryLaw _ _ _ _ _ _ _’
       (strip_assume_tac o REWRITE_RULE [CL_Model_TowerEntryLaw_def])
  >> ‘m2 TT = FST mp TT /\ m2 entry.ctor = FST mp entry.ctor’
       by (fs [CL_Model_ModelExt_def] >> metis_tac [optionTheory.IS_SOME_DEF])
  >> ‘CL_Env_findQ env' TT = CL_Env_findQ env TT /\
      CL_Env_findQ env' entry.ctor = CL_Env_findQ env entry.ctor’
       by (fs [CL_Model_ModelExt_def] >> metis_tac [optionTheory.IS_SOME_DEF])
  >> asm_rewrite_tac [CL_Model_TowerEntryLaw_def] >> conj_tac
  >- (qexistsl_tac [‘cvT’,‘capsT’] >> simp [])
  >> qexistsl_tac [‘cvC’,‘iT’]
  >> conj_tac >- simp []
  >> conj_tac >- first_assum ACCEPT_TAC
  >> rpt strip_tac
  >> qpat_x_assum ‘!us. LENGTH us = _ ==> _’
       (qspec_then ‘us’ (fn th => first_assum (strip_assume_tac o MP th)))
  >- (qexists_tac ‘Ta’ >> conj_tac
      >- metis_tac [reccons_proj_reading]
      >> rpt strip_tac >> metis_tac [reccons_tower_guard])
  >> qexists_tac ‘TCa’ >> conj_tac
  >- metis_tac [reccons_ctor_reading]
  >> metis_tac []
QED

(* Lean: ConLeche.Model.towerTableLaw_ext  Model_RecRulesCons.lean:488 *)
Theorem CL_Model_towerTableLaw_ext:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(env':CL_Env) (m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L env' m2 ==>
          CL_Model_ModelExt L env (FST mp) env' m2 ==>
          (!(phi:CL_Name -> num) (TT:CL_Name) (tbl:CL_ProjTable).
             CL_Env_findTableQ env TT = SOME tbl ==> CL_Model_TowerTableLaw L env' m2 phi TT tbl)))
Proof
  rpt strip_tac
  >> ‘CL_EnvWF env’ by fs [CL_Model_EnvModel_def]
  >> ‘CL_Model_TowerTableLaw L env (FST mp) phi TT tbl’
       by (fs [CL_Model_EnvModelM_def, CL_Model_TowerOk_def] >> metis_tac [])
  >> ‘?cvC iT. CL_Env_findQ env tbl.ctor =
                    SOME (CL_ConstantInfo_ctorInfo cvC tbl.numParams tbl.numFields iT)’
       by (fs [CL_Model_EnvModel_def, CL_ProjOkT_def]
           >> qpat_x_assum ‘!TT tbl. CL_Env_findTableQ _ _ = SOME _ ==> CL_TableHead _ _’
                (drule_then (strip_assume_tac o REWRITE_RULE [CL_TableHead_def]))
           >> metis_tac [])
  >> qpat_x_assum ‘CL_Model_TowerTableLaw _ _ _ _ _ _’
       (strip_assume_tac o REWRITE_RULE [CL_Model_TowerTableLaw_def, CL_Model_TowerEtaLaw_def])
  >> ‘m2 TT = FST mp TT /\ m2 tbl.ctor = FST mp tbl.ctor’
       by (fs [CL_Model_ModelExt_def] >> metis_tac [optionTheory.IS_SOME_DEF])
  >> ‘CL_Env_findQ env' TT = CL_Env_findQ env TT /\
      CL_Env_findQ env' tbl.ctor = CL_Env_findQ env tbl.ctor’
       by (fs [CL_Model_ModelExt_def] >> metis_tac [optionTheory.IS_SOME_DEF])
  >> asm_rewrite_tac [CL_Model_TowerTableLaw_def, CL_Model_TowerEtaLaw_def]
  >> conj_tac >- (qexistsl_tac [‘cvT’,‘capsT’] >> simp [])
  >> qx_genl_tac [‘cvT'’,‘capsT'’] >> strip_tac
  >> qx_gen_tac ‘us’ >> strip_tac
  >> ‘CL_Env_findQ env TT = SOME (CL_ConstantInfo_indInfo cvT' capsT')’ by metis_tac []
  >> qpat_x_assum ‘!cvT capsT. CL_Env_findQ env TT = SOME _ ==> _’
       (qspecl_then [‘cvT'’,‘capsT'’] (fn th =>
          first_assum (fn h => qspec_then ‘us’
            (fn rule => first_assum (strip_assume_tac o MP rule)) (MP th h))))
  >> conj_tac
  >- metis_tac []
  >> strip_tac
  >> irule CL_Model_EtaCoherent_transport >> simp []
  >> qexistsl_tac [‘env’,
        ‘\rho ts x. ts ++ MAP (\j. CL_SetTheory_Tower_projS L (j + 1) x) (COUNT_LIST tbl.numFields)’,
        ‘FST mp’]
  >> simp [] >> metis_tac [reccons_ctor_reading]
QED

(* Lean: ConLeche.Model.towerOk_cons_fresh  Model_RecRulesCons.lean:516 *)
Theorem CL_Model_towerOk_cons_fresh:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(c0:CL_ConstantInfo) (A:(CL_Name -> num) -> CL_Term_Term).
          CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
          (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 ==>
             m2 = CL_Verify_acvalWith (FST mp) (CL_ConstantInfo_name c0) A ==>
             (!(phi:CL_Name -> num).
                CL_Model_TowerOk L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 phi))))
Proof
  rpt strip_tac
  >> ‘CL_Model_ModelExt L env (FST mp) <|consts := c0 :: env.consts; tables := env.tables|> m2’
     by (drule_then (qspecl_then [‘env’,‘mp’,‘c0’,‘A’] mp_tac) CL_Model_ModelExt_cons
         >> gvs [])
  >> ‘CL_EnvWF env’ by fs [CL_Model_EnvModel_def]
  >> simp [CL_Model_TowerOk_def, CL_EnvWF_findTableQ_cons, CL_EnvWF_findProjQ_cons]
  >> let
       fun transfer th =
         rpt strip_tac
         >> drule_then (qspecl_then [‘env’,‘mp’] mp_tac) th
         >> simp []
         >> disch_then (qspecl_then
              [‘<|consts := c0 :: env.consts; tables := env.tables|>’,‘m2’] mp_tac)
         >> gvs [] >> metis_tac []
     in
       conj_tac >- transfer CL_Model_towerTableLaw_ext
       >> transfer CL_Model_towerEntryLaw_ext
     end
QED
