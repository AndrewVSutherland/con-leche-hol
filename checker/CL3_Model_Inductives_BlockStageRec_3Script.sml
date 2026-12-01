Theory CL3_Model_Inductives_BlockStageRec_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_CoreDefs CLT_Kernel_Env CLT_Term_Syntax CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Name
  CLT_Semantics_Interp CLT_Semantics_WellDenoted CLT_Kernel_ExprOps CLT_Kernel_CoreDefs
  CLT_Verify_Denote_VClosed CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Kernel_Basis_Names CLT_Verify_EnvWF
  CLT_Kernel_Level CLT_Model_Currency CLT_Verify_Denote CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2
  CL3_Verify_EnvWF_3 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Model_IndCons_1
  CL3_Model_IndCons_2 CL3_Model_RecRulesCons_1 CL3_Model_RecRulesCons_2 CL3_Model_RecRulesCons_3
  CL3_Model_RecRulesCons_4 CL3_Model_RecRulesCons_5 CL3_Kernel_Inductives_BlockInstall_1 CL3_Model_Install_1
  CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4 CL3_Model_Install_5 CL3_Model_Install_6
  CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockStageRec_1
  CL3_Model_Inductives_BlockStageRec_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.envModelM_consBlockRecsBare  Model_Inductives_BlockStageRec.lean:79 *)
Theorem CL_Model_envModelM_consBlockRecsBare:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(q:CL_BlockShape) (acv:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (m:num) (ls:(CL_ConstantVal # num) list) (env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       ALL_DISTINCT (MAP (\(x:CL_ConstantVal # num). (FST x).name) ls) ==>
       (!(r:CL_ConstantVal # num). MEM r ls ==> CL_Env_findQ env (FST r).name = NONE) ==>
       (!(r:CL_ConstantVal # num). MEM r ls ==> ~MEM (FST r).name CL_reservedBasisNames) ==>
       (!(r:CL_ConstantVal # num). MEM r ls ==> ~CL_natOpName (FST r).name) ==>
       (!(r:CL_ConstantVal # num).
          MEM r ls ==>
          ~CL_Expr_hasFvar (FST r).type /\
          CL_Expr_allLevelParamsDefined (FST r).levelParams (FST r).type /\
          CL_Expr_constsResolve env (FST r).type /\
          CL_Expr_looseBVarsBounded 0 (FST r).type /\
          CL_LitShapeAt (FST r)) ==>
       (!(r:CL_ConstantVal # num).
          MEM r ls ==>
          (!(m':num) (env':CL_Env).
             CL_EnvWF env' ==>
             CL_Expr_constsResolve env' (FST r).type ==>
             CL_EnvWF
               <| consts := (CL_ConstantInfo_recInfo (FST r) (CL_BlockShape_majorIdxAt q m')
                             (CL_BlockShape_rulePrefixAt q m')
                             F
                             [] ::
                             env'.consts) ;
                  tables := env'.tables |>)) ==>
       (!(n:CL_Name). (!(r:CL_ConstantVal # num). MEM r ls ==> n <> (FST r).name) ==> acv n = FST mp n) ==>
       (!(r:CL_ConstantVal # num).
          MEM r ls ==> (!(psi:CL_Name -> num). CL_Term_Term_Closed (acv (FST r).name psi))) ==>
       (!(r:CL_ConstantVal # num).
          MEM r ls ==>
          (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
             (!(p:CL_Name). MEM p (FST r).levelParams ==> psi1 p = psi2 p) ==>
             acv (FST r).name psi1 = acv (FST r).name psi2)) ==>
       (!(r:CL_ConstantVal # num).
          MEM r ls ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V). CL_Semantics_WellDenoted L rho (acv (FST r).name psi))) ==>
       (!(r:CL_ConstantVal # num).
          MEM r ls ==>
          (!(psi:CL_Name -> num).
             ?(ta:CL_Term_Term).
               CL_Verify_denote (FST mp) env psi 0 (FST r).type = SOME ta /\
               (!(rho:num -> 'V). CL_Model_WellDenotedTy L rho ta) /\
               (!(rho:num -> 'V).
                  L.Mem (CL_Semantics_interp L rho (acv (FST r).name psi)) (CL_Semantics_interp L rho ta)))) ==>
       (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          (CL_Model_EnvModel L (CL_consBlockRecsBare q m ls env) (FST mp') /\
           CL_Model_EnvModelM L (CL_consBlockRecsBare q m ls env) (FST mp') (SND mp')) /\
          FST mp' = acv))
Proof
  gen_tac >> strip_tac >> ntac 2 gen_tac >>
  CONV_TAC SWAP_FORALL_CONV >> Induct_on `ls`
  >- (simp [CL_consBlockRecsBare_def] >> rpt strip_tac >>
      qexists_tac `mp` >> simp [FUN_EQ_THM]) >>
  gen_tac >> PairCases_on `h` >>
  PURE_REWRITE_TAC [CL_consBlockRecsBare_def, MAP, ALL_DISTINCT, MEM, pairTheory.FST] >>
  rpt gen_tac >> rpt disch_tac >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  RULE_ASSUM_TAC (CONV_RULE (DEPTH_CONV BETA_CONV)) >>
  qabbrev_tac `ci = CL_ConstantInfo_recInfo h0 (CL_BlockShape_majorIdxAt q m)
                              (CL_BlockShape_rulePrefixAt q m) F []` >>
  qabbrev_tac `en1 = <|consts := ci :: env.consts; tables := env.tables|>` >>
  qabbrev_tac `av1 = CL_Verify_acvalWith (FST mp) h0.name (acv h0.name)` >>
  `CL_ConstantInfo_name ci = h0.name /\ CL_ConstantInfo_toConstantVal ci = h0` by
    simp [Abbr`ci`, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  rpt (qpat_x_assum `!r. r = (h0,h1) \/ MEM r ls ==> _`
   (fn th => assume_tac (SIMP_RULE (srw_ss()) [] (Q.SPEC `(h0,h1)` th)) >>
             let val (r,b) = dest_forall (concl th)
                 val (eq,mem) = dest_disj (fst (dest_imp b))
             in assume_tac (GEN r (DISCH mem (MP (SPEC r th) (DISJ2 eq (ASSUME mem))))) end)) >>
  `CL_EnvWF env` by fs [CL_Model_EnvModel_def] >>
  `CL_Expr_constsResolve env h0.type` by fs [] >>
  `CL_EnvWF en1` by
    (unabbrev_all_tac >> qpat_x_assum `!i e. CL_EnvWF e ==> _` (qspecl_then [`m`,`env`] mp_tac) >> simp []) >>
  `!e psi ta. CL_Expr_constsResolve env e /\
       CL_Verify_denote (FST mp) env psi 0 e = SOME ta ==>
       CL_Verify_denote av1 en1 psi 0 e = SOME ta` by
    (rpt strip_tac >>
     `CL_Verify_ConstsBound env e` by (irule CL_Verify_constsBound_of_constsResolve >> simp []) >>
     mp_tac (Q.SPECL [`env`,
       `FST (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)`,
       `ci`,`acv h0.name`] CL_Model_denote_cons_mono) >>
     unabbrev_all_tac >> simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
     disch_then (qspecl_then [`e`,`psi`,`0`] mp_tac) >> simp [] >>
     disch_then (qspec_then `ta` mp_tac) >> simp []) >>
  `!psi. ?ta. CL_Verify_denote av1 en1 psi 0 h0.type = SOME ta /\
       (!rho. CL_Model_WellDenotedTy L rho ta) /\
       (!rho. L.Mem (CL_Semantics_interp L rho (acv h0.name psi)) (CL_Semantics_interp L rho ta))` by
    (gen_tac >>
     qpat_x_assum `!psi. ?ta. CL_Verify_denote (FST mp) env psi 0 h0.type = _ /\ _`
       (qspec_then `psi` strip_assume_tac) >>
     qexists_tac `ta` >> simp [] >>
     first_x_assum irule >> simp []) >>
  `CL_Model_ConsHead env ci (acv h0.name)` by
    (irule CL_Model_ConsHead_ofFresh >>
     unabbrev_all_tac >> simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]) >>
  `?mp1. (CL_Model_EnvModel L en1 (FST mp1) /\
          CL_Model_EnvModelM L en1 (FST mp1) (SND mp1)) /\ FST mp1 = av1` by
    (qpat_assum `CL_SetTheory L` (fn th =>
       qpat_assum `CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp)`
       (fn hm =>
         (qspecl_then [`ci`,`acv h0.name`] mp_tac)
         (MATCH_MP (Q.SPECL [`env`,`mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list`]
           (MATCH_MP CL_Model_declStep_preserves_of_ind_rec_cons th)) hm))) >>
     unabbrev_all_tac >> simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
     impl_tac
     >- (gen_tac >>
         qpat_x_assum `!psi. ?ta. CL_Verify_denote (CL_Verify_acvalWith _ _ _) _ psi 0 h0.type = _ /\ _`
           (qspec_then `psi` strip_assume_tac) >>
         qexists_tac `ta` >> simp []) >>
     impl_tac
     >- (rpt gen_tac >> disch_tac >>
         qpat_x_assum `!psi. ?ta. CL_Verify_denote (CL_Verify_acvalWith _ _ _) _ psi 0 h0.type = _ /\ _`
           (qspec_then `psi` strip_assume_tac) >> gvs []) >>
     impl_tac
     >- (rpt gen_tac >> disch_tac >>
         qpat_x_assum `!psi. ?ta. CL_Verify_denote (CL_Verify_acvalWith _ _ _) _ psi 0 h0.type = _ /\ _`
           (qspec_then `psi` strip_assume_tac) >> gvs []) >>
     impl_tac
     >- (qpat_assum `CL_SetTheory L` (fn th =>
         qpat_assum `CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp)`
         (fn hm =>
           (qspecl_then [`CL_ConstantInfo_recInfo h0 (CL_BlockShape_majorIdxAt q m)
                                                    (CL_BlockShape_rulePrefixAt q m) F []`,
                         `acv h0.name`] mp_tac)
           (MATCH_MP (Q.SPECL [`env`,`mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list`]
             (MATCH_MP CL_Model_recRules_cons_fresh th)) hm))) >>
         simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]) >>
     simp []) >>
  qpat_x_assum `!m env mp. (CL_Model_EnvModel L env (FST mp) /\ _) ==> _`
    (qspecl_then [`m + 1`,`en1`,`mp1`] mp_tac) >> simp [] >>
  impl_tac
  >- (gen_tac >> disch_tac >>
      `h0.name <> (FST r).name` by
        (qpat_x_assum `~MEM _ _ /\ _` mp_tac >> simp [MEM_MAP] >> metis_tac []) >>
      qunabbrev_tac `en1` >>
      `<|consts := env.consts; tables := env.tables|> = env` by simp [CL_Env_component_equality] >>
      simp [CL_Env_findQ_cons] >>
      qpat_assum `!r. MEM r ls ==> CL_Env_findQ _ _ = NONE` (qspec_then `r` mp_tac) >> simp []) >>
  impl_tac
  >- (gen_tac >> disch_tac >> qunabbrev_tac `en1` >>
      irule CL_Expr_constsResolve_mono >>
      qpat_assum `!r. MEM r ls ==> ~CL_Expr_hasFvar _ /\ _`
        (qspec_then `r` mp_tac) >> simp []) >>
  impl_tac
  >- (gen_tac >> disch_tac >> qunabbrev_tac `av1` >>
      Cases_on `n = h0.name` >> simp [CL_Verify_acvalWith_self, CL_Verify_acvalWith_ne] >>
      qpat_x_assum `!n. (!r. r = (h0,h1) \/ MEM r ls ==> _) ==> _`
        (qspec_then `n` irule) >>
      gen_tac >> strip_tac >> simp []) >>
  impl_tac
  >- (gen_tac >> disch_tac >> gen_tac >>
      qpat_assum `MEM r ls` (fn hr =>
        qpat_assum `!r. MEM r ls ==> !psi. ?ta. CL_Verify_denote (FST mp) env psi 0 _ = _ /\ _`
          (qspec_then `r` (fn th => qspec_then `psi` strip_assume_tac (MP th hr)))) >>
      qexists_tac `ta` >> simp [] >>
      qpat_assum `!e psi ta. _ ==> CL_Verify_denote av1 en1 psi 0 e = _` irule >>
      qpat_assum `!r. MEM r ls ==> ~CL_Expr_hasFvar _ /\ _`
        (qspec_then `r` mp_tac) >> simp []) >>
  simp []
QED
