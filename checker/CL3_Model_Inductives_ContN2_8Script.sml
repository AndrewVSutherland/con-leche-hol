Theory CL3_Model_Inductives_ContN2_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_Kernel_ExprOps CLT_Semantics_Tower_TowerKit
  CLT_Kernel_Level CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Level CLT_Verify_Shift
  CLT_Model_Currency CLT_Verify_Denote_Lemmas CLT_Verify_Denote CL_Verify_Shift_1
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_FieldTele CL_Verify_InstLevels_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_FamilyRun_1 CL3_Model_Inductives_FamilyRun_2
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Reading_SubstFvars_1 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Semantics_SubstAV_1
  CL3_Semantics_SubstAV_2 CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2
  CL3_Semantics_NoBVar_1 CL3_Verify_Inductives_NestContInv_1 CL3_Verify_Inductives_NestContInv_2
  CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3
  CL3_Verify_Inductives_ReplaceApps_1 CL3_Verify_Inductives_ReplaceApps_2 CL3_Verify_Inductives_ReplaceApps_3
  CL3_Verify_Inductives_ReplaceApps_4 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.runHoleTy_read  Model_Inductives_ContN2.lean:507 *)
Theorem CL_Model_runHoleTy_read:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum) (mm:num) (ty:CL_Expr).
          CL_Model_FormerRead L env mp D mm ty ==>
          (!(lps:CL_Name list) (hi:num) (us:CL_Level list) (ds:CL_Expr list).
             (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) ==>
             (!(dsa:CL_Term_Term list).
                CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
                LENGTH (D.pars mm (CL_Level_substFn phi lps us)) = LENGTH ds ==>
                IS_SOME (CL_Expr_stripPis (LENGTH ds) ty) ==>
                (!(cty:CL_Expr).
                   CL_instPisWith ds (CL_Expr_instantiateLevelParams lps us ty) = SOME cty ==>
                   (?(ab:CL_Term_Term list) (u:num).
                      CL_Verify_denote (FST mp) env (CL_Level_substFn phi lps us) 0 ty =
                        SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) /\
                      LENGTH ab =
                        LENGTH
                          (D.pars mm (CL_Level_substFn phi lps us) ++
                             D.ids mm (CL_Level_substFn phi lps us)) /\
                      (!(rho:num -> 'V).
                         CL_Model_WellDenotedTy L rho (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u))) /\
                      CL_Verify_denote (FST mp) env phi hi cty =
                        SOME
                          (CL_Semantics_mkPisAV
                             (CL_Term_Term_substTele
                                (CL_Model_substTau (LENGTH ds) hi
                                   (\(i:num). CL_List_getD dsa i CL_Term_instInhabitedTerm))
                                0
                                (DROP (LENGTH ds) ab))
                             (CL_Term_Term_sort u)) /\
                      (!(rho:num -> 'V).
                         CL_Semantics_SpineFit L (\(j:num). rho (j + hi)) (TAKE (LENGTH ds) ab)
                           (MAP (CL_Semantics_interp L rho) dsa) ==>
                         CL_Semantics_SpineFit L (\(j:num). rho (j + hi))
                           (D.pars mm (CL_Level_substFn phi lps us))
                           (MAP (CL_Semantics_interp L rho) dsa) ==>
                         CL_Semantics_interp L (CL_Model_keyFrame L dsa hi rho)
                           (CL_Semantics_mkPisAV (DROP (LENGTH ds) ab) (CL_Term_Term_sort u)) =
                           CL_Semantics_interp L (CL_Model_keyFrame L dsa hi rho)
                             (CL_Semantics_mkPisAV (D.ids mm (CL_Level_substFn phi lps us))
                                (CL_Term_Term_sort (D.w (CL_Level_substFn phi lps us)))))))))))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Model_FormerRead _ _ _ _ _ _` mp_tac >>
  simp [CL_Model_FormerRead_def] >> strip_tac >>
  qpat_x_assum `!psi. ?ab u. _` (qspec_then `CL_Level_substFn phi lps us` strip_assume_tac) >>
  qexistsl_tac [`ab`,`u`] >> simp [] >>
  `LENGTH ds <= LENGTH ab` by (fs [LENGTH_APPEND] >> decide_tac) >>
  conj_tac >-
    (qpat_assum `CL_SetTheory L` (fn th =>
       mp_tac (MATCH_MP CL_Model_instTele_read th)) >>
     disch_then (qspecl_then [`env`,`phi`,`mp`] mp_tac) >>
     impl_tac >- simp [] >>
     disch_then (qspec_then `ty` mp_tac) >> impl_tac >- simp [] >>
     disch_then (qspecl_then [`lps`,`hi`,`us`,`ds`] mp_tac) >> impl_tac >- simp [] >>
     disch_then (qspec_then `dsa` mp_tac) >> impl_tac >- simp [] >>
     disch_then (qspecl_then [`ab`,`u`] mp_tac) >>
     impl_tac >- simp [] >> impl_tac >- simp [] >> impl_tac >- simp [] >>
     disch_then (qspec_then `cty` mp_tac) >> simp []) >>
  rpt strip_tac >> simp [CL_Model_keyFrame_def] >>
  qpat_assum `CL_SetTheory L` (fn th =>
    mp_tac (MATCH_MP CL_Semantics_mkPisAV_tail_eq th)) >>
  disch_then (qspecl_then [`TAKE (LENGTH ds) ab`, `D.pars mm (CL_Level_substFn phi lps us)`,
    `DROP (LENGTH ds) ab`, `D.ids mm (CL_Level_substFn phi lps us)`,
    `\j. rho (j + hi)`, `\j. rho (j + hi)`, `MAP (CL_Semantics_interp L rho) dsa`,
    `u`, `D.w (CL_Level_substFn phi lps us)`] mp_tac) >>
  simp [TAKE_DROP, LENGTH_TAKE, LENGTH_DROP] >>
  fs [LENGTH_APPEND] >> decide_tac
QED

(* Lean: ConLeche.Model.runRest_agree  Model_Inductives_ContN2.lean:545 *)
Theorem CL_Model_runRest_agree:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum) (mm:num) (ty:CL_Expr).
          CL_Model_FormerRead L env mp D mm ty ==>
          (!(ctx:CL_NestCtx) (hi:num) (lps:CL_Name list) (us:CL_Level list) (ds:CL_Expr list) (nI:num) (cty:CL_Expr) (c:CL_Name).
             CL_NestInstFacts ctx hi (<| cname := c ; lvls := us ; ds := ds |> : CL_NestKey) lps ty nI cty ==>
             LENGTH (D.pars mm (CL_Level_substFn phi lps us)) = LENGTH ds ==>
             (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) ==>
             (!(dsa:CL_Term_Term list).
                CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
                (?(ab:CL_Term_Term list) (u:num).
                   CL_Verify_denote (FST mp) env (CL_Level_substFn phi lps us) 0 ty =
                     SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) /\
                   LENGTH ab =
                     LENGTH
                       (D.pars mm (CL_Level_substFn phi lps us) ++ D.ids mm (CL_Level_substFn phi lps us)) /\
                   (!(rho:num -> 'V).
                      CL_Model_WellDenotedTy L rho (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u))) /\
                   LENGTH (D.ids mm (CL_Level_substFn phi lps us)) = nI /\
                   (!(rho:num -> 'V).
                      CL_Semantics_SpineFit L (\(j:num). rho (j + hi)) (TAKE (LENGTH ds) ab)
                        (MAP (CL_Semantics_interp L rho) dsa) ==>
                      CL_Semantics_SpineFit L (\(j:num). rho (j + hi))
                        (D.pars mm (CL_Level_substFn phi lps us))
                        (MAP (CL_Semantics_interp L rho) dsa) ==>
                      CL_Semantics_interp L (CL_Model_keyFrame L dsa hi rho)
                        (CL_Semantics_mkPisAV (DROP (LENGTH ds) ab) (CL_Term_Term_sort u)) =
                        CL_Semantics_interp L (CL_Model_keyFrame L dsa hi rho)
                          (CL_Semantics_mkPisAV (D.ids mm (CL_Level_substFn phi lps us))
                             (CL_Term_Term_sort (D.w (CL_Level_substFn phi lps us))))) /\
                   (!(rho:num -> 'V) (rho':num -> 'V).
                      CL_Semantics_AgreeOff (CL_Model_holeP hi ctx.nP hi) rho rho' ==>
                      CL_Semantics_interp L (CL_Model_keyFrame L dsa hi rho)
                        (CL_Semantics_mkPisAV (DROP (LENGTH ds) ab) (CL_Term_Term_sort u)) =
                        CL_Semantics_interp L (CL_Model_keyFrame L dsa hi rho')
                          (CL_Semantics_mkPisAV (DROP (LENGTH ds) ab) (CL_Term_Term_sort u))))))))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_NestInstFacts _ _ _ _ _ _ _` mp_tac >>
  simp [CL_NestInstFacts_def] >> strip_tac >>
  qpat_assum `CL_SetTheory L` (fn th =>
    mp_tac (MATCH_MP CL_Model_runHoleTy_read th)) >>
  disch_then (qspecl_then [`env`,`phi`,`mp`] mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`D`,`mm`,`ty`] mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`lps`,`hi`,`us`,`ds`] mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspec_then `dsa` mp_tac) >>
  impl_tac >- simp [] >> impl_tac >- simp [] >> impl_tac >- simp [] >>
  disch_then (qspec_then `cty` mp_tac) >>
  impl_tac >- simp [] >> strip_tac >>
  `CL_Model_PiDomsFree ctx.names ctx.nP hi cty` by
    (qpat_assum `SND (CL_Expr_piBinders cty) = CL_Expr_sort _` (fn th =>
       irule (MATCH_MP (SIMP_RULE (srw_ss()) [] CL_Model_piDomsFree_of_binders) th)) >>
     simp []) >>
  `CL_Expr_WScoped hi cty` by
    (qspecl_then [`hi`,`ds`,`CL_Expr_instantiateLevelParams lps us ty`,`cty`]
       mp_tac CL_wscoped_instPisWith >>
     impl_tac >- metis_tac [] >>
     impl_tac >-
       (irule CL_Expr_WScoped_of_not_hasFvar >>
        fs [CL_Model_FormerRead_def, CL_Expr_hasFvar_instantiateLevelParams]) >>
     simp []) >>
  qpat_assum `CL_SetTheory L` (fn th =>
    mp_tac (MATCH_MP CL_Model_noBVarTele_of_piDomsFree th)) >>
  disch_then (qspecl_then [`env`, `FST mp`] mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`phi`,`ctx.names`,`ctx.nP`,`hi`,`CL_Model_piCount cty`,`cty`,`hi`,
    `CL_Semantics_mkPisAV (CL_Term_Term_substTele
      (CL_Model_substTau (LENGTH ds) hi (\i. CL_List_getD dsa i CL_Term_instInhabitedTerm))
      0 (DROP (LENGTH ds) ab)) (CL_Term_Term_sort u)`] mp_tac) >>
  simp [] >> strip_tac >>
  drule CL_Model_mkPisAV_sort_eq >> strip_tac >>
  qexistsl_tac [`ab`,`u`] >> simp [] >>
  conj_tac >-
    (qpat_x_assum `CL_Term_Term_substTele _ _ _ = _` (mp_tac o AP_TERM ``LENGTH : CL_Term_Term list -> num``) >>
     fs [CL_Model_substTele_length, CL_Model_piCount_eq_length, LENGTH_DROP, LENGTH_APPEND] >>
     decide_tac) >>
  rpt strip_tac >>
  `LENGTH ds = LENGTH dsa` by metis_tac [CL_Model_DenoteSpine_length_eq] >>
  qpat_assum `CL_SetTheory L` (fn th =>
    qspecl_then [`dsa`,`hi`,`DROP (LENGTH ds) ab`,`u`]
      (fn eq => PURE_REWRITE_TAC [GSYM eq])
      (MATCH_MP CL_Model_interp_substTele_key th)) >>
  qpat_assum `LENGTH ds = LENGTH dsa` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  qpat_assum `CL_SetTheory L` (fn th =>
    qspecl_then [`CL_Term_Term_sort u`,
      `CL_Term_Term_substTele
        (CL_Model_substTau (LENGTH ds) hi (\i. CL_List_getD dsa i CL_Term_instInhabitedTerm))
        0 (DROP (LENGTH ds) ab)`, `rho`, `rho'`] mp_tac
      (MATCH_MP CL_Model_TeleEq_tower th)) >>
  impl_tac >-
    (qpat_assum `CL_SetTheory L` (fn th =>
       qspecl_then [`CL_Term_Term_substTele
                      (CL_Model_substTau (LENGTH ds) hi (\i. CL_List_getD dsa i CL_Term_instInhabitedTerm))
                      0 (DROP (LENGTH ds) ab)`,
                    `CL_Model_holeP hi ctx.nP hi`, `rho`, `rho'`] mp_tac
         (MATCH_MP CL_Model_teleEq_of_noBVarTele th)) >>
     simp [] >> metis_tac []) >>
  simp [CL_Semantics_interp_def]
QED


(* Lean: ConLeche.Model.n2_tower  Model_Inductives_ContN2.lean:593 *)
Theorem CL_Model_n2_tower:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum) (mm:num) (ty:CL_Expr).
          CL_Model_FormerRead L env mp D mm ty ==>
          (!(ctx:CL_NestCtx) (hi:num) (lps:CL_Name list) (us:CL_Level list) (ds:CL_Expr list) (nI:num) (cty:CL_Expr) (c:CL_Name).
             CL_NestInstFacts ctx hi (<| cname := c ; lvls := us ; ds := ds |> : CL_NestKey) lps ty nI cty ==>
             LENGTH (D.pars mm (CL_Level_substFn phi lps us)) = LENGTH ds ==>
             (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) ==>
             (!(dsa:CL_Term_Term list).
                CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
                (?(ab:CL_Term_Term list).
                   (?(u:num).
                      CL_Verify_denote (FST mp) env (CL_Level_substFn phi lps us) 0 ty =
                        SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u))) /\
                   LENGTH (D.ids mm (CL_Level_substFn phi lps us)) = nI /\
                   (!(rho:num -> 'V) (rho':num -> 'V).
                      CL_Semantics_AgreeOff (CL_Model_holeP hi ctx.nP hi) rho rho' ==>
                      CL_Semantics_SpineFit L (\(j:num). rho (j + hi)) (TAKE (LENGTH ds) ab)
                        (MAP (CL_Semantics_interp L rho) dsa) ==>
                      CL_Semantics_SpineFit L (\(j:num). rho (j + hi))
                        (D.pars mm (CL_Level_substFn phi lps us))
                        (MAP (CL_Semantics_interp L rho) dsa) ==>
                      CL_Semantics_SpineFit L (\(j:num). rho' (j + hi)) (TAKE (LENGTH ds) ab)
                        (MAP (CL_Semantics_interp L rho') dsa) ==>
                      CL_Semantics_SpineFit L (\(j:num). rho' (j + hi))
                        (D.pars mm (CL_Level_substFn phi lps us))
                        (MAP (CL_Semantics_interp L rho') dsa) ==>
                      CL_Semantics_interp L (CL_Model_keyFrame L dsa hi rho)
                        (CL_Semantics_mkPisAV (D.ids mm (CL_Level_substFn phi lps us))
                           (CL_Term_Term_sort (D.w (CL_Level_substFn phi lps us)))) =
                        CL_Semantics_interp L (CL_Model_keyFrame L dsa hi rho')
                          (CL_Semantics_mkPisAV (D.ids mm (CL_Level_substFn phi lps us))
                             (CL_Term_Term_sort (D.w (CL_Level_substFn phi lps us))))))))))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_SetTheory L` (fn th =>
    mp_tac (MATCH_MP CL_Model_runRest_agree th)) >>
  disch_then (qspecl_then [`env`,`phi`,`mp`] mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`D`,`mm`,`ty`] mp_tac) >>
  impl_tac >- simp [] >>
  disch_then (qspecl_then [`ctx`,`hi`,`lps`,`us`,`ds`,`nI`,`cty`,`c`] mp_tac) >>
  impl_tac >- simp [] >> impl_tac >- simp [] >> impl_tac >- simp [] >>
  disch_then (qspec_then `dsa` mp_tac) >>
  impl_tac >- simp [] >> strip_tac >>
  qexists_tac `ab` >>
  conj_tac >- (qexists_tac `u` >> simp []) >>
  simp [] >> rpt strip_tac >>
  qpat_assum `!r. CL_Semantics_SpineFit _ _ _ _ ==> _` (fn th =>
    qspec_then `rho` mp_tac th >> impl_tac >- simp [] >> impl_tac >- simp [] >>
    disch_then (fn eq => ONCE_REWRITE_TAC [GSYM eq]) >>
    qspec_then `rho'` mp_tac th >> impl_tac >- simp [] >> impl_tac >- simp [] >>
    disch_then (fn eq => ONCE_REWRITE_TAC [GSYM eq])) >>
  qpat_assum `!r r'. CL_Semantics_AgreeOff _ r r' ==> _`
    (qspecl_then [`rho`,`rho'`] mp_tac) >> simp []
QED
