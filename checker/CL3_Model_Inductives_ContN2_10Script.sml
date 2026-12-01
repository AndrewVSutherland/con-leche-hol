Theory CL3_Model_Inductives_ContN2_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Level CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_FieldTele CLT_Kernel_ExprOps CLT_Semantics_Tower_TowerKit CLT_Kernel_Env
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Level CLT_Verify_Shift CLT_Model_Currency
  CLT_Verify_Denote_Lemmas CL_Verify_Level_1 CLT_Verify_Denote CL3_Kernel_Inductives_Positivity_1
  CL3_Model_Inductives_FamilyRun_1 CL3_Model_Inductives_FamilyRun_2 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Reading_SubstFvars_1 CL3_Verify_Inductives_NestContInv_1
  CL3_Verify_Inductives_NestContInv_2 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2
  CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3
  CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6
  CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.n2_sortV  Model_Inductives_ContN2.lean:683 *)
Theorem CL_Model_n2_sortV:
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
                   (!(rho:num -> 'V).
                      CL_Semantics_SpineFit L (\(j:num). rho (j + hi)) (TAKE (LENGTH ds) ab)
                        (MAP (CL_Semantics_interp L rho) dsa) ==>
                      CL_Semantics_SpineFit L (\(j:num). rho (j + hi))
                        (D.pars mm (CL_Level_substFn phi lps us))
                        (MAP (CL_Semantics_interp L rho) dsa) ==>
                      (!(is:'V list).
                         CL_Semantics_SpineFit L (CL_Model_keyFrame L dsa hi rho)
                           (D.ids mm (CL_Level_substFn phi lps us))
                           is ==>
                         D.w (CL_Level_substFn phi lps us) = CL_Level_eval phi ctx.sort)))))))
Proof
  rpt strip_tac >> fs [CL_NestInstFacts_def] >>
  qpat_x_assum `CL_SetTheory L` (fn h => ASSUME_TAC h >>
    mp_tac (Q.SPECL [`env`, `phi`, `mp`]
      (MATCH_MP CL_Model_runHoleTy_read h))) >>
  simp [] >>
  disch_then (qspecl_then [`D`, `mm`, `ty`] mp_tac) >> simp [] >>
  disch_then (qspecl_then [`lps`, `hi`, `us`, `ds`] mp_tac) >> simp [] >>
  disch_then (qspec_then `dsa` mp_tac) >> simp [] >>
  strip_tac >> qexists_tac `ab` >> conj_tac >- metis_tac [] >>
  rpt strip_tac >>
  `CL_Model_PiEndsSort s cty` by metis_tac [CL_Model_piEndsSort_of_binders] >>
  `u = CL_Level_eval phi s` by
    (qpat_x_assum `CL_Verify_denote (FST mp) env phi hi cty = SOME _`
       (fn h => ASSUME_TAC h >>
          qpat_x_assum `CL_SetTheory L` (fn hL =>
            qpat_x_assum `CL_Model_EnvModel L env (FST mp)` (fn hm =>
              mp_tac (MATCH_MP
                (Q.SPECL [`phi`, `s`, `CL_Model_piCount cty`, `cty`, `hi`, `^(rand (rhs (concl h)))`]
                   (MATCH_MP (Q.SPECL [`env`, `FST mp`]
                     (MATCH_MP CL_Model_denote_piEndsSort hL)) hm)) (REFL ``CL_Model_piCount cty``))))) >>
     simp [] >> metis_tac [CL_Model_mkPisAV_sort_eq]) >>
  `LENGTH (D.ids mm (CL_Level_substFn phi lps us)) = LENGTH (DROP (LENGTH ds) ab)`
    by (simp [LENGTH_DROP, LENGTH_APPEND] >> decide_tac) >>
  qpat_assum `!r. CL_Semantics_SpineFit _ _ (TAKE _ ab) _ ==> _`
    (qspec_then `rho` (fn h =>
      qpat_assum `CL_Semantics_SpineFit L _ (TAKE _ ab) _` (fn hR =>
      qpat_assum `CL_Semantics_SpineFit L _ (D.pars _ _) _` (fn hD =>
        ASSUME_TAC (SYM (MP (MP (BETA_RULE h) hR) hD)))))) >>
  `D.w (CL_Level_substFn phi lps us) = u`
    by (qpat_assum `CL_SetTheory L` (fn hL =>
          Q.SPECL_THEN [`D.ids mm (CL_Level_substFn phi lps us)`, `DROP (LENGTH ds) ab`,
            `CL_Model_keyFrame L dsa hi rho`, `CL_Model_keyFrame L dsa hi rho`, `is`,
            `D.w (CL_Level_substFn phi lps us)`, `u`]
            (fn h =>
              qpat_assum `LENGTH (D.ids _ _) = LENGTH (DROP _ ab)` (fn hl =>
              qpat_assum `CL_Semantics_interp _ _ (CL_Semantics_mkPisAV (D.ids _ _) _) = _` (fn he =>
              qpat_assum `CL_Semantics_SpineFit L _ (D.ids _ _) is` (fn hf =>
                ACCEPT_TAC (CONJUNCT2 (MP (MP (MP h hl) he) hf))))))
            (MATCH_MP CL_Semantics_spineFit_of_mkPisAV_eq hL))) >>
  metis_tac [CL_Level_isEquiv_sound]
QED
