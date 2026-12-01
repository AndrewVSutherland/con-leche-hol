Theory CL3_Model_Inductives_ContLeaf_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_SetTheory_Core CLT_Kernel_Env CLT_Kernel_Expr CLT_Semantics_Interp
  CLT_SetTheory_Derive_Graphs CL_Semantics_Sat_1 CLT_Term_Subst CLT_Semantics_Sat CLT_Model_Env_EnvModel
  CLT_Verify_Level CLT_Verify_Shift CLT_Model_Currency CLT_Verify_Denote_Lemmas CLT_Kernel_ExprOps
  CLT_Verify_Denote CLT_Model_Rules_Motive CLT_SetTheory_Derive_LfpFam CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2 CL3_Model_Inductives_NestPosMono_1
  CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3 CL3_Model_Inductives_StructEntryKit_1
  CL3_Model_Inductives_StructEntryKit_2 CL3_Model_Inductives_StructEntryKit_3
  CL3_Model_Inductives_StructEntryKit_4 CL3_Model_Inductives_StructEntryKit_5
  CL3_Model_Inductives_StructEntryKit_6 CL3_Model_Inductives_StructEntryKit_7
  CL3_Model_Inductives_StructEntryKit_8 CL3_Model_Inductives_StructEntryKit_9 CL3_Model_Inductives_SumKit_1
  CL3_Model_Inductives_SumKit_2 CL3_Model_Inductives_SumKit_3 CL3_Model_Inductives_SumKit_4
  CL3_Model_Inductives_SumKit_5 CL3_Model_Inductives_SumKit_6 CL3_Model_Inductives_SumKit_7
  CL3_Model_Inductives_SumKit_8 CL3_Model_Inductives_SumKit_9 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8
  CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10 CL3_Semantics_Tower_FixTower_1
  CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4
  CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7
  CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10
  CL3_Model_Inductives_ContFrame_1 CL3_Model_Inductives_ContFrame_2 CL3_Model_Inductives_ContFrame_3
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5
  CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10
  CL3_Model_NatEqs_11 CL3_Model_Inductives_StructFrameKit_1 CL3_Model_Inductives_StructFrameKit_2
  CL3_Model_Inductives_StructFrameKit_3 CL3_Model_Inductives_StructFrameKit_4
  CL3_Model_Inductives_StructFrameKit_5 CL3_Model_Inductives_StructFrameKit_6
  CL3_Model_Inductives_StructFrameKit_7 CL3_Model_Inductives_StructFrameKit_8
  CL3_Model_Inductives_StructFrameKit_9 CL3_Model_Inductives_StructFrameKit_10 CL3_Model_Inductives_ContLeaf_1
  CL3_Model_Inductives_ContLeaf_2 CL3_Model_Inductives_ContLeaf_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.fitRel  Model_Inductives_ContLeaf.lean:123 *)
Definition CL_Model_fitRel_def:
  (CL_Model_fitRel : 'V CL_SetTheory_ops -> ((num -> 'V) -> (num -> 'V) -> bool) -> 'V CL_Model_LfpDatum -> (CL_Name -> num) -> CL_Term_Term list -> num -> (num -> 'V) -> (num -> 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (R:(num -> 'V) -> (num -> 'V) -> bool)
    (D:'V CL_Model_LfpDatum)
    (psi:CL_Name -> num)
    (dsa:CL_Term_Term list)
    (hi:num)
    (rho:num -> 'V)
    (rho':num -> 'V) <=>
    (R rho rho' /\ CL_Model_KeyFit L D psi dsa hi rho /\ CL_Model_KeyFit L D psi dsa hi rho')
End

Theorem CL4_lfpClause[local]:
  CL_Model_EnvModelM L env b lb /\ MEM D lb ==> CL_Model_LfpClause L b D
Proof
  simp[CL_Model_EnvModelM_def]
QED

Theorem CL4_clause_facts[local]:
  CL_Model_LfpClause L acval D ==>
    (!mm. mm < D.k ==> !psi. LENGTH (D.pars mm psi) = LENGTH (D.params psi)) /\
    (!mm. mm < D.k ==> !psi rho.
         CL_Semantics_Sat L (REVERSE (D.pars mm psi)) rho ==>
         CL_Semantics_Sat L (REVERSE (D.params psi)) rho) /\
    (!mm. mm < D.k ==>
       !psi rho ass is.
         CL_Semantics_SpineFit L rho (D.params psi) ass ==>
         CL_Semantics_SpineFit L (CL_Semantics_consList ass rho)
           (D.ids mm psi) is ==>
         FOLDL (CL_SetTheory_app L)
           (CL_Semantics_interp L rho
              (acval (CL_Model_LfpDatum_member D mm) psi)) (ass ++ is) =
         CL_SetTheory_app L
           (CL_Model_LfpDatum_carrier L D psi (CL_Semantics_consList ass rho)
              mm) (CL_Semantics_tupW L (D.u mm psi) is))
Proof
  REWRITE_TAC[CL_Model_LfpClause_def] >> strip_tac >> rpt conj_tac >>
  first_assum ACCEPT_TAC
QED

Theorem CL4_dropV[local]:
  CL_Model_dropV n rho = (\i. rho (i + n))
Proof
  simp[FUN_EQ_THM, CL_Model_dropV_def]
QED

(* Lean: ConLeche.Model.keyLeaf  Model_Inductives_ContLeaf.lean:128 *)
Theorem CL_Model_keyLeaf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(mm:num).
             mm < D.k ==>
             (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
                CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) ==>
                (!(us:CL_Level list) (dep:num) (b:num).
                   b <= dep ==>
                   (!(ds:CL_Expr list) (is:CL_Expr list) (wa:CL_Term_Term).
                      CL_Verify_denote (FST mp) env phi dep
                        (CL_Expr_mkAppN (CL_Expr_const (CL_Model_LfpDatum_member D mm) us) (ds ++ is)) =
                        SOME wa ==>
                      LENGTH ds = LENGTH (D.params (CL_Level_substFn phi cv.levelParams us)) ==>
                      LENGTH is = LENGTH (D.ids mm (CL_Level_substFn phi cv.levelParams us)) ==>
                      (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped b x) ==>
                      (!(dsa:CL_Term_Term list).
                         CL_Verify_DenoteSpine (FST mp) env phi b ds dsa ==>
                         LENGTH us = LENGTH cv.levelParams /\
                         (?(isa:CL_Term_Term list).
                            CL_Verify_DenoteSpine (FST mp) env phi dep is isa /\
                            (!(rho:num -> 'V).
                               CL_Model_WellDenotedTy L rho wa ==>
                               CL_Semantics_Sat L
                                 (REVERSE (D.params (CL_Level_substFn phi cv.levelParams us)))
                                 (CL_Model_keyFrame L dsa b (CL_Model_dropV (dep - b) rho)) /\
                               CL_Semantics_SpineFit L
                                 (CL_Model_keyFrame L dsa b (CL_Model_dropV (dep - b) rho))
                                 (D.ids mm (CL_Level_substFn phi cv.levelParams us))
                                 (MAP (CL_Semantics_interp L rho) isa) /\
                               CL_Semantics_interp L rho wa =
                                 CL_SetTheory_app L
                                   (CL_Model_LfpDatum_carrier L D (CL_Level_substFn phi cv.levelParams us)
                                      (CL_Model_keyFrame L dsa b (CL_Model_dropV (dep - b) rho))
                                      mm)
                                   (CL_Semantics_tupW L (D.u mm (CL_Level_substFn phi cv.levelParams us))
                                      (MAP (CL_Semantics_interp L rho) isa)))))))))))
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  qabbrev_tac `psi = CL_Level_substFn phi cv.levelParams us` >>
  `CL_Model_LfpClause L (FST mp) D` by metis_tac[CL4_lfpClause] >>
  drule_then strip_assume_tac CL4_clause_facts >>
  drule_then (drule_then (qspec_then `phi` mp_tac)) CL_Model_keyFit_of_wd >>
  simp[] >>
  disch_then (drule_then (drule_then drule)) >>
  disch_then (qspecl_then [`us`,`dep`,`ds ++ is`,`wa`] mp_tac) >>
  simp[] >>
  strip_tac >>
  drule_then strip_assume_tac CL_Model_DenoteSpine_split >>
  drule_then (drule_then (qspecl_then [`phi`,`b`,`dep`] mp_tac)) CL_Model_DenoteSpine_lift >>
  simp[] >> disch_then (drule_then drule) >> strip_tac >>
  `vs1 = MAP (\x. CL_Term_Term_liftN (dep - b) x 0) dsa` by metis_tac[CL_Model_DenoteSpine_unique] >>
  rpt BasicProvers.VAR_EQ_TAC >>
  qexists_tac `vs2` >>
  asm_simp_tac std_ss [] >>
  gen_tac >>
  strip_tac >>
  qabbrev_tac `tau = (\j. CL_Model_dropV (dep - b) rho (j + b))` >>
  qabbrev_tac `ass = MAP (CL_Semantics_interp L (CL_Model_dropV (dep - b) rho)) dsa` >>
  `MAP (CL_Semantics_interp L rho) (MAP (\x. CL_Term_Term_liftN (dep - b) x 0) dsa) = ass` by
    (simp[Abbr `ass`, MAP_MAP_o, MAP_EQ_f, CL_Model_interp_liftN_drop, CL4_dropV]) >>
  `CL_Model_keyFrame L dsa b (CL_Model_dropV (dep - b) rho) = CL_Semantics_consList ass tau` by
    simp[CL_Model_keyFrame_def, Abbr `ass`, Abbr `tau`] >>
  pop_assum (fn th => REWRITE_TAC [th]) >>
  qpat_x_assum `!rho. CL_Model_WellDenotedTy _ _ _ ==> _` (qspec_then `rho` mp_tac) >>
  asm_simp_tac std_ss [MAP_APPEND] >>
  disch_then (qspec_then `tau` assume_tac) >>
  drule_then drule CL_Semantics_spineFit_append_inv >>
  strip_tac >>
  `LENGTH ass = LENGTH dsa` by simp[Abbr `ass`] >>
  `LENGTH ds = LENGTH dsa` by metis_tac[CL_Model_DenoteSpine_length_eq] >>
  `LENGTH as1 = LENGTH (D.pars mm psi)` by metis_tac[CL_Semantics_SpineFit_length_eq] >>
  `LENGTH as1 = LENGTH ass` by metis_tac[] >>
  `as1 = ass /\ as2 = MAP (CL_Semantics_interp L rho) vs2` by metis_tac[APPEND_11_LENGTH] >>
  qpat_x_assum `as1 = ass` SUBST_ALL_TAC >>
  qpat_x_assum `as2 = _` SUBST_ALL_TAC >>
  `CL_Semantics_Sat L (REVERSE (D.pars mm psi)) (CL_Semantics_consList ass tau)` by
    (`CL_Semantics_Sat L [] tau` by simp[CL_Semantics_Sat_nil] >>
     drule_then (drule_then drule) CL_Model_sat_of_spineFit >> simp[]) >>
  `CL_Semantics_Sat L (REVERSE (D.params psi)) (CL_Semantics_consList ass tau)` by metis_tac[] >>
  `CL_Semantics_SpineFit L tau (D.params psi) ass` by
    (irule CL_Model_spineFit_of_sat_consList >> asm_simp_tac std_ss []) >>
  `CL_Semantics_interp L rho (FST mp (CL_Model_LfpDatum_member D mm) psi) =
   CL_Semantics_interp L tau (FST mp (CL_Model_LfpDatum_member D mm) psi)` by
    metis_tac[CL_Model_acval_interp_closed] >>
  qpat_x_assum `!mm. mm < D.k ==> !psi rho ass is. _` (qspec_then `mm` mp_tac) >>
  asm_simp_tac std_ss [] >>
  disch_then (qspecl_then [`psi`,`tau`,`ass`,`MAP (CL_Semantics_interp L rho) vs2`] mp_tac) >>
  asm_simp_tac std_ss [] >>
  strip_tac >>
  drule_then (fn th => REWRITE_TAC [th]) CL_Model_interp_mkAppN_foldl >>
  asm_simp_tac std_ss [MAP_APPEND]
QED

(* Lean: ConLeche.Model.monoOn_of_famLe  Model_Inductives_ContLeaf.lean:190 *)
Theorem CL_Model_monoOn_of_famLe:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(mm:num).
             mm < D.k ==>
             (!(cv:CL_ConstantVal) (caps:CL_IndCaps).
                CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) ==>
                (!(us:CL_Level list) (dep:num) (b:num).
                   b <= dep ==>
                   (!(ds:CL_Expr list) (is:CL_Expr list) (wa:CL_Term_Term).
                      CL_Verify_denote (FST mp) env phi dep
                        (CL_Expr_mkAppN (CL_Expr_const (CL_Model_LfpDatum_member D mm) us) (ds ++ is)) =
                        SOME wa ==>
                      LENGTH ds = LENGTH (D.params (CL_Level_substFn phi cv.levelParams us)) ==>
                      LENGTH is = LENGTH (D.ids mm (CL_Level_substFn phi cv.levelParams us)) ==>
                      (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped b x) ==>
                      (!(dsa:CL_Term_Term list).
                         CL_Verify_DenoteSpine (FST mp) env phi b ds dsa ==>
                         (!(Deltaa:CL_Term_Term list) (R:(num -> 'V) -> (num -> 'V) -> bool).
                            (!(rho:num -> 'V) (rho':num -> 'V).
                               R rho rho' ==>
                               CL_Semantics_Sat L Deltaa rho /\ CL_Semantics_Sat L Deltaa rho') ==>
                            CL_Model_Rules_GradedTy L Deltaa wa ==>
                            (!(isa:CL_Term_Term list).
                               CL_Verify_DenoteSpine (FST mp) env phi dep is isa ==>
                               (!(v:CL_Term_Term). MEM v isa ==> CL_Semantics_ConstOn L R v)) ==>
                            (!(rho:num -> 'V) (rho':num -> 'V).
                               R rho rho' ==>
                               CL_Model_KeyFit L D (CL_Level_substFn phi cv.levelParams us) dsa b
                                 (CL_Model_dropV (dep - b) rho) ==>
                               CL_Model_KeyFit L D (CL_Level_substFn phi cv.levelParams us) dsa b
                                 (CL_Model_dropV (dep - b) rho') ==>
                               CL_SetTheory_FamLe L
                                 (CL_Model_LfpDatum_idx L D (CL_Level_substFn phi cv.levelParams us)
                                    (CL_Model_keyFrame L dsa b (CL_Model_dropV (dep - b) rho))
                                    mm)
                                 (CL_Model_LfpDatum_carrier L D (CL_Level_substFn phi cv.levelParams us)
                                    (CL_Model_keyFrame L dsa b (CL_Model_dropV (dep - b) rho))
                                    mm)
                                 (CL_Model_LfpDatum_carrier L D (CL_Level_substFn phi cv.levelParams us)
                                    (CL_Model_keyFrame L dsa b (CL_Model_dropV (dep - b) rho'))
                                    mm)) ==>
                            CL_Semantics_MonoOn L R wa))))))))
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  qabbrev_tac `psi = CL_Level_substFn phi cv.levelParams us` >>
  drule_then (qspecl_then [`env`,`phi`,`mp`] mp_tac) CL_Model_keyLeaf >>
  simp[] >> disch_then (drule_then (drule_then drule)) >>
  disch_then (qspecl_then [`us`,`dep`,`b`] mp_tac) >> simp[] >>
  disch_then (qspecl_then [`ds`,`is`,`wa`] mp_tac) >> simp[] >>
  disch_then drule >> strip_tac >>
  simp[CL_Semantics_MonoOn_def] >>
  rpt strip_tac >>
  `CL_Semantics_Sat L Deltaa rho /\ CL_Semantics_Sat L Deltaa rho'` by metis_tac[] >>
  `CL_Model_WellDenotedTy L rho wa /\ CL_Model_WellDenotedTy L rho' wa` by fs[CL_Model_Rules_GradedTy_def] >>
  qpat_x_assum `!rho. CL_Model_WellDenotedTy _ rho _ ==> _`
    (fn th => qspec_then `rho` mp_tac th >> qspec_then `rho'` mp_tac th) >>
  asm_simp_tac std_ss [] >>
  rpt strip_tac >>
  `MAP (CL_Semantics_interp L rho) isa = MAP (CL_Semantics_interp L rho') isa` by
    (simp[MAP_EQ_f] >> rpt strip_tac >> res_tac >> fs[CL_Semantics_ConstOn_def]) >>
  qpat_x_assum `MAP _ isa = MAP _ isa` (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th]) >> assume_tac th) >>
  `CL_Model_KeyFit L D psi dsa b (CL_Model_dropV (dep - b) rho) /\
   CL_Model_KeyFit L D psi dsa b (CL_Model_dropV (dep - b) rho')` by
    (simp[CL_Model_KeyFit_def, CL_Model_LfpDatum_FrFit_def] >> metis_tac[]) >>
  qpat_x_assum `!rho rho'. R rho rho' ==> CL_Model_KeyFit _ _ _ _ _ _ ==> _`
    (qspecl_then [`rho`,`rho'`] mp_tac) >>
  asm_simp_tac std_ss [CL_SetTheory_FamLe_def] >>
  disch_then irule >>
  asm_simp_tac std_ss [CL_Model_LfpDatum_idx_def] >>
  irule CL_Semantics_tupW_mem >>
  asm_simp_tac std_ss []
QED
