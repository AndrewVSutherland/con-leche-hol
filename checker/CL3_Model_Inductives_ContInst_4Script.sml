Theory CL3_Model_Inductives_ContInst_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Prelude CLT_Kernel_Env
  CLT_Term_Syntax CLT_SetTheory_Derive_Pt CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp
  CLT_SetTheory_Derive_Graphs CLT_Kernel_ExprOps CLT_Semantics_Sat CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_Verify_Level CLT_Verify_Shift CLT_Verify_Denote_Lemmas CLT_Verify_Denote CLT_SetModel_TupleTower
  CL3_Semantics_Interp_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Reading_SubstFvars_1 CL3_Model_Inductives_ContN2_1
  CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4
  CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7
  CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10
  CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
  CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_ContSubst_1 CL3_Model_Inductives_NestPosMono_1
  CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3 CL3_Model_Env_LfpFormer_1
  CL3_Model_Env_LfpFormer_2 CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Model_Inductives_ContCtor_1
  CL3_Model_Inductives_ContWalk_1 CL3_Model_Inductives_ContWalk_2 CL3_Model_Inductives_ContWalk_3
  CL3_Model_Inductives_ContWalk_4 CL3_Model_Inductives_ContWalk_5 CL3_Model_Inductives_ContWalk_6
  CL3_Model_Inductives_ContWalk_7 CL3_Model_Inductives_ContWalk_8 CL3_Model_Inductives_ContWalk_9
  CL3_Model_Inductives_ContWalk_10 CL3_Model_Inductives_ContWalk_11 CL3_Model_Inductives_ContWalk_12
  CL3_Model_Inductives_ContWalk_13 CL3_Model_Inductives_ContWalk_14 CL3_SetTheory_Derive_LfpTuple_1
  CL3_SetTheory_Derive_LfpTuple_2 CL3_Model_Inductives_ContLeaf_1 CL3_Model_Inductives_ContLeaf_2
  CL3_Model_Inductives_ContLeaf_3 CL3_Model_Inductives_ContLeaf_4 CL3_Model_Inductives_ContLeaf_5
  CL3_Model_Inductives_ContLeaf_6 CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4
  CL3_Model_NatEqs_5 CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9
  CL3_Model_NatEqs_10 CL3_Model_NatEqs_11 CL3_Model_Inductives_ContInst_1 CL3_Model_Inductives_ContInst_2
  CL3_Model_Inductives_ContInst_3 CL3_Model_Inductives_NestPosMono_3 CL3_Model_Inductives_SumKit_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Specialize interleaved binders and premises in declaration order. *)
fun specialize_with args finish th =
  if boolSyntax.is_imp (concl th) then
    SUBGOAL_THEN (boolSyntax.lhand (concl th))
      (fn premise => specialize_with args finish (MP th premise)) >- simp []
  else
    case args of
      [] => finish th
    | q :: qs => Q.SPEC_THEN q (specialize_with qs finish) th;

(* Lean: ConLeche.Model.instTau_frame  Model_Inductives_ContInst.lean:303 *)
Theorem CL_Model_instTau_frame:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(lps:CL_Name list).
             (!(mm:num).
                mm < D.k ==>
                (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) /\
                   cv.levelParams = lps)) ==>
             (!(us:CL_Level list).
                LENGTH us = LENGTH lps ==>
                (!(hi:num) (ds:CL_Expr list).
                   (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                   (!(dsa:CL_Term_Term list).
                      CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
                      LENGTH (D.params (CL_Level_substFn phi lps us)) = LENGTH ds ==>
                      (!(rho:num -> 'V).
                         CL_Semantics_Sat L (REVERSE (D.params (CL_Level_substFn phi lps us)))
                           (CL_Model_keyFrame L dsa hi rho) ==>
                         CL_Semantics_substE L (CL_Model_instTau L env mp phi D us hi ds) 0 rho =
                           CL_Model_LfpDatum_frame L D (CL_Level_substFn phi lps us)
                             (CL_Model_keyFrame L dsa hi rho)
                             (CL_Model_LfpDatum_carrier L D (CL_Level_substFn phi lps us)
                                (CL_Model_keyFrame L dsa hi rho)))))))))
Proof
  rpt (gen_tac ORELSE disch_tac)
  >> `LENGTH dsa = LENGTH ds` by metis_tac [CL_Model_DenoteSpine_length_eq]
  >> specialize_with [`L`,`env`,`phi`,`mp`,`D`,`lps`,`us`,`hi`,`ds`,`dsa`]
       assume_tac CL_Model_instS_read
  >> `!q. q < LENGTH ds + D.k ==>
       CL_Verify_denote (FST mp) env phi hi (CL_Model_instS D us ds q) =
       SOME (if q < LENGTH ds then CL_List_getD dsa q CL_Term_instInhabitedTerm
             else CL_Term_Term_mkAppN
               (FST mp (CL_Model_LfpDatum_member D (q - LENGTH ds))
                 (CL_Level_substFn phi lps us)) dsa)`
       by metis_tac []
  >> `CL_Semantics_frameIdx (LENGTH (D.params (CL_Level_substFn phi lps us)))
        (CL_Model_keyFrame L dsa hi rho) = MAP (CL_Semantics_interp L rho) dsa`
       by (simp [CL_Model_keyFrame_def] >> irule CL_Model_frameIdx_consList >> simp [])
  >> simp [CL_Model_instTau_def, CL_Model_substE_substTau, CL_Model_LfpDatum_frame_def]
  >> MK_COMB_TAC
  >- (AP_TERM_TAC >> irule MAP_CONG >> simp [MEM_COUNT_LIST] >> rpt strip_tac
      >> rename1 `m < D.k`
      >> `LENGTH ds + m < LENGTH ds + D.k` by decide_tac
      >> `~(LENGTH ds + m < LENGTH ds) /\ LENGTH ds + m - LENGTH ds = m` by decide_tac
      >> qpat_x_assum `!q. q < LENGTH ds + D.k ==> _` (qspec_then `LENGTH ds + m` (assume_tac o UNDISCH))
      >> simp [CL_Option_getD_def, CL_Semantics_interp_mkAppN_foldl]
      >> metis_tac [CL_Model_former_app_eq])
  >> simp [FUN_EQ_THM, CL_Model_keyFrame_def, CL_Model_consList_map_apply]
  >> Q.X_GEN_TAC `q` >> Cases_on `q < LENGTH ds` >> simp []
  >- (`LENGTH ds - (q + 1) < LENGTH ds` by decide_tac
      >> specialize_with [`L`]
           (fn th => simp [th, CL_Option_getD_def, CL_List_getD_def, oEL_THM, EL_MAP])
           CL_Model_consList_map_apply)
  >> specialize_with [`L`] (fn th => simp [th]) CL_Model_consList_map_apply
  >> TRY (AP_TERM_TAC >> decide_tac)
QED

(* Lean: ConLeche.Model.instCtor_fit  Model_Inductives_ContInst.lean:345 *)
Theorem CL_Model_instCtor_fit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(lps:CL_Name list).
             (!(mm:num).
                mm < D.k ==>
                (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) /\
                   cv.levelParams = lps)) ==>
             (!(us:CL_Level list).
                LENGTH us = LENGTH lps ==>
                (!(hi:num) (ds:CL_Expr list).
                   (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                   (!(dsa:CL_Term_Term list).
                      CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
                      LENGTH (D.params (CL_Level_substFn phi lps us)) = LENGTH ds ==>
                      (!(c:num) (j:num).
                         c < D.k ==>
                         j < D.nctors c ==>
                         (!(nF:num) (ab:CL_Term_Term list).
                            CL_Semantics_FieldsEqOn L
                              (REVERSE
                                 (D.params (CL_Level_substFn phi lps us) ++
                                    CL_Model_LfpDatum_holeTys D (CL_Level_substFn phi lps us)))
                              ab
                              (D.fields (CL_Level_substFn phi lps us) c j) ==>
                            LENGTH ab = nF ==>
                            (!(rho:num -> 'V).
                               CL_Semantics_Sat L (REVERSE (D.params (CL_Level_substFn phi lps us)))
                                 (CL_Model_keyFrame L dsa hi rho) ==>
                               (!(fs:'V list).
                                  CL_Semantics_SpineFit L rho
                                    (CL_Term_Term_substTele (CL_Model_instTau L env mp phi D us hi ds) 0 ab)
                                    fs <=>
                                    CL_Semantics_SpineFit L
                                      (CL_Model_LfpDatum_frame L D (CL_Level_substFn phi lps us)
                                         (CL_Model_keyFrame L dsa hi rho)
                                         (CL_Model_LfpDatum_carrier L D (CL_Level_substFn phi lps us)
                                            (CL_Model_keyFrame L dsa hi rho)))
                                      (D.fields (CL_Level_substFn phi lps us) c j)
                                      fs) /\
                               (!(fs:'V list).
                                  CL_Semantics_SpineFit L rho
                                    (CL_Term_Term_substTele (CL_Model_instTau L env mp phi D us hi ds) 0 ab)
                                    fs ==>
                                  (!(e:CL_Term_Term).
                                     MEM e (D.resIdx (CL_Level_substFn phi lps us) c j) ==>
                                     CL_Semantics_interp L (CL_Semantics_consList fs rho)
                                       (CL_Term_Term_substAV (CL_Model_instTau L env mp phi D us hi ds) e nF) =
                                       CL_Semantics_interp L
                                         (CL_Semantics_consList fs
                                            (CL_Model_LfpDatum_frame L D (CL_Level_substFn phi lps us)
                                               (CL_Model_keyFrame L dsa hi rho)
                                               (CL_Model_LfpDatum_carrier L D (CL_Level_substFn phi lps us)
                                                  (CL_Model_keyFrame L dsa hi rho))))
                                         e)))))))))))
Proof
  rpt (gen_tac ORELSE disch_tac)
  >> specialize_with [`L`,`env`,`phi`,`mp`,`D`,`lps`,`us`,`hi`,`ds`,`dsa`,`rho`]
       assume_tac CL_Model_instTau_frame
  >> qabbrev_tac `psi = CL_Level_substFn phi lps us`
  >> qabbrev_tac `rhop = CL_Model_keyFrame L dsa hi rho`
  >> qabbrev_tac `X = CL_Model_LfpDatum_carrier L D psi rhop`
  >> `CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi rhop) X`
      by simp [Abbr `X`, CL_Model_LfpDatum_carrier_def, CL_SetTheory_lfpTuple_mem]
  >> specialize_with [`L`,`env`,`mp`,`D`,`psi`,`rhop`,`X`]
       assume_tac CL_Model_frameVals_sat
  >> conj_tac
  >- (simp [CL_Semantics_spineFit_substTele] >> gen_tac
      >> specialize_with [`L`, `REVERSE (D.params psi ++ CL_Model_LfpDatum_holeTys D psi)`,
           `ab`, `D.fields psi c j`, `CL_Model_LfpDatum_frame L D psi rhop X`, `fs`]
           ACCEPT_TAC CL_Semantics_FieldsEqOn_spineFit_iff)
  >> rpt strip_tac
  >> `LENGTH fs = nF` by metis_tac [CL_Semantics_SpineFit_length_eq, CL_Model_substTele_length]
  >> specialize_with [`L`, `CL_Model_instTau L env mp phi D us hi ds`, `fs`, `0`, `rho`]
      (assume_tac o SIMP_RULE arith_ss []) CL_Semantics_substE_consList
  >> simp [CL_Semantics_interp_substAV]
  >> qpat_x_assum `LENGTH fs = nF` (SUBST1_TAC o GSYM) >> simp []
QED

(* Lean: ConLeche.Model.instCtor_decode  Model_Inductives_ContInst.lean:384 *)
Theorem CL_Model_instCtor_decode:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(lps:CL_Name list).
             (!(mm:num).
                mm < D.k ==>
                (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) /\
                   cv.levelParams = lps)) ==>
             (!(us:CL_Level list).
                LENGTH us = LENGTH lps ==>
                (!(hi:num) (ds:CL_Expr list).
                   (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                   (!(dsa:CL_Term_Term list).
                      CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
                      LENGTH (D.params (CL_Level_substFn phi lps us)) = LENGTH ds ==>
                      (!(c:num) (j:num).
                         c < D.k ==>
                         j < D.nctors c ==>
                         (!(nF:num) (ab:CL_Term_Term list).
                            CL_Semantics_FieldsEqOn L
                              (REVERSE
                                 (D.params (CL_Level_substFn phi lps us) ++
                                    CL_Model_LfpDatum_holeTys D (CL_Level_substFn phi lps us)))
                              ab
                              (D.fields (CL_Level_substFn phi lps us) c j) ==>
                            LENGTH ab = nF ==>
                            (!(rho:num -> 'V).
                               CL_Semantics_Sat L (REVERSE (D.params (CL_Level_substFn phi lps us)))
                                 (CL_Model_keyFrame L dsa hi rho) ==>
                               (!(fs:'V list).
                                  CL_Semantics_SpineFit L rho
                                    (CL_Term_Term_substTele (CL_Model_instTau L env mp phi D us hi ds) 0 ab)
                                    fs ==>
                                  CL_Semantics_SpineFit L (CL_Model_keyFrame L dsa hi rho)
                                    (D.ids c (CL_Level_substFn phi lps us))
                                    (MAP
                                       (\(e:CL_Term_Term).
                                          CL_Semantics_interp L (CL_Semantics_consList fs rho)
                                            (CL_Term_Term_substAV (CL_Model_instTau L env mp phi D us hi ds)
                                               e
                                               nF))
                                       (D.resIdx (CL_Level_substFn phi lps us) c j)) /\
                                  CL_Model_LfpDatum_HFits L D (CL_Level_substFn phi lps us)
                                    (CL_Model_keyFrame L dsa hi rho)
                                    (CL_Model_LfpDatum_carrier L D (CL_Level_substFn phi lps us)
                                       (CL_Model_keyFrame L dsa hi rho))
                                    (CL_Semantics_tupW L (D.u c (CL_Level_substFn phi lps us))
                                       (MAP
                                          (\(e:CL_Term_Term).
                                             CL_Semantics_interp L (CL_Semantics_consList fs rho)
                                               (CL_Term_Term_substAV
                                                  (CL_Model_instTau L env mp phi D us hi ds)
                                                  e
                                                  nF))
                                          (D.resIdx (CL_Level_substFn phi lps us) c j)))
                                    c
                                    j
                                    fs /\
                                  FOLDL (CL_SetTheory_app L)
                                    (CL_Semantics_interp L rho
                                       (FST mp (D.ctorName c j) (CL_Level_substFn phi lps us)))
                                    (MAP (CL_Semantics_interp L rho) dsa ++ fs) =
                                    D.inj (CL_Level_substFn phi lps us) c j fs))))))))))
Proof
  rpt (gen_tac ORELSE disch_tac)
  >> `CL_Model_LfpClause L (FST mp) D`
      by (qpat_assum `CL_Model_EnvModel _ _ _ /\ CL_Model_EnvModelM _ _ _ _`
          (qspec_then `D` mp_tac o el 12 o CONJUNCTS o
             REWRITE_RULE [CL_Model_EnvModelM_def] o CONJUNCT2) >> simp [])
  >> `CL_Model_LfpResIdxFit L D /\ D.k <= D.N`
      by fs [CL_Model_LfpClause_def]
  >> `c < D.N` by decide_tac
  >> specialize_with [`L`,`env`,`phi`,`mp`,`D`,`lps`,`us`,`hi`,`ds`,`dsa`,`c`,`j`,`nF`,`ab`,`rho`]
       strip_assume_tac CL_Model_instCtor_fit
  >> qabbrev_tac `psi = CL_Level_substFn phi lps us`
  >> qabbrev_tac `rhop = CL_Model_keyFrame L dsa hi rho`
  >> qabbrev_tac `X = CL_Model_LfpDatum_carrier L D psi rhop`
  >> qabbrev_tac `sigf = CL_Model_LfpDatum_frame L D psi rhop X`
  >> `CL_Semantics_SpineFit L sigf (D.fields psi c j) fs` by metis_tac []
  >> `MAP (\e. CL_Semantics_interp L (CL_Semantics_consList fs rho)
        (CL_Term_Term_substAV (CL_Model_instTau L env mp phi D us hi ds) e nF))
        (D.resIdx psi c j) =
      MAP (CL_Semantics_interp L (CL_Semantics_consList fs sigf)) (D.resIdx psi c j)`
      by (irule MAP_CONG >> simp [] >> metis_tac [])
  >> simp []
  >> qabbrev_tac `is = MAP (CL_Semantics_interp L (CL_Semantics_consList fs sigf)) (D.resIdx psi c j)`
  >> `CL_Semantics_SpineFit L rhop (D.ids c psi) is`
      by (qunabbrev_tac `is` >> qunabbrev_tac `sigf` >> qunabbrev_tac `X`
          >> metis_tac [CL_Model_LfpResIdxFit_def])
  >> `CL_Semantics_IdxOk L (D.u c psi) rhop (D.ids c psi)`
      by (qpat_x_assum `CL_Model_LfpClause _ _ _`
          (mp_tac o el 2 o CONJUNCTS o REWRITE_RULE [CL_Model_LfpClause_def]) >> metis_tac [])
  >> `LENGTH (D.resIdx psi c j) = LENGTH (D.ids c psi)`
      by (`LENGTH is = LENGTH (D.ids c psi)` by metis_tac [CL_Semantics_SpineFit_length_eq]
          >> qunabbrev_tac `is` >> fs [])
  >> `CL_Model_LfpDatum_HFits L D psi rhop X (CL_Semantics_tupW L (D.u c psi) is) c j fs`
      by (fs [CL_Model_LfpDatum_HFits_def, Abbr `sigf`]
          >> rpt strip_tac >> rename1 `l < LENGTH (D.ids c psi)`
          >> `l < LENGTH (D.resIdx psi c j)` by simp []
          >> `CL_SetTheory_Tower_projS L l (CL_Semantics_tupW L (D.u c psi) is) =
               CL_List_getD is l (CL_SetTheory_pt L)` by metis_tac [CL_Semantics_projS_tupW]
          >> qunabbrev_tac `is`
          >> simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def, EL_MAP])
  >> simp []
  >> `CL_Semantics_SpineFit L (\q. rho (q + hi)) (D.params psi)
        (MAP (CL_Semantics_interp L rho) dsa)`
      by (irule CL_Model_spineFit_of_sat_consList >> simp []
          >> conj_tac
          >- metis_tac [CL_Model_DenoteSpine_length_eq]
          >> fs [Abbr `rhop`, CL_Model_keyFrame_def])
  >> `L.Mem (CL_Semantics_tupW L (D.u c psi) is) (CL_Model_LfpDatum_idx L D psi rhop c)`
      by (simp [CL_Model_LfpDatum_idx_def] >> metis_tac [CL_Semantics_tupW_mem])
  >> `CL_Semantics_interp L rho (FST mp (D.ctorName c j) psi) =
      CL_Semantics_interp L (\q. rho (q + hi)) (FST mp (D.ctorName c j) psi)`
      by metis_tac [CL_Model_acval_interp_closed]
  >> qpat_x_assum `CL_Model_LfpClause _ _ _`
      (mp_tac o el 9 o CONJUNCTS o REWRITE_RULE [CL_Model_LfpClause_def])
  >> fs [Abbr `X`, Abbr `rhop`, CL_Model_keyFrame_def]
  >> metis_tac []
QED
