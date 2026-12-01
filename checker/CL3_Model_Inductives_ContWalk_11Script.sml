Theory CL3_Model_Inductives_ContWalk_11
Ancestors
  list rich_list indexedLists option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Env_EnvModel
  CLT_Rules_Rel CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted CLT_SetTheory_Core
  CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT3_Kernel_Inductives_FieldTele CLT_Model_Currency
  CLT_Model_Rules_Inputs CLT_Model_Rules_Motive CLT_Semantics_Sat CLT_SetTheory_Derive_Graphs
  CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_LfpTuple CLT_Verify_Denote_Lemmas CLT_Verify_InferLeaves
  CLT_Verify_Level CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CL_Model_CtxOkKit_1 CLT_SetTheory_Derive_TypeU CL_Semantics_Sat_1 CL_Kernel_Name_1
  CL_Verify_Denote_Inst_1 CL_Model_Env_EnvModel_1 CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3
  CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Verify_Inductives_NestContInv_1 CL3_Verify_Inductives_NestContInv_2
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Kernel_TypeChecker_1 CL3_Model_CtxOkP_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_ContLeaf_1
  CL3_Model_Inductives_ContLeaf_2 CL3_Model_Inductives_ContLeaf_3 CL3_Model_Inductives_ContLeaf_4
  CL3_Model_Inductives_ContLeaf_5 CL3_Model_Inductives_ContLeaf_6 CL3_Model_Inductives_ContN2_1
  CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4
  CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7
  CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10
  CL3_Model_Inductives_FamilyRun_1 CL3_Model_Inductives_FamilyRun_2 CL3_Model_Reading_SubstFvars_1
  CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Semantics_NoBVar_1 CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2
  CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2
  CL3_Model_Env_BlockLfpTup_1 CL3_Model_Env_BlockLfpTup_2 CL3_Model_Inductives_ContWalk_1
  CL3_Model_Inductives_ContWalk_2 CL3_Model_Inductives_ContWalk_3 CL3_Model_Inductives_ContWalk_4
  CL3_Model_Inductives_ContWalk_5 CL3_Model_Inductives_ContWalk_6 CL3_Model_Inductives_ContWalk_7
  CL3_Model_Inductives_ContWalk_8 CL3_Model_Inductives_ContWalk_9 CL3_Model_Inductives_ContWalk_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Specialise a declaration whose quantifiers and premises are interleaved. *)
local
  fun spec_chain th [] k = k th
    | spec_chain th (s::ss) k =
        if is_imp (concl th) then spec_chain (UNDISCH th) (s::ss) k
        else Q.SPEC_THEN s (fn t => spec_chain t ss k) th
  fun unroll th = if is_imp (concl th) then unroll (UNDISCH th) else th
in
  fun use_chain th args solve =
    spec_chain th args (fn specialised =>
      let
        val th' = unroll specialised
        val premises = List.filter (fn p => not (List.exists (aconv p) (hyp th))) (hyp th')
      in mp_tac (List.foldr (fn (p,t) => DISCH p t) th' premises) >>
         ntac (length premises) (impl_tac >- solve)
      end)
end;

(* The parameter length, forward fit and inverse fit fields of LfpClause. *)
fun lfp_clause_field i k =
  qpat_assum `CL_Model_LfpClause _ _ _`
    (fn th => k (List.nth (CONJUNCTS (REWRITE_RULE [CL_Model_LfpClause_def] th), i)));

fun former_read_at psi =
  qpat_assum `CL_Model_FormerRead _ _ _ _ _ _`
    (fn th =>
      let val fields = CONJUNCTS (REWRITE_RULE [CL_Model_FormerRead_def] th)
      in map_every assume_tac (List.take (fields, 3)) >>
         qspec_then psi strip_assume_tac (List.last fields)
      end);

(* Lean: ConLeche.Model.grpWf_ty  Model_Inductives_ContWalk.lean:662 *)
Theorem CL_Model_grpWf_ty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          ALL_DISTINCT D.names ==>
          LENGTH D.names = D.k ==>
          (!(ctx:CL_NestCtx).
             (!(n:CL_Name). ctx.findQ n = CL_Env_findQ env n) ==>
             (!(lps:CL_Name list).
                (!(mm:num).
                   mm < D.k ==>
                   (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                      CL_Env_findQ env (CL_Model_LfpDatum_member D mm) =
                        SOME (CL_ConstantInfo_indInfo cv caps) /\
                      cv.levelParams = lps)) ==>
                (!(us:CL_Level list) (hi:num) (ds:CL_Expr list) (grp:(CL_Name # CL_Expr) list).
                   CL_Model_GrpWf env ctx D hi us ds grp ==> CL_Model_GrpTy L env mp D hi us ds grp)))))
Proof
  rpt strip_tac >>
  qpat_assum `CL_Model_GrpWf _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_GrpWf_def]) >>
  simp [CL_Model_GrpTy_def] >> rpt strip_tac >>
  use_chain CL_Model_grpMember [`L`,`env`,`mp`,`D`,`ctx`,`lps`,`hi`,`us`,`ds`,`grp`,`p`] (simp []) >>
  rpt strip_tac >> fs [CL_NestInstFacts_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.keyFit_pars  Model_Inductives_ContWalk.lean:671 *)
Theorem CL_Model_keyFit_pars:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          (!(lps:CL_Name list) (us:CL_Level list) (hi:num) (ds:CL_Expr list) (dsa:CL_Term_Term list).
             CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
             LENGTH (D.params (CL_Level_substFn phi lps us)) = LENGTH ds ==>
             (!(rho:num -> 'V).
                CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho ==>
                (!(mm:num).
                   mm < D.k ==>
                   CL_Semantics_SpineFit L (\(j:num). rho (j + hi))
                     (D.pars mm (CL_Level_substFn phi lps us))
                     (MAP (CL_Semantics_interp L rho) dsa))))))
Proof
  rpt strip_tac >>
  `CL_Model_LfpClause L (FST mp) D` by fs [CL_Model_EnvModelM_def] >>
  `LENGTH ds = LENGTH dsa` by (drule CL_Model_DenoteSpine_length_eq >> simp []) >>
  `LENGTH (D.pars mm (CL_Level_substFn phi lps us)) = LENGTH ds` by
    lfp_clause_field 9 (fn th => use_chain th [`mm`,`CL_Level_substFn phi lps us`] (simp []) >> simp []) >>
  `CL_Semantics_Sat L (REVERSE (D.pars mm (CL_Level_substFn phi lps us)))
      (CL_Model_keyFrame L dsa hi rho)` by
    (qpat_x_assum `CL_Model_KeyFit _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [CL_Model_KeyFit_def, CL_Model_LfpDatum_FrFit_def]) >>
     lfp_clause_field 10 (fn th =>
       use_chain th [`mm`,`CL_Level_substFn phi lps us`,`CL_Model_keyFrame L dsa hi rho`] (simp []) >> simp [])) >>
  irule CL_Model_spineFit_of_sat_consList >> fs [CL_Model_keyFrame_def]
QED

(* Lean: ConLeche.Model.grp_holeTy  Model_Inductives_ContWalk.lean:687 *)
Theorem CL_Model_grp_holeTy:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          ALL_DISTINCT D.names ==>
          LENGTH D.names = D.k ==>
          (!(ctx:CL_NestCtx).
             (!(n:CL_Name). ctx.findQ n = CL_Env_findQ env n) ==>
             (!(lps:CL_Name list).
                (!(mm:num).
                   mm < D.k ==>
                   (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                      CL_Env_findQ env (CL_Model_LfpDatum_member D mm) =
                        SOME (CL_ConstantInfo_indInfo cv caps) /\
                      cv.levelParams = lps)) ==>
                ALL_DISTINCT lps ==>
                (!(us:CL_Level list).
                   LENGTH us = LENGTH lps ==>
                   (!(hi:num) (ds:CL_Expr list).
                      (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                      (!(dsa:CL_Term_Term list).
                         CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
                         LENGTH (D.params (CL_Level_substFn phi lps us)) = LENGTH ds ==>
                         (!(grp:(CL_Name # CL_Expr) list).
                            CL_Model_GrpWf env ctx D hi us ds grp ==>
                            CL_Model_Rules_RulesInputs L env (FST mp) phi ==>
                            (!(Deltah:CL_Term_Term list).
                               LENGTH Deltah = hi ==>
                               (!(x:CL_Expr). MEM x ds ==> CL_Model_CtxOkP L env (FST mp) phi hi Deltah x) ==>
                               (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
                               (!(p:CL_Name # CL_Expr).
                                  MEM p grp ==>
                                  (?(mm:num).
                                     mm < D.k /\
                                     FST p = CL_Model_LfpDatum_member D mm /\
                                     CL_List_idxOf (FST p) D.names = mm /\
                                     (?(X:CL_Term_Term).
                                        CL_Verify_denote (FST mp) env phi hi (SND p) = SOME X /\
                                        (!(rho:num -> 'V).
                                           CL_Semantics_Sat L Deltah rho ==>
                                           CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho ==>
                                           CL_Semantics_interp L rho X =
                                             CL_Semantics_interp L (CL_Model_keyFrame L dsa hi rho)
                                               (CL_Semantics_mkPisAV (D.ids mm (CL_Level_substFn phi lps us))
                                                  (CL_Term_Term_sort (D.w (CL_Level_substFn phi lps us)))))))))))))))))
Proof
  rpt strip_tac >>
  `CL_Model_GrpTy L env mp D hi us ds grp` by
    (use_chain CL_Model_grpWf_ty [`L`,`env`,`mp`,`D`,`ctx`,`lps`,`us`,`hi`,`ds`,`grp`] (simp []) >> simp []) >>
  use_chain CL_Model_grp_typeT [`L`,`env`,`phi`,`mp`,`D`,`lps`,`us`,`hi`,`ds`,`dsa`,`grp`,`p`] (simp []) >>
  rpt strip_tac >>
  rename1 `FST p = CL_Model_LfpDatum_member D mm` >>
  qexists_tac `mm` >> simp [CL_Model_idxOf_member] >>
  rpt strip_tac >>
  `LENGTH ds = LENGTH dsa` by (drule CL_Model_DenoteSpine_length_eq >> simp []) >>
  qpat_x_assum `LENGTH ds = LENGTH dsa` (fn th =>
    simp [Once th, CL_Model_interp_substTele_key]) >>
  `CL_Semantics_SpineFit L (\j. rho (j + hi)) (TAKE (LENGTH ds) ab)
     (MAP (CL_Semantics_interp L rho) dsa)` by
    (qpat_assum `CL_Model_Rules_RulesInputs _ _ _ _ ==> _` (fn th =>
       use_chain th [`Deltah`,`rho`] (simp []) >> simp [])) >>
  `CL_Semantics_SpineFit L (\j. rho (j + hi)) (D.pars mm (CL_Level_substFn phi lps us))
     (MAP (CL_Semantics_interp L rho) dsa)` by
    (use_chain CL_Model_keyFit_pars [`L`,`env`,`phi`,`mp`,`D`,`lps`,`us`,`hi`,`ds`,`dsa`,`rho`,`mm`]
       (simp []) >> simp []) >>
  first_assum (fn th => use_chain th [`rho`] (simp []) >> (simp [] >> NO_TAC))
QED

Theorem cw_pars_len:
  CL_Model_EnvModelM L env (FST mp) (SND mp) /\ MEM D (SND mp) /\
  mm < D.k /\ LENGTH (D.params psi) = LENGTH ds ==>
  LENGTH (D.pars mm psi) = LENGTH ds
Proof
  strip_tac >> `CL_Model_LfpClause L (FST mp) D` by fs [CL_Model_EnvModelM_def] >>
  lfp_clause_field 9 (fn th => use_chain th [`mm`,`psi`] (simp []) >> simp [])
QED

Theorem cw_run_fit:
  !L env mp D mm ty hi phi lps us ds dsa ab u Deltah rho.
  CL_SetTheory L /\ CL_Model_EnvModel L env (FST mp) /\
  CL_Model_EnvModelM L env (FST mp) (SND mp) /\
  CL_Model_Rules_RulesInputs L env (FST mp) phi /\
  CL_Model_FormerRead L env mp D mm ty /\
  CL_Rules_CertsF env hi (CL_Expr_instantiateLevelParams lps us ty) ds /\
  CL_Verify_denote (FST mp) env (CL_Level_substFn phi lps us) 0 ty =
    SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) /\
  LENGTH (D.pars mm (CL_Level_substFn phi lps us)) = LENGTH ds /\
  LENGTH Deltah = hi /\
  (!x. MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) /\
  (!x. MEM x ds ==> CL_Model_CtxOkP L env (FST mp) phi hi Deltah x) /\
  (!x. MEM x ds ==> CL_Expr_LeavesBounded x) /\
  CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa /\
  CL_Semantics_Sat L Deltah rho ==>
  CL_Semantics_SpineFit L (\j. rho (j + hi)) (TAKE (LENGTH ds) ab)
    (MAP (CL_Semantics_interp L rho) dsa)
Proof
  rpt strip_tac >>
  former_read_at `(CL_Level_substFn phi lps us)` >>
  `ab' = ab` by metis_tac [SOME_11, CL_Model_mkPisAV_sort_eq] >>
  `u' = u` by metis_tac [SOME_11, CL_Model_mkPisAV_sort_eq] >>
  qpat_x_assum `ab' = ab` SUBST_ALL_TAC >> qpat_x_assum `u' = u` SUBST_ALL_TAC >>
  `LENGTH ds <= LENGTH ab` by (fs [LENGTH_APPEND] >> decide_tac) >>
  `!x. MEM x ds ==> CL_Model_CtxOk L env (FST mp) phi hi Deltah x` by
    metis_tac [CL_Model_CtxOkP_toCtxOk] >>
  `!x. MEM x ds ==> CL_Model_Rules_Frame hi x /\ CL_Model_CtxOkS L env (FST mp) phi hi Deltah x` by
    metis_tac [CL_Model_Rules_Frame_def, CL_Model_CtxOk_toS] >>
  `!x. MEM x ds ==> CL_Model_LeavesGr L env (FST mp) phi hi x rho` by
    metis_tac [CL_Model_CtxOk_leavesGr] >>
  `!r. CL_Semantics_WellDenoted L r (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u))` by
    metis_tac [CL_Model_WellDenotedTy_def] >>
  use_chain CL_Model_keyRunFit [`L`,`env`,`phi`,`mp`,`ty`,`lps`,`us`,`hi`,`ds`,`ab`,`u`,`Deltah`,`dsa`,`rho`]
    (first_assum ACCEPT_TAC ORELSE (simp [] >> NO_TAC)) >> simp []
QED

(* Lean: ConLeche.Model.grp_n2  Model_Inductives_ContWalk.lean:705 *)
Theorem CL_Model_grp_n2:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          ALL_DISTINCT D.names ==>
          LENGTH D.names = D.k ==>
          (!(ctx:CL_NestCtx).
             (!(n:CL_Name). ctx.findQ n = CL_Env_findQ env n) ==>
             (!(lps:CL_Name list).
                (!(mm:num).
                   mm < D.k ==>
                   (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                      CL_Env_findQ env (CL_Model_LfpDatum_member D mm) =
                        SOME (CL_ConstantInfo_indInfo cv caps) /\
                      cv.levelParams = lps)) ==>
                (!(us:CL_Level list) (hi:num) (ds:CL_Expr list).
                   (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                   (!(dsa:CL_Term_Term list).
                      CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
                      LENGTH (D.params (CL_Level_substFn phi lps us)) = LENGTH ds ==>
                      (!(grp:(CL_Name # CL_Expr) list).
                         CL_Model_GrpWf env ctx D hi us ds grp ==>
                         CL_Model_Rules_RulesInputs L env (FST mp) phi ==>
                         (!(Deltah:CL_Term_Term list).
                            LENGTH Deltah = hi ==>
                            (!(x:CL_Expr). MEM x ds ==> CL_Model_CtxOkP L env (FST mp) phi hi Deltah x) ==>
                            (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
                            (!(p:CL_Name # CL_Expr).
                               MEM p grp ==>
                               (?(mm:num).
                                  mm < D.k /\
                                  FST p = CL_Model_LfpDatum_member D mm /\
                                  CL_List_idxOf (FST p) D.names = mm /\
                                  LENGTH (D.ids mm (CL_Level_substFn phi lps us)) =
                                    LENGTH (FST (CL_Expr_piBinders (SND p))) /\
                                  (!(rho:num -> 'V) (rho':num -> 'V).
                                     CL_Semantics_AgreeOff (CL_Model_holeP hi ctx.nP hi) rho rho' ==>
                                     CL_Semantics_Sat L Deltah rho ==>
                                     CL_Semantics_Sat L Deltah rho' ==>
                                     CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho ==>
                                     CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho' ==>
                                     CL_Semantics_interp L (CL_Model_keyFrame L dsa hi rho)
                                       (CL_Semantics_mkPisAV (D.ids mm (CL_Level_substFn phi lps us))
                                          (CL_Term_Term_sort (D.w (CL_Level_substFn phi lps us)))) =
                                       CL_Semantics_interp L (CL_Model_keyFrame L dsa hi rho')
                                         (CL_Semantics_mkPisAV (D.ids mm (CL_Level_substFn phi lps us))
                                            (CL_Term_Term_sort (D.w (CL_Level_substFn phi lps us)))))))))))))))
Proof
  rpt strip_tac >>
  use_chain CL_Model_grpMember [`L`,`env`,`mp`,`D`,`ctx`,`lps`,`hi`,`us`,`ds`,`grp`,`p`] (simp []) >>
  rpt strip_tac >>
  `LENGTH (D.pars mm (CL_Level_substFn phi lps us)) = LENGTH ds` by metis_tac [cw_pars_len] >>
  use_chain CL_Model_n2_tower [`L`,`env`,`phi`,`mp`,`D`,`mm`,`ty`,`ctx`,`hi`,`lps`,`us`,`ds`,`nI`,`SND p`,`FST p`,`dsa`] (simp []) >>
  rpt strip_tac >>
  `!sigma. CL_Semantics_Sat L Deltah sigma ==>
      CL_Semantics_SpineFit L (\j. sigma (j + hi)) (TAKE (LENGTH ds) ab)
        (MAP (CL_Semantics_interp L sigma) dsa)` by
    (rpt strip_tac >>
     use_chain cw_run_fit [`L`,`env`,`mp`,`D`,`mm`,`ty`,`hi`,`phi`,`lps`,`us`,`ds`,`dsa`,`ab`,`u`,`Deltah`,`sigma`]
       (simp []) >> simp []) >>
  `!sigma. CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi sigma ==>
      CL_Semantics_SpineFit L (\j. sigma (j + hi)) (D.pars mm (CL_Level_substFn phi lps us))
        (MAP (CL_Semantics_interp L sigma) dsa)` by
    (rpt strip_tac >>
     use_chain CL_Model_keyFit_pars [`L`,`env`,`phi`,`mp`,`D`,`lps`,`us`,`hi`,`ds`,`dsa`,`sigma`,`mm`] (simp []) >> simp []) >>
  `nI = LENGTH (FST (CL_Expr_piBinders (SND p)))` by fs [CL_NestInstFacts_def] >>
  qexists_tac `mm` >> simp [] >>
  rpt strip_tac >> metis_tac []
QED

(* Lean: ConLeche.Model.keyFit_agree  Model_Inductives_ContWalk.lean:738 *)
Theorem CL_Model_keyFit_agree:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          ALL_DISTINCT D.names ==>
          LENGTH D.names = D.k ==>
          (!(ctx:CL_NestCtx).
             (!(n:CL_Name). ctx.findQ n = CL_Env_findQ env n) ==>
             (!(lps:CL_Name list).
                (!(mm:num).
                   mm < D.k ==>
                   (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                      CL_Env_findQ env (CL_Model_LfpDatum_member D mm) =
                        SOME (CL_ConstantInfo_indInfo cv caps) /\
                      cv.levelParams = lps)) ==>
                (!(us:CL_Level list) (hi:num) (ds:CL_Expr list).
                   (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                   (!(dsa:CL_Term_Term list).
                      CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
                      LENGTH (D.params (CL_Level_substFn phi lps us)) = LENGTH ds ==>
                      (!(grp:(CL_Name # CL_Expr) list).
                         CL_Model_GrpWf env ctx D hi us ds grp ==>
                         CL_Model_Rules_RulesInputs L env (FST mp) phi ==>
                         (!(Deltah:CL_Term_Term list).
                            LENGTH Deltah = hi ==>
                            (!(x:CL_Expr). MEM x ds ==> CL_Model_CtxOkP L env (FST mp) phi hi Deltah x) ==>
                            (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
                            (!(rho:num -> 'V) (rho':num -> 'V).
                               CL_Semantics_AgreeOff (CL_Model_holeP hi ctx.nP hi) rho rho' ==>
                               CL_Semantics_Sat L Deltah rho ==>
                               CL_Semantics_Sat L Deltah rho' ==>
                               CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho ==>
                               CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho')))))))))
Proof
  rpt strip_tac >>
  qpat_assum `CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho` (mp_tac o REWRITE_RULE [CL_Model_KeyFit_def, CL_Model_LfpDatum_FrFit_def]) >>
  rpt strip_tac >> rename1 `m < D.k` >>
  `?p. MEM p grp /\ FST p = CL_Model_LfpDatum_member D m` by
    (`!c. MEM c (MAP (\x. FST x) grp) <=> MEM c D.names` by fs [CL_Model_GrpWf_def] >>
     use_chain CL_Model_inGrp_of_lt [`D`,`grp`,`m`] (simp []) >>
     disch_then (strip_assume_tac o REWRITE_RULE [CL_Model_InGrp_def, MEM_MAP]) >>
     metis_tac []) >>
  use_chain CL_Model_grpMember [`L`,`env`,`mp`,`D`,`ctx`,`lps`,`hi`,`us`,`ds`,`grp`,`p`] (simp []) >>
  rpt strip_tac >>
  `LENGTH (D.pars mm (CL_Level_substFn phi lps us)) = LENGTH ds` by metis_tac [cw_pars_len] >>
  `CL_List_idxOf (CL_Model_LfpDatum_member D m) D.names = m` by simp [CL_Model_idxOf_member] >>
  `m = mm` by metis_tac [] >> pop_assum SUBST_ALL_TAC >>
  use_chain CL_Model_runRest_agree [`L`,`env`,`phi`,`mp`,`D`,`mm`,`ty`,`ctx`,`hi`,`lps`,`us`,`ds`,`nI`,`SND p`,`FST p`,`dsa`] (simp []) >>
  rpt strip_tac >>
  `!sigma. CL_Semantics_Sat L Deltah sigma ==>
      CL_Semantics_SpineFit L (\j. sigma (j + hi)) (TAKE (LENGTH ds) ab)
        (MAP (CL_Semantics_interp L sigma) dsa)` by
    (rpt strip_tac >>
     use_chain cw_run_fit [`L`,`env`,`mp`,`D`,`mm`,`ty`,`hi`,`phi`,`lps`,`us`,`ds`,`dsa`,`ab`,`u`,`Deltah`,`sigma`]
       (simp []) >> simp []) >>
  `!sigma. CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi sigma ==>
      CL_Semantics_SpineFit L (\j. sigma (j + hi)) (D.pars mm (CL_Level_substFn phi lps us))
        (MAP (CL_Semantics_interp L sigma) dsa)` by
    (rpt strip_tac >>
     use_chain CL_Model_keyFit_pars [`L`,`env`,`phi`,`mp`,`D`,`lps`,`us`,`hi`,`ds`,`dsa`,`sigma`,`mm`] (simp []) >> simp []) >>
  rename1 `CL_Semantics_SpineFit L (CL_Model_keyFrame L dsa hi rho) (D.ids mm (CL_Level_substFn phi lps us)) is` >>
  `LENGTH (D.ids mm (CL_Level_substFn phi lps us)) = LENGTH (DROP (LENGTH ds) ab)` by simp [LENGTH_DROP, LENGTH_APPEND] >>
  `CL_Semantics_SpineFit L (\j. rho (j + hi)) (TAKE (LENGTH ds) ab)
     (MAP (CL_Semantics_interp L rho) dsa)` by simp [] >>
  `CL_Semantics_SpineFit L (\j. rho (j + hi)) (D.pars mm (CL_Level_substFn phi lps us))
     (MAP (CL_Semantics_interp L rho) dsa)` by simp [] >>
  `CL_Semantics_interp L (CL_Model_keyFrame L dsa hi rho)
     (CL_Semantics_mkPisAV (D.ids mm (CL_Level_substFn phi lps us)) (CL_Term_Term_sort (D.w (CL_Level_substFn phi lps us)))) =
   CL_Semantics_interp L (CL_Model_keyFrame L dsa hi rho)
     (CL_Semantics_mkPisAV (DROP (LENGTH ds) ab) (CL_Term_Term_sort u))` by
    (first_assum (fn th => use_chain th [`rho`] (first_assum ACCEPT_TAC) >>
      disch_then (ACCEPT_TAC o SYM))) >>
  `CL_Semantics_SpineFit L (CL_Model_keyFrame L dsa hi rho) (DROP (LENGTH ds) ab) is` by
    (use_chain CL_Semantics_spineFit_of_mkPisAV_eq
       [`L`,`D.ids mm (CL_Level_substFn phi lps us)`,`DROP (LENGTH ds) ab`,`CL_Model_keyFrame L dsa hi rho`,
        `CL_Model_keyFrame L dsa hi rho`,`is`,`D.w (CL_Level_substFn phi lps us)`,`u`]
       (first_assum ACCEPT_TAC ORELSE (simp [] >> NO_TAC)) >> simp []) >>
  `CL_Semantics_SpineFit L (CL_Model_keyFrame L dsa hi rho') (DROP (LENGTH ds) ab) is` by
    (use_chain CL_Semantics_spineFit_of_mkPisAV_eq
       [`L`,`DROP (LENGTH ds) ab`,`DROP (LENGTH ds) ab`,`CL_Model_keyFrame L dsa hi rho`,
        `CL_Model_keyFrame L dsa hi rho'`,`is`,`u`,`u`] (simp []) >> simp []) >>
  `CL_Semantics_SpineFit L (\j. rho' (j + hi)) ab (MAP (CL_Semantics_interp L rho') dsa ++ is)` by
    (use_chain CL_Semantics_SpineFit_append
       [`L`,`TAKE (LENGTH ds) ab`,`MAP (CL_Semantics_interp L rho') dsa`,`DROP (LENGTH ds) ab`,
        `is`,`\j. rho' (j + hi)`] (simp [GSYM CL_Model_keyFrame_def]) >> simp [TAKE_DROP]) >>
  former_read_at `(CL_Level_substFn phi lps us)` >>
  `ab' = ab` by metis_tac [SOME_11, CL_Model_mkPisAV_sort_eq] >>
  `u' = u` by metis_tac [SOME_11, CL_Model_mkPisAV_sort_eq] >>
  qpat_x_assum `ab' = ab` SUBST_ALL_TAC >> qpat_x_assum `u' = u` SUBST_ALL_TAC >>
  use_chain CL_Semantics_spineFit_of_mkPisAV_eq
    [`L`,`ab`,`D.pars mm (CL_Level_substFn phi lps us) ++ D.ids mm (CL_Level_substFn phi lps us)`,`\j. rho' (j + hi)`,`\j. rho' (j + hi)`,
     `MAP (CL_Semantics_interp L rho') dsa ++ is`,`u`,`D.w (CL_Level_substFn phi lps us)`]
    (first_assum ACCEPT_TAC ORELSE
     first_assum (qspec_then `\j. rho' (j + hi)` (ACCEPT_TAC o CONJUNCT1))) >>
  strip_tac >>
  use_chain CL_Semantics_spineFit_append_inv
    [`L`,`D.pars mm (CL_Level_substFn phi lps us)`,`D.ids mm (CL_Level_substFn phi lps us)`,`\j. rho' (j + hi)`,`MAP (CL_Semantics_interp L rho') dsa ++ is`] (simp []) >>
  rpt strip_tac >>
  `LENGTH as1 = LENGTH (MAP (CL_Semantics_interp L rho') dsa)` by
    metis_tac [CL_Semantics_SpineFit_length_eq, CL_Model_DenoteSpine_length_eq, LENGTH_MAP] >>
  `as1 = MAP (CL_Semantics_interp L rho') dsa /\ as2 = is` by metis_tac [APPEND_11_LENGTH] >>
  qpat_x_assum `as1 = MAP (CL_Semantics_interp L rho') dsa` SUBST_ALL_TAC >>
  qpat_x_assum `as2 = is` SUBST_ALL_TAC >>
  simp [CL_Model_KeyFit_def, CL_Model_LfpDatum_FrFit_def] >> conj_tac
  >- (`CL_Model_LfpClause L (FST mp) D` by fs [CL_Model_EnvModelM_def] >>
      `CL_Semantics_Sat L (REVERSE (D.pars mm (CL_Level_substFn phi lps us))) (CL_Model_keyFrame L dsa hi rho')` by
        (use_chain CL_Model_sat_of_spineFit
           [`L`,`D.pars mm (CL_Level_substFn phi lps us)`,`MAP (CL_Semantics_interp L rho') dsa`,
            `[]`,`\j. rho' (j + hi)`] (simp [CL_Semantics_Sat_nil]) >>
         simp [CL_Model_keyFrame_def]) >>
      lfp_clause_field 11 (fn th =>
        use_chain th [`mm`,`CL_Level_substFn phi lps us`,`CL_Model_keyFrame L dsa hi rho'`] (simp []) >> simp [])) >>
  qexists_tac `mm` >> conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `is` >> PURE_REWRITE_TAC [CL_Model_keyFrame_def] >> first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.Model.grp_sort  Model_Inductives_ContWalk.lean:790 *)
Theorem CL_Model_grp_sort:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          ALL_DISTINCT D.names ==>
          LENGTH D.names = D.k ==>
          (!(ctx:CL_NestCtx).
             (!(n:CL_Name). ctx.findQ n = CL_Env_findQ env n) ==>
             (!(lps:CL_Name list).
                (!(mm:num).
                   mm < D.k ==>
                   (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                      CL_Env_findQ env (CL_Model_LfpDatum_member D mm) =
                        SOME (CL_ConstantInfo_indInfo cv caps) /\
                      cv.levelParams = lps)) ==>
                (!(us:CL_Level list) (hi:num) (ds:CL_Expr list).
                   (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                   (!(dsa:CL_Term_Term list).
                      CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
                      LENGTH (D.params (CL_Level_substFn phi lps us)) = LENGTH ds ==>
                      (!(grp:(CL_Name # CL_Expr) list).
                         CL_Model_GrpWf env ctx D hi us ds grp ==>
                         CL_Model_Rules_RulesInputs L env (FST mp) phi ==>
                         (!(Deltah:CL_Term_Term list).
                            LENGTH Deltah = hi ==>
                            (!(x:CL_Expr). MEM x ds ==> CL_Model_CtxOkP L env (FST mp) phi hi Deltah x) ==>
                            (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
                            (!(rho:num -> 'V).
                               CL_Semantics_Sat L Deltah rho ==>
                               CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho ==>
                               D.w (CL_Level_substFn phi lps us) = CL_Level_eval phi ctx.sort)))))))))
Proof
  rpt strip_tac >>
  qpat_assum `CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho` (mp_tac o REWRITE_RULE [CL_Model_KeyFit_def, CL_Model_LfpDatum_FrFit_def]) >>
  rpt strip_tac >> rename1 `m < D.k` >>
  `?p. MEM p grp /\ FST p = CL_Model_LfpDatum_member D m` by
    (`!c. MEM c (MAP (\x. FST x) grp) <=> MEM c D.names` by fs [CL_Model_GrpWf_def] >>
     use_chain CL_Model_inGrp_of_lt [`D`,`grp`,`m`] (simp []) >>
     disch_then (strip_assume_tac o REWRITE_RULE [CL_Model_InGrp_def, MEM_MAP]) >>
     metis_tac []) >>
  use_chain CL_Model_grpMember [`L`,`env`,`mp`,`D`,`ctx`,`lps`,`hi`,`us`,`ds`,`grp`,`p`] (simp []) >>
  rpt strip_tac >>
  `LENGTH (D.pars mm (CL_Level_substFn phi lps us)) = LENGTH ds` by metis_tac [cw_pars_len] >>
  `CL_List_idxOf (CL_Model_LfpDatum_member D m) D.names = m` by simp [CL_Model_idxOf_member] >>
  `m = mm` by metis_tac [] >> pop_assum SUBST_ALL_TAC >>
  use_chain CL_Model_n2_sortV [`L`,`env`,`phi`,`mp`,`D`,`mm`,`ty`,`ctx`,`hi`,`lps`,`us`,`ds`,`nI`,`SND p`,`FST p`,`dsa`] (simp []) >>
  rpt strip_tac >>
  `!sigma. CL_Semantics_Sat L Deltah sigma ==>
      CL_Semantics_SpineFit L (\j. sigma (j + hi)) (TAKE (LENGTH ds) ab)
        (MAP (CL_Semantics_interp L sigma) dsa)` by
    (rpt strip_tac >>
     use_chain cw_run_fit [`L`,`env`,`mp`,`D`,`mm`,`ty`,`hi`,`phi`,`lps`,`us`,`ds`,`dsa`,`ab`,`u`,`Deltah`,`sigma`]
       (simp []) >> simp []) >>
  `!sigma. CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi sigma ==>
      CL_Semantics_SpineFit L (\j. sigma (j + hi)) (D.pars mm (CL_Level_substFn phi lps us))
        (MAP (CL_Semantics_interp L sigma) dsa)` by
    (rpt strip_tac >>
     use_chain CL_Model_keyFit_pars [`L`,`env`,`phi`,`mp`,`D`,`lps`,`us`,`hi`,`ds`,`dsa`,`sigma`,`mm`] (simp []) >> simp []) >>
  metis_tac []
QED

(* Lean: ConLeche.Model.grp_idx_eq  Model_Inductives_ContWalk.lean:819 *)
Theorem CL_Model_grp_idx_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          ALL_DISTINCT D.names ==>
          LENGTH D.names = D.k ==>
          (!(ctx:CL_NestCtx).
             (!(n:CL_Name). ctx.findQ n = CL_Env_findQ env n) ==>
             (!(lps:CL_Name list).
                (!(mm:num).
                   mm < D.k ==>
                   (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                      CL_Env_findQ env (CL_Model_LfpDatum_member D mm) =
                        SOME (CL_ConstantInfo_indInfo cv caps) /\
                      cv.levelParams = lps)) ==>
                (!(us:CL_Level list) (hi:num) (ds:CL_Expr list).
                   (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                   (!(dsa:CL_Term_Term list).
                      CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
                      LENGTH (D.params (CL_Level_substFn phi lps us)) = LENGTH ds ==>
                      (!(grp:(CL_Name # CL_Expr) list).
                         CL_Model_GrpWf env ctx D hi us ds grp ==>
                         CL_Model_Rules_RulesInputs L env (FST mp) phi ==>
                         (!(Deltah:CL_Term_Term list).
                            LENGTH Deltah = hi ==>
                            (!(x:CL_Expr). MEM x ds ==> CL_Model_CtxOkP L env (FST mp) phi hi Deltah x) ==>
                            (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
                            (!(c:num).
                               CL_Model_InGrp D grp c ==>
                               (!(rho:num -> 'V) (rho':num -> 'V).
                                  CL_Semantics_AgreeOff (CL_Model_holeP hi ctx.nP hi) rho rho' ==>
                                  CL_Semantics_Sat L Deltah rho ==>
                                  CL_Semantics_Sat L Deltah rho' ==>
                                  CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho ==>
                                  CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho' ==>
                                  CL_Model_LfpDatum_idx L D (CL_Level_substFn phi lps us)
                                    (CL_Model_keyFrame L dsa hi rho)
                                    c =
                                    CL_Model_LfpDatum_idx L D (CL_Level_substFn phi lps us)
                                      (CL_Model_keyFrame L dsa hi rho')
                                      c))))))))))
Proof
  rpt strip_tac >>
  fs [CL_Model_InGrp_def, MEM_MAP] >>
  rename1 `CL_Model_LfpDatum_member D c = FST p` >>
  use_chain CL_Model_grp_n2 [`L`,`env`,`phi`,`mp`,`D`,`ctx`,`lps`,`us`,`hi`,`ds`,`dsa`,`grp`,`Deltah`,`p`] (simp []) >>
  rpt strip_tac >>
  `CL_List_idxOf (CL_Model_LfpDatum_member D c) D.names = c` by simp [CL_Model_idxOf_member] >>
  `mm = c` by metis_tac [] >> pop_assum SUBST_ALL_TAC >>
  PURE_REWRITE_TAC [CL_Model_LfpDatum_idx_def] >>
  use_chain CL_Model_idxSet_of_mkPisAV_eq
    [`L`,`D.u c (CL_Level_substFn phi lps us)`,
     `D.ids c (CL_Level_substFn phi lps us)`,`D.ids c (CL_Level_substFn phi lps us)`,
     `CL_Model_keyFrame L dsa hi rho`,`CL_Model_keyFrame L dsa hi rho'`,
     `D.w (CL_Level_substFn phi lps us)`,`D.w (CL_Level_substFn phi lps us)`] (simp []) >>
  simp []
QED

Theorem cw_carrier_mem:
  !L D psi rhop c. CL_SetTheory L ==> c < D.N ==>
  L.Mem (CL_Model_LfpDatum_carrier L D psi rhop c)
    (CL_SetTheory_famSpace L (D.w psi) (CL_Model_LfpDatum_idx L D psi rhop c))
Proof
  rpt strip_tac >>
  use_chain CL_SetTheory_lfpTuple_mem
    [`L`,`D.w psi`,`D.N`,`CL_Model_LfpDatum_idx L D psi rhop`,`D.Phi psi rhop`] (simp []) >>
  disch_then (qspec_then `c` mp_tac o REWRITE_RULE [CL_SetTheory_InTupleSpace_def]) >>
  simp [CL_Model_LfpDatum_carrier_def]
QED

(* Lean: ConLeche.Model.grpTuple_mem  Model_Inductives_ContWalk.lean:840 *)
Theorem CL_Model_grpTuple_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          ALL_DISTINCT D.names ==>
          LENGTH D.names = D.k ==>
          (!(ctx:CL_NestCtx).
             (!(n:CL_Name). ctx.findQ n = CL_Env_findQ env n) ==>
             (!(lps:CL_Name list).
                (!(mm:num).
                   mm < D.k ==>
                   (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                      CL_Env_findQ env (CL_Model_LfpDatum_member D mm) =
                        SOME (CL_ConstantInfo_indInfo cv caps) /\
                      cv.levelParams = lps)) ==>
                (!(us:CL_Level list) (hi:num) (ds:CL_Expr list).
                   (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                   (!(dsa:CL_Term_Term list).
                      CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
                      LENGTH (D.params (CL_Level_substFn phi lps us)) = LENGTH ds ==>
                      (!(grp:(CL_Name # CL_Expr) list).
                         CL_Model_GrpWf env ctx D hi us ds grp ==>
                         CL_Model_Rules_RulesInputs L env (FST mp) phi ==>
                         (!(Deltah:CL_Term_Term list).
                            LENGTH Deltah = hi ==>
                            (!(x:CL_Expr). MEM x ds ==> CL_Model_CtxOkP L env (FST mp) phi hi Deltah x) ==>
                            (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
                            (!(rho:num -> 'V) (rho':num -> 'V).
                               CL_Semantics_AgreeOff (CL_Model_holeP hi ctx.nP hi) rho rho' ==>
                               CL_Semantics_Sat L Deltah rho ==>
                               CL_Semantics_Sat L Deltah rho' ==>
                               CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho ==>
                               CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho' ==>
                               CL_SetTheory_InTupleSpace L (D.w (CL_Level_substFn phi lps us)) D.N
                                 (CL_Model_LfpDatum_idx L D (CL_Level_substFn phi lps us)
                                    (CL_Model_keyFrame L dsa hi rho))
                                 (CL_Model_grpTuple L D (CL_Level_substFn phi lps us) grp
                                    (CL_Model_keyFrame L dsa hi rho)
                                    (CL_Model_keyFrame L dsa hi rho')))))))))))
Proof
  rpt strip_tac >>
  PURE_REWRITE_TAC [CL_SetTheory_InTupleSpace_def, CL_Model_grpTuple_def] >> rpt strip_tac >>
  Cases_on `CL_Model_InGrp D grp m` >> simp []
  >- (use_chain CL_Model_grp_idx_eq
       [`L`,`env`,`phi`,`mp`,`D`,`ctx`,`lps`,`us`,`hi`,`ds`,`dsa`,`grp`,`Deltah`,`m`,`rho`,`rho'`]
       (first_assum ACCEPT_TAC ORELSE (simp [] >> NO_TAC)) >>
      disch_then (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
      irule cw_carrier_mem >> simp []) >>
  irule cw_carrier_mem >> simp []
QED

(* Lean: ConLeche.Model.grpVals_fit  Model_Inductives_ContWalk.lean:855 *)
Theorem CL_Model_grpVals_fit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (phi:CL_Name -> num) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       (!(D:'V CL_Model_LfpDatum).
          MEM D (SND mp) ==>
          ALL_DISTINCT D.names ==>
          LENGTH D.names = D.k ==>
          (!(ctx:CL_NestCtx).
             (!(n:CL_Name). ctx.findQ n = CL_Env_findQ env n) ==>
             (!(lps:CL_Name list).
                (!(mm:num).
                   mm < D.k ==>
                   (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
                      CL_Env_findQ env (CL_Model_LfpDatum_member D mm) =
                        SOME (CL_ConstantInfo_indInfo cv caps) /\
                      cv.levelParams = lps)) ==>
                ALL_DISTINCT lps ==>
                (!(us:CL_Level list).
                   LENGTH us = LENGTH lps ==>
                   (!(hi:num) (ds:CL_Expr list).
                      (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped hi x /\ CL_Expr_looseBVarsBounded 0 x) ==>
                      (!(dsa:CL_Term_Term list).
                         CL_Verify_DenoteSpine (FST mp) env phi hi ds dsa ==>
                         LENGTH (D.params (CL_Level_substFn phi lps us)) = LENGTH ds ==>
                         (!(grp:(CL_Name # CL_Expr) list).
                            CL_Model_GrpWf env ctx D hi us ds grp ==>
                            CL_Model_Rules_RulesInputs L env (FST mp) phi ==>
                            (!(Deltah:CL_Term_Term list).
                               LENGTH Deltah = hi ==>
                               (!(x:CL_Expr). MEM x ds ==> CL_Model_CtxOkP L env (FST mp) phi hi Deltah x) ==>
                               (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
                               (!(rho:num -> 'V) (X:num -> 'V).
                                  CL_Semantics_Sat L Deltah rho ==>
                                  CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho ==>
                                  CL_SetTheory_InTupleSpace L (D.w (CL_Level_substFn phi lps us)) D.N
                                    (CL_Model_LfpDatum_idx L D (CL_Level_substFn phi lps us)
                                       (CL_Model_keyFrame L dsa hi rho))
                                    X ==>
                                  CL_Semantics_SpineFit L rho (CL_Model_grpTys L env (FST mp) phi hi grp)
                                    (CL_Model_grpVals L D (CL_Level_substFn phi lps us) grp
                                       (CL_Model_keyFrame L dsa hi rho)
                                       X)))))))))))
Proof
  rpt strip_tac >>
  `!n psi k. CL_Term_Term_liftN 1 (FST mp n psi) k = FST mp n psi` by
    metis_tac [CL_Model_EnvModel_acval_closed] >>
  `CL_Model_LfpClause L (FST mp) D` by fs [CL_Model_EnvModelM_def] >>
  lfp_clause_field 0 assume_tac >>
  `CL_Model_GrpTy L env mp D hi us ds grp` by
    (use_chain CL_Model_grpWf_ty [`L`,`env`,`mp`,`D`,`ctx`,`lps`,`us`,`hi`,`ds`,`grp`] (simp []) >> simp []) >>
  `!i. i < LENGTH grp ==>
     ?Xt. EL i (CL_Model_grpTys L env (FST mp) phi hi grp) = CL_Term_Term_liftN i Xt 0 /\
          L.Mem (EL i (CL_Model_grpVals L D (CL_Level_substFn phi lps us) grp (CL_Model_keyFrame L dsa hi rho) X))
            (CL_Semantics_interp L rho Xt)` by
    (simp [CL_Model_grpTys_def, CL_Model_grpVals_def] >> rpt strip_tac >>
     `MEM (EL i grp) grp` by simp [EL_MEM] >>
     use_chain CL_Model_grp_holeTy [`L`,`env`,`phi`,`mp`,`D`,`ctx`,`lps`,`us`,`hi`,`ds`,`dsa`,`grp`,`Deltah`,`EL i grp`] (simp []) >>
     rpt strip_tac >>
     rename1 `CL_Verify_denote (FST mp) env phi hi (SND (EL i grp)) = SOME Xt` >>
     `CL_Expr_WScoped hi (SND (EL i grp))` by
       (use_chain CL_Model_grp_typeT [`L`,`env`,`phi`,`mp`,`D`,`lps`,`us`,`hi`,`ds`,`dsa`,`grp`,`EL i grp`] (simp []) >> simp []) >>
     qexists_tac `Xt` >> conj_tac
     >- (use_chain CL_Verify_denote_lift [`env`,`phi`,`FST mp`,`hi`,`SND (EL i grp)`,`hi + i`] (simp []) >>
         simp [CL_Option_getD_def]) >>
     simp [EL_MAP] >>
     qpat_assum `!r. CL_Semantics_Sat L Deltah r ==> CL_Model_KeyFit L D _ dsa hi r ==>
         CL_Semantics_interp L r Xt = CL_Semantics_interp L (CL_Model_keyFrame L dsa hi r) _`
       (fn th => use_chain th [`rho`] (first_assum ACCEPT_TAC) >>
         disch_then (fn eq => PURE_ONCE_REWRITE_TAC [eq])) >>
     use_chain CL_Model_LfpDatum_holeVal_mem
       [`L`,`D`,`(CL_Level_substFn phi lps us)`,`CL_Model_keyFrame L dsa hi rho`,`X`,`mm`,`D.ids mm (CL_Level_substFn phi lps us)`]
       (simp [CL_SetTheory_InTupleSpace_toU]) >> simp []) >>
  `LENGTH (CL_Model_grpTys L env (FST mp) phi hi grp) = LENGTH grp` by simp [CL_Model_grpTys_def] >>
  `LENGTH (CL_Model_grpVals L D (CL_Level_substFn phi lps us) grp (CL_Model_keyFrame L dsa hi rho) X) = LENGTH grp` by
    simp [CL_Model_grpVals_def] >>
  use_chain CL_Model_spineFit_of_lifted
    [`L`,`CL_Model_grpTys L env (FST mp) phi hi grp`,
     `CL_Model_grpVals L D (CL_Level_substFn phi lps us) grp (CL_Model_keyFrame L dsa hi rho) X`,`[]`,`rho`]
    (first_assum ACCEPT_TAC ORELSE
     qpat_assum `LENGTH (CL_Model_grpTys _ _ _ _ _ _) = _` (fn ht =>
     qpat_assum `LENGTH (CL_Model_grpVals _ _ _ _ _ _) = _` (fn hv =>
       PURE_REWRITE_TAC [ht, hv, LENGTH, ADD_CLAUSES] >> TRY REFL_TAC >> rpt strip_tac >>
       first_assum (qspec_then `i` (fn th => MATCH_MP_TAC th >> first_assum ACCEPT_TAC))))) >>
  simp [CL_Semantics_consList_nil]
QED
