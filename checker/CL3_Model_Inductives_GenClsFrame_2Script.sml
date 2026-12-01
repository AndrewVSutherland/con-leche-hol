Theory CL3_Model_Inductives_GenClsFrame_2
Ancestors
  CLT_Prelude
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Semantics_Interp_1 CLT3_Kernel_Error CLT_Term_Syntax CL_Semantics_Sat_1 CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CL_Model_Rules_Sound_1 CL_SetTheory_Derive_Univ_1
  CLT3_Kernel_Env CLT_Semantics_WellDenoted CLT_Model_Rules_Motive CLT_Kernel_ExprOps CLT_Kernel_Level
  CL_Model_OpenedCtx_1 CLT_Semantics_Sat CLT_Kernel_Env CLT_SetTheory_Core CL_Kernel_ExprOps_1
  CL_Model_Rules_Sound_2 CLT_Model_Env_EnvModel CL_Verify_Shift_2 CL_Model_Env_EnvModel_1 CLT_Rules_Rel
  CLT_Model_Currency CLT_Verify_Shift CLT_Verify_Denote CLT_SetTheory_Derive_TypeU CLT_Verify_InferLeaves
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_Kernel_TypeChecker_1 CL3_Model_Capstone_1 CL3_Model_Tiers_1
  CL3_Model_Tiers_2 CL3_Model_Tiers_3 CL3_Model_Claims_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Model_Rules_Recompose_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_BlockRecTyping_1 CL3_Model_Inductives_BlockRecTyping_2
  CL3_Model_Inductives_BlockRecTyping_3 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Verify_Rules_Bridge_1 CL3_Model_Inductives_GenClsFrame_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

val small_metis = metisTools.GEN_METIS_TAC
  (metisTools.update_limit (K {time = SOME 2.0, infs = SOME 25000}) metisTools.defaults);

Theorem gencls_frame_domain:
  !L doms i rho D. LENGTH doms = D ==> CL_SetTheory L ==> i < D ==>
  (!l. l < D ==> !sigma ys.
    CL_Semantics_SpineFit L sigma (TAKE l doms) ys ==>
    CL_Model_WellDenotedTy L (CL_Semantics_consList ys sigma)
      (CL_List_getD doms l CL_Term_instInhabitedTerm)) ==>
  CL_Semantics_Sat L (REVERSE doms) rho ==>
  CL_Model_WellDenotedTy L (\j. rho (j + (D - 1 - i) + 1))
    (CL_List_getD doms i CL_Term_instInhabitedTerm)
Proof
  rpt strip_tac >>
  qpat_x_assum `LENGTH doms = D` (SUBST_ALL_TAC o SYM) >>
  qabbrev_tac `n = LENGTH (doms:CL_Term_Term list) - i` >>
  `n <= LENGTH doms /\ LENGTH doms - n = i /\ LENGTH doms - 1 - i + 1 = n`
    by (simp [Abbr `n`] >> decide_tac) >>
  `DROP n (REVERSE doms) = REVERSE (TAKE i doms)`
    by simp [DROP_REVERSE, BUTLASTN_TAKE] >>
  `CL_Semantics_Sat L (REVERSE (TAKE i doms)) (\j. rho (j+n))` by
    (qspecl_then [`L`, `REVERSE doms`, `rho`] mp_tac CL_Semantics_Sat_drop >> simp [] >>
     disch_then (qspec_then `n` mp_tac) >> simp []) >>
  `CL_Semantics_SpineFit L (CL_Semantics_shiftE (LENGTH (TAKE i doms)) 0 (\j. rho (j+n)))
    (TAKE i doms) (CL_Semantics_frameIdx (LENGTH (TAKE i doms)) (\j. rho (j+n)))` by
    (qspec_then `L` mp_tac CL_Model_spineFit_frameIdx_of_sat >> simp [] >>
     disch_then (qspecl_then [`TAKE i doms`, `\j. rho (j+n)`] mp_tac) >> simp []) >>
  `LENGTH doms - 1 - i + 1 = n` by (simp [Abbr `n`] >> decide_tac) >>
  qpat_x_assum `LENGTH doms - 1 - i + 1 = n`
    (fn th => PURE_REWRITE_TAC [GSYM ADD_ASSOC, th]) >>
  qpat_x_assum `!l. _` (qspec_then `i` mp_tac) >> simp [] >>
  disch_then (qspecl_then
    [`CL_Semantics_shiftE (LENGTH (TAKE i doms)) 0 (\j. rho (j+n))`,
     `CL_Semantics_frameIdx (LENGTH (TAKE i doms)) (\j. rho (j+n))`] mp_tac) >>
  simp [CL_Semantics_consList_frameIdx]
QED

(* Lean: ConLeche.Model.graded_of_infer_openers  Model_Inductives_GenClsFrame.lean:110 *)
Theorem CL_Model_graded_of_infer_openers:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(psi:CL_Name -> num) (FF:num) (D:num) (fr:CL_Expr list) (doms:CL_Term_Term list).
          LENGTH doms = D ==>
          (!(i:num) (x:CL_Expr). oEL i fr = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar i ty)) ==>
          (!(x:CL_Expr). MEM x fr ==> CL_Expr_WScoped D x) ==>
          (!(x:CL_Expr). MEM x fr ==> CL_Expr_looseBVarsBounded 0 (CL_Expr_fvarTypeD x)) ==>
          (!(i:num) (x:CL_Expr).
             oEL i fr = SOME x ==>
             CL_Verify_denote (FST mpC) envC psi i (CL_Expr_fvarTypeD x) =
               SOME (CL_List_getD doms i CL_Term_instInhabitedTerm)) ==>
          (!(l:num).
             l < D ==>
             (!(sigma:num -> 'V) (ys:'V list).
                CL_Semantics_SpineFit L sigma (TAKE l doms) ys ==>
                CL_Model_WellDenotedTy L (CL_Semantics_consList ys sigma)
                  (CL_List_getD doms l CL_Term_instInhabitedTerm))) ==>
          (!(e:CL_Expr) (t:CL_Expr).
             CL_inferTypeCore CL_CheckMode_verified F envC FF D e = CL_Except_ok t ==>
             CL_Expr_WScoped D e ==>
             CL_Expr_looseBVarsBounded 0 e ==>
             (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e) ==> MEM (CL_Expr_fvar (FST l) (SND l)) fr) ==>
             (?(w:CL_Term_Term).
                CL_Verify_denote (FST mpC) envC psi D e = SOME w /\
                (!(sigma:num -> 'V) (ys:'V list).
                   CL_Semantics_SpineFit L sigma doms ys ==>
                   CL_Semantics_WellDenoted L (CL_Semantics_consList ys sigma) w) /\
                (!(u:CL_Level).
                   CL_whnf CL_CheckMode_verified F envC FF D t = CL_Except_ok (CL_Expr_sort u) ==>
                   (!(sigma:num -> 'V) (ys:'V list).
                      CL_Semantics_SpineFit L sigma doms ys ==>
                      CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_consList ys sigma) w)))))))
Proof
  rpt (gen_tac ORELSE disch_then strip_assume_tac) >>
  `CL_Expr_LeavesBounded e` by small_metis [CL_Model_leavesBounded_of_openers] >>
  `!l. MEM l (CL_Expr_fvarLeaves e) ==> FST l < D`
    by small_metis [CL_Expr_fvarLeaves_lt_of_wscoped] >>
  `!i. i < D ==> oEL (D - 1 - i) (REVERSE doms) =
                     SOME (CL_List_getD doms i CL_Term_instInhabitedTerm)` by
    (rpt strip_tac >> `D - 1 - i < D /\ PRE (D - (D - 1 - i)) = i` by decide_tac >>
     simp [oEL_THM, CL_List_getD_def, CL_Option_getD_def] >>
     qspecl_then [`D - 1 - i`, `doms`] mp_tac EL_REVERSE >> PURE_ASM_REWRITE_TAC [] >> simp []) >>
  `CL_Model_CtxOk L envC (FST mpC) psi D (REVERSE doms) e` by
    (qspecl_then [`L`, `envC`, `FST mpC`, `psi`] mp_tac CL_Model_ctxOk_of_openers >>
     impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
     impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
     impl_tac >- (qspecl_then [`L`, `envC`, `FST mpC`] mp_tac CL_Model_EnvModel_acval_closed >> simp []) >>
     disch_then (qspecl_then [`D`, `fr`, `\i. CL_List_getD doms i CL_Term_instInhabitedTerm`,
                              `REVERSE doms`] mp_tac) >>
     ntac 4 (impl_tac >- simp []) >>
     disch_then (qspecl_then [`e`, `D`] mp_tac) >>
     ntac 3 (impl_tac >- simp []) >>
     impl_tac >-
       (rpt strip_tac >>
         qspecl_then [`L`, `doms`, `i`, `rho`, `D`] mp_tac gencls_frame_domain >> simp []) >> simp []) >>
  `?w. CL_Verify_denote (FST mpC) envC psi D e = SOME w`
    by small_metis [CL_Model_acceptedReads_of] >>
  `CL_Model_Rules_RulesInputs L envC (FST mpC) psi`
    by small_metis [CL_Model_Rules_RulesInputs_ofSem] >>
  `CL_Rules_Infer envC CL_Rules_Grade_full D e t` by small_metis [CL_Rules_inferTypeCore_bridge] >>
  `CL_Model_Rules_InferSemFull L envC (FST mpC) psi D e t`
    by (qspec_then `L` mp_tac CL_Model_Rules_infer_sound >> simp [] >>
        disch_then (qspecl_then [`envC`, `FST mpC`] mp_tac) >> simp [] >>
        disch_then (qspec_then `psi` mp_tac) >> simp [] >>
        disch_then (qspecl_then [`CL_Rules_Grade_full`, `D`, `e`, `t`] mp_tac) >>
        simp [CL_Model_Rules_InferSem_def]) >>
  `CL_Model_Rules_Frame D e` by simp [CL_Model_Rules_Frame_def] >>
  `CL_Model_Rules_Graded L (REVERSE doms) w` by
    (qspec_then `L` mp_tac CL_Model_Rules_InferSemFull_global >>
     impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
     disch_then (qspecl_then [`envC`, `FST mpC`] mp_tac) >>
     impl_tac >- FIRST_ASSUM ACCEPT_TAC >>
     disch_then (qspecl_then [`psi`, `D`, `e`, `t`] mp_tac) >>
     ntac 2 (impl_tac >- FIRST_ASSUM ACCEPT_TAC) >>
     disch_then (qspecl_then [`REVERSE doms`, `w`] mp_tac) >>
     simp [] >> small_metis []) >>
  `!sigma ys. CL_Semantics_SpineFit L sigma doms ys ==>
     CL_Semantics_Sat L (REVERSE doms) (CL_Semantics_consList ys sigma)` by
    (rpt strip_tac >>
     qspec_then `L` mp_tac CL_Model_sat_of_spineFit >> simp [] >>
     disch_then (qspecl_then [`doms`, `ys`, `[]`, `sigma`] mp_tac) >>
     simp [CL_Semantics_Sat_nil]) >>
  qexists_tac `w` >> simp [] >> conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `CL_Model_Rules_Graded _ _ _`
        (qspec_then `CL_Semantics_consList ys sigma` mp_tac o REWRITE_RULE [CL_Model_Rules_Graded_def]) >>
      simp []) >>
  rpt strip_tac >>
  `CL_Model_WhnfClaim L envC (FST mpC) psi FF /\ CL_Model_InferClaim L envC (FST mpC) psi FF` by
    (qspec_then `L` mp_tac CL_Model_Rules_checkSoundAt >> simp [] >>
     disch_then (qspecl_then [`envC`, `psi`, `FST mpC`] mp_tac) >> simp [] >>
     disch_then (qspec_then `FF` mp_tac) >> simp []) >>
  `CL_Model_InferReads L envC (FST mpC) psi FF` by
    (qspec_then `L` mp_tac CL_Model_inferReads_of >> simp [] >>
     disch_then (qspecl_then [`envC`, `psi`, `FF`, `FST mpC`] mp_tac) >> simp []) >>
  `CL_Model_SortSemAt L envC (FST mpC) psi FF` by
    (qspec_then `L` mp_tac CL_Model_sortSemAt_of_claims >> simp [] >>
     disch_then (qspecl_then [`psi`, `envC`, `FST mpC`] mp_tac) >> simp [] >>
     disch_then (qspec_then `FF` mp_tac) >> simp []) >>
  qpat_x_assum `CL_Model_SortSemAt _ _ _ _ _`
    (mp_tac o REWRITE_RULE [CL_Model_SortSemAt_def]) >>
  disch_then (qspecl_then [`D`, `e`, `t`, `u`, `REVERSE doms`, `w`] mp_tac) >> simp [] >>
  disch_then (qspec_then `CL_Semantics_consList ys sigma` mp_tac) >> simp [] >>
  small_metis [CL_SetTheory_IsTy_of_mem_univ]
QED
