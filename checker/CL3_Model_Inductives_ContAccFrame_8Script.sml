Theory CL3_Model_Inductives_ContAccFrame_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Name
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core
  CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Shift CLT_Model_Rules_Inputs
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Tg CLT_Verify_Denote_Lemmas
  CLT_Verify_InferLeaves CLT_Verify_Level CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_TupleTower CL_SetTheory_Derive_Sep_1 CLT_SetTheory_Derive_Empty CL_SetTheory_Derive_Tg_1
  CLT_SetTheory_Derive_Sep CL3_Kernel_Inductives_Positivity_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8
  CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10 CL3_Model_Inductives_ContWalk_1
  CL3_Model_Inductives_ContWalk_2 CL3_Model_Inductives_ContWalk_3 CL3_Model_Inductives_ContWalk_4
  CL3_Model_Inductives_ContWalk_5 CL3_Model_Inductives_ContWalk_6 CL3_Model_Inductives_ContWalk_7
  CL3_Model_Inductives_ContWalk_8 CL3_Model_Inductives_ContWalk_9 CL3_Model_Inductives_ContWalk_10
  CL3_Model_Inductives_ContWalk_11 CL3_Model_Inductives_ContWalk_12 CL3_Model_Inductives_ContWalk_13
  CL3_Model_Inductives_ContWalk_14 CL3_Model_Inductives_NestPosAcc_1 CL3_Model_Inductives_NestPosAcc_2
  CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3
  CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Semantics_Inductives_HoleAcc_1 CL3_Semantics_Inductives_HoleAcc_2
  CL3_Semantics_Inductives_HoleAcc_3 CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2
  CL3_Semantics_Inductives_TeleAcc_1 CL3_Semantics_Inductives_TeleAcc_2 CL3_Semantics_Inductives_TeleAcc_3
  CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_Access_1 CL3_SetModel_Access_2 CL3_SetModel_Access_3
  CL3_SetModel_Access_4 CL3_SetModel_Access_5 CL3_SetModel_Access_6 CL3_SetModel_Access_7 CL3_SetModel_Access_8
  CL3_SetModel_Access_9 CL3_Model_CtxOkP_1 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_ContAccRel_1
  CL3_Model_Inductives_ContAccRel_2 CL3_Model_Inductives_ContAccRel_3 CL3_Model_Inductives_ContAccRel_4
  CL3_Model_Inductives_ContAccRel_5 CL3_Model_Inductives_ContAccRel_6 CL3_Model_Inductives_ContAccRel_7
  CL3_Model_Inductives_ContAccRel_8 CL3_Model_Inductives_ContLeaf_1 CL3_Model_Inductives_ContLeaf_2
  CL3_Model_Inductives_ContLeaf_3 CL3_Model_Inductives_ContLeaf_4 CL3_Model_Inductives_ContLeaf_5
  CL3_Model_Inductives_ContLeaf_6 CL3_Semantics_NoBVar_1 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Env_LfpAcc_1
  CL3_Model_Env_LfpAcc_2 CL3_Model_Env_LfpAcc_3 CL3_Model_Env_LfpAcc_4 CL3_Model_Env_LfpAcc_5
  CL3_Model_Env_LfpAcc_6 CL3_Model_Env_LfpAcc_7 CL3_Model_Env_LfpAcc_8 CL3_SetTheory_Derive_LfpTuple_1
  CL3_SetTheory_Derive_LfpTuple_2 CL3_Model_Inductives_ContAccFrame_1 CL3_Model_Inductives_ContAccFrame_2
  CL3_Model_Inductives_ContAccFrame_3 CL3_Model_Inductives_ContAccFrame_4 CL3_Model_Inductives_ContAccFrame_5
  CL3_Model_Inductives_ContAccFrame_6 CL3_Model_Inductives_ContAccFrame_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.frameAccOut_of  Model_Inductives_ContAccFrame.lean:724 *)
Theorem CL_Model_frameAccOut_of:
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
                         (!(w:num) (prog:CL_NestHole list).
                            CL_NestCtx_hiAt ctx (LENGTH prog) = hi ==>
                            (!(Deltah:CL_Term_Term list) (R0:(num -> 'V) -> (num -> 'V) -> bool).
                               CL_Model_HoleRelA L env (FST mp) phi w ctx prog hi Deltah R0 ==>
                               LENGTH Deltah = hi ==>
                               (!(x:CL_Expr). MEM x ds ==> CL_Model_CtxOkP L env (FST mp) phi hi Deltah x) ==>
                               (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
                               (!(rho:num -> 'V) (rho':num -> 'V).
                                  R0 rho rho' ==>
                                  CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho /\
                                  CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho') ==>
                               (!(g:num) (j:num).
                                  CL_Model_InGrp D grp g ==>
                                  j < D.nctors g ==>
                                  CL_Model_FrameCtorAcc L w (hi + LENGTH grp) ctx.nP
                                    (CL_Model_HoleQ ctx (REVERSE (CL_grpNews us ds hi grp) ++ prog)
                                       (hi + LENGTH grp))
                                    R0
                                    D
                                    (CL_Level_substFn phi lps us)
                                    grp
                                    dsa
                                    hi
                                    g
                                    j) ==>
                               CL_Model_FrameAccOut L w ctx prog hi R0 D (CL_Level_substFn phi lps us) dsa
                                 (CL_Model_InGrp D grp))))))))))
Proof
  rpt strip_tac
  >> let
       fun known asl t =
         case List.find (fn a => aconv a t) asl of
           SOME a => ASSUME a
         | NONE => let val (l,r) = boolSyntax.dest_conj t
                   in CONJ (known asl l) (known asl r) end
       fun feed asl th =
         (feed asl (MP th (known asl (fst (boolSyntax.dest_imp (concl th))))))
         handle HOL_ERR _ => th
       fun setup th [] tt (asl,g) = tt (feed asl th) (asl,g)
         | setup th (q::qs) tt (asl,g) =
             Q.SPEC_THEN q (fn th' => setup th' qs tt) (feed asl th) (asl,g)
       val common = [`L`,`env`,`phi`,`mp`,`D`,`ctx`,`lps`,`us`,`hi`,`ds`,`dsa`,`grp`,`Deltah`]
       fun with_fact pat qs tt = qpat_x_assum pat (fn th => assume_tac th >> qspecl_then qs tt th)
     in
       setup CL_Model_frame_item_fwd (common @ [`prog`]) assume_tac >>
       setup CL_Model_frame_item_nofit common assume_tac >>
       setup CL_Model_frame_item_bwd [`L`,`phi`,`D`,`lps`,`us`,`hi`,`dsa`,`grp`] assume_tac >>
       setup CL_Model_grp_idx_eq common assume_tac >>
       with_fact `CL_Model_EnvModelM L env (FST mp) (SND mp)` []
         (assume_tac o List.last o CONJUNCTS o REWRITE_RULE [Once CL_Model_EnvModelM_def]) >>
       `CL_Model_LfpClause L (FST mp) D` by
         (with_fact `!D. MEM D (SND mp) ==> CL_Model_LfpClause L (FST mp) D /\ _` [`D`] mp_tac >> simp []) >>
       with_fact `CL_Model_LfpClause L (FST mp) D` []
         (fn th => MAP_EVERY assume_tac (List.take (CONJUNCTS (REWRITE_RULE [Once CL_Model_LfpClause_def] th),5))) >>
       with_fact `CL_Model_HoleRelA L env (FST mp) phi w ctx prog hi Deltah R0` []
         (MAP_EVERY assume_tac o CONJUNCTS o REWRITE_RULE [Once CL_Model_HoleRelA_def,
          CL_Semantics_FrameRel_AgreesOff_def, CL_Semantics_FrameRel_Symm_def]) >>
       `!p p'. R0 p p' ==> CL_Semantics_AgreeOff (CL_Model_holeP hi ctx.nP hi) p p'` by
         (qpat_x_assum `!p p'. R0 p p' ==> CL_Semantics_AgreeOff _ p p'` mp_tac >> simp []) >>
       `ctx.nP <= hi` by (qpat_x_assum `CL_NestCtx_hiAt ctx (LENGTH prog) = hi` mp_tac >>
          simp [CL_NestCtx_hiAt_def] >> decide_tac) >>
       qabbrev_tac `psi = CL_Level_substFn phi lps us` >>
       qabbrev_tac `key = CL_Model_keyFrame L dsa hi` >>
       qabbrev_tac `idx = \p. CL_Model_LfpDatum_idx L D psi (key p)` >>
       qabbrev_tac `carr = \p. CL_Model_LfpDatum_carrier L D psi (key p)` >>
       qabbrev_tac `gg = CL_Model_InGrp D grp` >>
       qabbrev_tac `fv = CL_Model_frameVal L D psi grp dsa hi` >>
       qabbrev_tac `fo = CL_Model_frameOcc L D psi grp` >>
       qabbrev_tac `qq = CL_Model_HoleQ ctx (REVERSE (CL_grpNews us ds hi grp) ++ prog) (hi + LENGTH grp)` >>
       qabbrev_tac `theta = \p Y. D.Phi psi (key p) (CL_SetTheory_mixT gg (carr p) Y)` >>
       qabbrev_tac `sp = \p. ?p0. R0 p p0` >>
       qabbrev_tac `hasP = \p o1. CL_Semantics_Adm (CL_Model_HoleQ ctx prog hi) o1 /\ CL_Semantics_Holds L p o1` >>
       `!p. sp p ==> CL_Semantics_Sat L (REVERSE (D.params psi)) (key p)` by
         (rw [Abbr`sp`] >> fs [CL_Model_KeyFit_def, CL_Model_LfpDatum_FrFit_def, Abbr`psi`, Abbr`key`] >> metis_tac []) >>
       `!p p'. R0 p p' ==> !m. gg m ==> idx p m = idx p' m` by
         (rw [Abbr`idx`, Abbr`key`, Abbr`gg`, Abbr`psi`] >> metis_tac []) >>
       `!m. gg m ==> m < D.N` by (fs [Abbr`gg`, CL_Model_InGrp_def] >> metis_tac [LESS_LESS_EQ_TRANS]) >>
       `!g j. gg g ==> j < D.nctors g ==> CL_Model_FrameCtorAcc L w (hi + LENGTH grp) ctx.nP qq R0 D psi grp dsa hi g j` by
         fs [Abbr`gg`, Abbr`qq`, Abbr`psi`] >>
       qpat_x_assum `!g j. gg g ==> _` (assume_tac o REWRITE_RULE [CL_Model_FrameCtorAcc_def]) >>
       (* Choose constructor bounds; use the empty set outside the group. *)
       qabbrev_tac `tb = \g j. if gg g /\ j < D.nctors g then
         (@TB. (!sigma. w <> 0 ==> L.Mem (TB sigma) (CL_SetTheory_tg L w)) /\
               (!sigma sigma'. (!q. CL_Model_ParamPos (hi + LENGTH grp) ctx.nP q ==> sigma q = sigma' q) ==> TB sigma = TB sigma') /\
               (!p p0 Y. R0 p p0 ==> CL_SetTheory_InTupleSpace L (D.w psi) D.N (idx p) Y ==>
                 !t fs. CL_Model_LfpDatum_HFits L D psi (key p) (CL_SetTheory_mixT gg (carr p) Y) t g j fs ==>
                   ?B gi. CL_SetTheory_Subset L B (TB (fv p Y)) /\
                     (!b. L.Mem b B ==> CL_Semantics_Adm qq (gi b) /\ CL_Semantics_Holds L (fv p Y) (gi b)) /\
                     (!p' Y'. R0 p p' ==> CL_SetTheory_InTupleSpace L (D.w psi) D.N (idx p') Y' ==>
                       (!b. L.Mem b B ==> CL_Semantics_Holds L (fv p' Y') (gi b)) ==>
                       CL_Model_LfpDatum_HFits L D psi (key p') (CL_SetTheory_mixT gg (carr p') Y') t g j fs)))
         else \p. CL_SetTheory_empty L` >>
       `!g j. gg g ==> j < D.nctors g ==>
               (!sigma. w <> 0 ==> L.Mem (tb g j sigma) (CL_SetTheory_tg L w)) /\
               (!sigma sigma'. (!q. CL_Model_ParamPos (hi + LENGTH grp) ctx.nP q ==> sigma q = sigma' q) ==> tb g j sigma = tb g j sigma') /\
               (!p p0 Y. R0 p p0 ==> CL_SetTheory_InTupleSpace L (D.w psi) D.N (idx p) Y ==>
                 !t fs. CL_Model_LfpDatum_HFits L D psi (key p) (CL_SetTheory_mixT gg (carr p) Y) t g j fs ==>
                   ?B gi. CL_SetTheory_Subset L B (tb g j (fv p Y)) /\
                     (!b. L.Mem b B ==> CL_Semantics_Adm qq (gi b) /\ CL_Semantics_Holds L (fv p Y) (gi b)) /\
                     (!p' Y'. R0 p p' ==> CL_SetTheory_InTupleSpace L (D.w psi) D.N (idx p') Y' ==>
                       (!b. L.Mem b B ==> CL_Semantics_Holds L (fv p' Y') (gi b)) ==>
                       CL_Model_LfpDatum_HFits L D psi (key p') (CL_SetTheory_mixT gg (carr p') Y') t g j fs))` by
         (rpt gen_tac >> disch_tac >> disch_tac >>
          with_fact `!g j. gg g ==> j < D.nctors g ==> ?TB. _` [`g`,`j`]
            (mp_tac o SELECT_RULE o UNDISCH_ALL) >>
          Q.UNABBREV_TAC `tb` >> CONV_TAC (DEPTH_CONV BETA_CONV) >>
          with_fact `gg g` [] (fn gth =>
            with_fact `j < D.nctors g` [] (fn jth => PURE_REWRITE_TAC [CONJ gth jth, COND_CLAUSES])) >>
          MAP_EVERY Q.UNABBREV_TAC [`idx`,`carr`,`key`,`gg`,`fv`] >>
          CONV_TAC (DEPTH_CONV BETA_CONV) >> REWRITE_TAC []) >>
       `!g j sigma. w <> 0 ==> L.Mem (tb g j sigma) (CL_SetTheory_tg L w)` by
         (rpt strip_tac >> Cases_on `gg g /\ j < D.nctors g`
          >- (with_fact `!g j. gg g ==> j < D.nctors g ==> (!sigma. _) /\ _` [`g`,`j`] mp_tac >> simp [])
          >> simp [Abbr`tb`, CL_SetTheory_empty_mem_tg]) >>
       `!p p' Y Y'. (!q. CL_Model_ParamPos hi ctx.nP q ==> p q = p' q) ==>
          !q. CL_Model_ParamPos (hi + LENGTH grp) ctx.nP q ==> fv p Y q = fv p' Y' q` by
         (simp [CL_Model_ParamPos_def, Abbr`fv`] >> rpt strip_tac >>
          `q = (q - LENGTH grp) + LENGTH grp` by decide_tac >>
          pop_assum (fn th => CONV_TAC (ONCE_DEPTH_CONV (REWR_CONV th))) >>
          simp [CL_Model_frameVal_ge] >> first_x_assum irule >> decide_tac) >>
       `!g j p p' Y Y'. (!q. CL_Model_ParamPos hi ctx.nP q ==> p q = p' q) ==>
          tb g j (fv p Y) = tb g j (fv p' Y')` by
         (rpt gen_tac >> disch_tac >> Cases_on `gg g /\ j < D.nctors g`
          >- (fs [] >> with_fact `!g j. gg g ==> j < D.nctors g ==> (!sigma. _) /\ _` [`g`,`j`] mp_tac >> simp [] >>
              disch_then (irule o CONJUNCT1 o CONJUNCT2) >> metis_tac [])
          >> simp [Abbr`tb`]) >>
       qabbrev_tac `bounds = \p m. CL_Model_LfpDatum_finUnion L (\j. tb m j (fv p (carr p))) (D.nctors m)` >>
       qabbrev_tac `a0 = \p. CL_Model_LfpDatum_finUnion L (bounds p) D.N` >>
       `!p. w <> 0 ==> L.Mem (a0 p) (CL_SetTheory_tg L w)` by
         (rw [Abbr`a0`, Abbr`bounds`] >> irule CL_Model_LfpDatum_finUnion_mem >> simp [] >>
          rpt strip_tac >> irule CL_Model_LfpDatum_finUnion_mem >> simp []) >>
       `!p p'. (!q. CL_Model_ParamPos hi ctx.nP q ==> p q = p' q) ==> a0 p = a0 p'` by
         (rw [Abbr`a0`, Abbr`bounds`] >> AP_THM_TAC >> AP_TERM_TAC >> simp [FUN_EQ_THM] >>
          gen_tac >> AP_THM_TAC >> AP_TERM_TAC >> simp [FUN_EQ_THM]) >>
       `!p. CL_SetTheory_InTupleSpace L (D.w psi) D.N (idx p) (carr p)` by
         simp [Abbr`idx`, Abbr`carr`, CL_Model_LfpDatum_carrier_def, CL_SetTheory_lfpTuple_mem] >>
       `!p. sp p ==> CL_SetTheory_MapsTuple L (D.w psi) D.N (idx p) (D.Phi psi (key p))` by
         (rw [Abbr`idx`] >> metis_tac []) >>
       `!p. sp p ==> CL_SetTheory_AccW L (D.w psi) D.N (idx p) (D.Phi psi (key p))` by
         (rw [Abbr`idx`] >> irule CL_Model_LfpClause_acc >> metis_tac []) >>
       `!p. sp p ==> CL_SetTheory_MonoTuple L (D.w psi) D.N (idx p) (D.Phi psi (key p))` by
         (rpt strip_tac >> irule CL_SetTheory_AccW_mono >> simp []) >>
       `!p. sp p ==> ?C. CL_SetTheory_IsClosedTuple L (D.w psi) D.N (idx p) (D.Phi psi (key p)) C` by
         (rw [Abbr`idx`] >> irule CL_Model_LfpClause_closed >> metis_tac []) >>
       `!p Y. CL_SetTheory_InTupleSpace L (D.w psi) D.N (idx p) Y ==>
          CL_SetTheory_InTupleSpace L (D.w psi) D.N (idx p) (CL_SetTheory_mixT gg (carr p) Y)` by
         (rpt strip_tac >> irule CL_SetTheory_mixT_mem >> simp []) >>
       `!p Y m i x. sp p ==> CL_SetTheory_InTupleSpace L (D.w psi) D.N (idx p) Y ==>
          m < D.N ==> L.Mem i (idx p m) ==>
          (L.Mem x (CL_SetTheory_app L (theta p Y m) i) <=>
           ?j fs. CL_Model_LfpDatum_HFits L D psi (key p) (CL_SetTheory_mixT gg (carr p) Y) i m j fs /\
                  x = D.inj psi m j fs)` by
         (rpt gen_tac >> rpt (disch_tac) >>
          `CL_SetTheory_InTupleSpace L (D.w psi) D.N (idx p) (CL_SetTheory_mixT gg (carr p) Y)` by simp [] >>
          fs [Abbr`idx`, Abbr`theta`] >> metis_tac []) >>
       (* Keep the fitted new occurrences and the shifted enclosing ones. *)
       `CL_SetTheory_AccJointG L (D.w psi) D.N idx sp R0 hasP gg theta a0` by
         (PURE_REWRITE_TAC [CL_SetTheory_AccJointG_def] >> rpt strip_tac >>
          `?p0. R0 p p0` by (Q.UNABBREV_TAC `sp` >> FIRST_ASSUM (ACCEPT_TAC o CONV_RULE (DEPTH_CONV BETA_CONV))) >> pop_assum strip_assume_tac >>
          with_fact `!p Y m i x. sp p ==> _` [`p`,`Y`,`m`,`i`,`x`] mp_tac >> simp [] >>
          strip_tac >>
          `j < D.nctors m` by
            (with_fact `CL_Model_LfpDatum_HFits L D psi (key p) _ i m j fs` []
               (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [Once CL_Model_LfpDatum_HFits_def])) >>
          with_fact `!g j. gg g ==> j < D.nctors g ==> (!sigma. _) /\ _` [`m`,`j`]
            (fn th => setup (CONJUNCT2 (CONJUNCT2 (UNDISCH_ALL th)))
              [`p`,`p0`,`Y`,`i`,`fs`] strip_assume_tac) >>
          qabbrev_tac `nonfit = \b. FST (gi b) < LENGTH grp /\
              ~CL_Semantics_SpineFit L (key p) (D.ids (FST (fo (gi b))) psi) (FST (SND (gi b)))` >>
          `!b. L.Mem b B ==>
            (FST (gi b) < LENGTH grp /\ gg (FST (fo (gi b))) /\ CL_SetTheory_InTup L D.N (idx p) Y (fo (gi b)) /\
              (!r. R0 p r ==> CL_Semantics_SpineFit L (key r) (D.ids (FST (fo (gi b))) psi) (FST (SND (gi b)))) /\ ~nonfit b) \/
            (LENGTH grp <= FST (gi b) /\ hasP p (FST (gi b) - LENGTH grp, SND (gi b)) /\ ~nonfit b) \/
            (nonfit b /\ LENGTH (FST (SND (gi b))) = LENGTH (D.ids (FST (fo (gi b))) psi))` by
            (rpt strip_tac >>
             `CL_Semantics_Adm qq (gi b) /\ CL_Semantics_Holds L (fv p Y) (gi b)` by simp [] >>
             `CL_Semantics_Sat L Deltah p` by metis_tac [] >>
             `CL_Model_KeyFit L D psi dsa hi p` by metis_tac [] >>
             with_fact `!rho Y. CL_Semantics_Sat L Deltah rho ==> _` []
                (fn th => setup th [`p`,`Y`,`gi b`] strip_assume_tac)
             >- (`!r. R0 p r ==> CL_Semantics_SpineFit L (key r)
                  (D.ids (FST (fo (gi b))) psi) (FST (SND (gi b)))` by metis_tac [] >>
                 `R0 p p` by metis_tac [] >> disj1_tac >> simp [Abbr`nonfit`, Abbr`idx`])
             >- (disj2_tac >> disj1_tac >> simp [Abbr`hasP`, Abbr`nonfit`] >> decide_tac)
             >> disj2_tac >> disj2_tac >> simp [Abbr`nonfit`]) >>
          qexistsl_tac [`CL_SetTheory_sep L B (\b. ~nonfit b)`,
             `\b. if FST (gi b) < LENGTH grp then INR (fo (gi b)) else INL (FST (gi b) - LENGTH grp,SND (gi b))`] >>
          simp [CL_SetTheory_mem_sep, CL_SetTheory_Subset_def] >> rpt conj_tac
          >- (rpt strip_tac >>
              `L.Mem z (tb m j (fv p Y))` by fs [CL_SetTheory_Subset_def] >>
              `tb m j (fv p Y) = tb m j (fv p (carr p))` by simp [] >>
              `CL_SetTheory_Subset L (tb m j (fv p (carr p))) (bounds p m)` by
                (simp [Abbr`bounds`] >>
                 setup CL_Model_LfpDatum_subset_finUnion [`L`,`\j. tb m j (fv p (carr p))`,`D.nctors m`,`j`] (fn th => mp_tac th >> simp [])) >>
              `CL_SetTheory_Subset L (bounds p m) (a0 p)` by
                (simp [Abbr`a0`] >> setup CL_Model_LfpDatum_subset_finUnion [`L`,`bounds p`,`D.N`,`m`] (fn th => mp_tac th >> simp [])) >>
              metis_tac [CL_SetTheory_Subset_def])
          >- (rpt strip_tac >>
              with_fact `!b. L.Mem b B ==> (_ \/ _)` [] (fn th => setup th [`b`] strip_assume_tac)
              >- simp [CL_SetTheory_ItemIn_def]
              >- (`~(FST (gi b) < LENGTH grp)` by decide_tac >> simp [CL_SetTheory_ItemIn_def])
              >> fs [])
          >> rpt strip_tac >>
          `?p0'. R0 p' p0'` by (Q.UNABBREV_TAC `sp` >> FIRST_ASSUM (ACCEPT_TAC o CONV_RULE (DEPTH_CONV BETA_CONV))) >> pop_assum strip_assume_tac >>
          `!b. L.Mem b B ==> CL_Semantics_Holds L (fv p' Y') (gi b)` by
            (rpt strip_tac >>
             with_fact `!b. L.Mem b B ==> (_ \/ _)` [] (fn th => setup th [`b`] strip_assume_tac)
             >- (`CL_SetTheory_InTup L D.N (CL_Model_LfpDatum_idx L D psi (key p')) Y' (fo (gi b))` by
                   (qpat_x_assum `!b. L.Mem b B /\ ~nonfit b ==> _`
                      (fn th => setup th [`b`] mp_tac) >> simp [CL_SetTheory_ItemIn_def, Abbr`idx`]) >>
                 `CL_Semantics_SpineFit L (key p') (D.ids (FST (fo (gi b))) psi) (FST (SND (gi b)))` by simp [] >>
                 with_fact `!rho' Y' oo. FST oo < LENGTH grp ==> _` []
                   (fn th => setup th [`p'`,`Y'`,`gi b`] ACCEPT_TAC))
             >- (`~(FST (gi b) < LENGTH grp)` by decide_tac >>
                 qpat_x_assum `!b. L.Mem b B /\ ~nonfit b ==> _`
                   (fn th => setup th [`b`] mp_tac) >>
                 simp [CL_SetTheory_ItemIn_def, Abbr`hasP`, Abbr`fv`, Abbr`psi`, CL_Model_holds_frameVal_ge])
             >> `CL_Semantics_Adm qq (gi b) /\ CL_Semantics_Holds L (fv p Y) (gi b)` by simp [] >>
             with_fact `!rho rho' Y Y' oo. FST oo < LENGTH grp ==> _` []
               (fn th => setup th [`p`,`p'`,`Y`,`Y'`,`gi b`] mp_tac) >>
             fs [Abbr`nonfit`, Abbr`idx`] >> metis_tac []) >>
          with_fact `!p Y m i x. sp p ==> _` [`p'`,`Y'`,`m`,`i`,`D.inj psi m j fs`] mp_tac >> simp [] >>
          `idx p m = idx p' m` by simp [] >>
          metis_tac []) >>
       `!p. sp p ==> ?C. CL_SetTheory_IsClosedTuple L (D.w psi) D.N (idx p) (theta p) C` by
         (rpt strip_tac >> qexists_tac `carr p` >>
          simp [Abbr`theta`, Abbr`carr`, Abbr`idx`, CL_Model_LfpDatum_carrier_def] >>
          irule CL_SetTheory_mixT_isClosed >> metis_tac []) >>
       `!p. sp p ==> CL_SetTheory_MapsTuple L (D.w psi) D.N (idx p) (theta p)` by
         (rw [Abbr`theta`] >> irule CL_SetTheory_mixT_mapsTuple >> simp []) >>
       `!p. sp p ==> ?A. CL_SetTheory_AccTuple L (D.w psi) D.N (idx p) D.N (idx p) (theta p) A` by
         (rpt strip_tac >>
          `CL_SetTheory_AccW L (D.w psi) D.N (idx p) (D.Phi psi (key p))` by simp [] >>
          pop_assum (strip_assume_tac o REWRITE_RULE [CL_SetTheory_AccW_def]) >>
          qexists_tac `A` >> simp [Abbr`theta`] >> irule CL_SetTheory_accTuple_mixT >> simp []) >>
       `!p c. sp p ==> gg c ==> CL_SetTheory_lfpTuple L (D.w psi) D.N (idx p) (theta p) c = carr p c` by
         (rpt strip_tac >> simp [Abbr`theta`, Abbr`carr`, Abbr`idx`, CL_Model_LfpDatum_carrier_def] >>
          irule CL_SetTheory_lfpTuple_mixT >> metis_tac []) >>
       (* Transfer accessibility along the equality of the least tuples. *)
       setup CL_SetTheory_lfpP_acc_group [`L`,`D.w psi`,`D.N`,`idx`,`sp`,`R0`,`hasP`,`gg`,`theta`,`a0`] assume_tac >>
       simp [CL_Model_FrameAccOut_def, CL_Semantics_InvOn_def] >>
       qexists_tac `\p. CL_SetTheory_accPaths L (a0 p)` >>
       simp [CL_SetTheory_accPaths_mem] >>
       rpt conj_tac
       >- (rpt strip_tac >> AP_TERM_TAC >> simp [])
       >> rpt strip_tac >>
       `sp rho` by (simp [Abbr`sp`] >> metis_tac []) >>
       `gg c` by fs [Abbr`gg`] >>
       `c < D.N` by simp [] >>
       `L.Mem i (idx rho c)` by fs [Abbr`idx`, Abbr`key`, Abbr`psi`] >>
       `L.Mem x (CL_SetTheory_app L (carr rho c) i)` by fs [Abbr`carr`, Abbr`key`, Abbr`psi`] >>
       `L.Mem x (CL_SetTheory_app L (CL_SetTheory_lfpTuple L (D.w psi) D.N (idx rho) (theta rho) c) i)` by simp [] >>
       with_fact `!p. sp p ==> !m. m < D.N ==> gg m ==> _` []
         (fn th => setup th [`rho`,`c`,`i`,`x`] strip_assume_tac) >>
       qexistsl_tac [`B`,`g`] >> rpt conj_tac
       >- FIRST_ASSUM ACCEPT_TAC
       >- (rpt strip_tac >> fs [Abbr`hasP`])
       >> rpt strip_tac >>
       `sp rho'` by (simp [Abbr`sp`] >> metis_tac []) >>
       `!b. L.Mem b B ==> hasP rho' (g b)` by
         (rpt strip_tac >>
          qpat_x_assum `!b. L.Mem b B ==> hasP rho (g b)`
            (fn th => setup th [`b`] mp_tac) >> simp [Abbr`hasP`]) >>
       `L.Mem x (CL_SetTheory_app L (CL_SetTheory_lfpTuple L (D.w psi) D.N (idx rho') (theta rho') c) i)` by
         (with_fact `!p'. R0 rho p' ==> sp p' ==> _` [] (fn th => setup th [`rho'`] ACCEPT_TAC)) >>
       `CL_SetTheory_lfpTuple L (D.w psi) D.N (idx rho') (theta rho') c = carr rho' c` by
         (with_fact `!p c. sp p ==> gg c ==> CL_SetTheory_lfpTuple L _ _ _ _ c = carr p c` []
            (fn th => setup th [`rho'`,`c`] ACCEPT_TAC)) >>
       `L.Mem x (CL_SetTheory_app L (carr rho' c) i)` by metis_tac [] >>
       qpat_x_assum `L.Mem x (CL_SetTheory_app L (carr rho' c) i)` mp_tac >>
       simp [Abbr`carr`, Abbr`key`, Abbr`psi`]
     end
QED
