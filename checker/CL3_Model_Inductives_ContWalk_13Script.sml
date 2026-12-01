Theory CL3_Model_Inductives_ContWalk_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetModel_TupleTower CLT3_Kernel_Error CLT_Kernel_Env CLT_Model_Rules_Inputs CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Verify_Inductives_NestedRead CLT_Semantics_Interp CL_Verify_Denote_1
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Env CLT_Kernel_ExprOps CLT_Kernel_CoreDefs
  CLT_Semantics_Tower_TowerKit CLT_Rules_Rel CL_Verify_InstLevels_1 CLT_Kernel_Level CLT_Term_Subst
  CLT_Semantics_Sat CLT_SetTheory_Core CL_Verify_EnvWF_1 CLT_Model_Env_EnvModel CLT_Model_Rules_Motive
  CLT_Verify_EnvWF CLT_Verify_Level CLT_SetTheory_Derive_LfpFam CLT_Verify_Shift CLT_Verify_Denote_Lemmas
  CLT_Verify_Denote CLT_Verify_InferLeaves CL3_Model_Inductives_NestPosMono_1
  CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3 CL3_Kernel_Inductives_Positivity_1
  CL3_Model_CtxOkP_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Reading_SubstFvars_1 CL3_Model_Env_BlockLfpMono_1
  CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2 CL3_Model_Inductives_ContN2_1
  CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4
  CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7
  CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10
  CL3_Semantics_NoBVar_1 CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2
  CL3_Model_Inductives_ContLeaf_1 CL3_Model_Inductives_ContLeaf_2 CL3_Model_Inductives_ContLeaf_3
  CL3_Model_Inductives_ContLeaf_5 CL3_Model_Inductives_ContLeaf_6 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Verify_Inductives_NestContInv_1 CL3_Verify_Inductives_NestContInv_2
  CL3_Kernel_TypeChecker_1 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Kernel_CheckerBase_1 CL3_SetTheory_Derive_LfpTuple_1
  CL3_SetTheory_Derive_LfpTuple_2 CL3_Model_Inductives_ContCtor_1 CL3_Model_Inductives_TypeStep_1
  CL3_Model_Inductives_ContWalk_1 CL3_Model_Inductives_ContWalk_2 CL3_Model_Inductives_ContWalk_3
  CL3_Model_Inductives_ContWalk_4 CL3_Model_Inductives_ContWalk_5 CL3_Model_Inductives_ContWalk_6
  CL3_Model_Inductives_ContWalk_7 CL3_Model_Inductives_ContWalk_8 CL3_Model_Inductives_ContWalk_9
  CL3_Model_Inductives_ContWalk_10 CL3_Model_Inductives_ContWalk_11 CL3_Model_Inductives_ContWalk_12
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

local
  fun cl_inst th groups = (th,groups);
  fun cl_use (rule,groups) f (goal as (asms,w)) =
    let val fv = free_varsl (w::asms)
        fun inst ((qs,n), th) =
          funpow n UNDISCH (SPECL (map (Parse.parse_in_context fv) qs) th)
        val th = List.foldl inst rule groups
        fun discharge [] = f th
          | discharge (h::hs) =
              SUBGOAL_THEN h (K (discharge hs)) >-
                (FIRST [first_assum ACCEPT_TAC, ((asm_simp_tac bool_ss []) THEN NO_TAC),
                        ((unabbrev_all_tac >> asm_simp_tac bool_ss []) THEN NO_TAC), intLib.ARITH_TAC])
    in discharge (hyp th) goal end;
  val cl_common = [([`L`],1), ([`env`,`phi`,`mp`],1), ([`D`],3),
                   ([`ctx`],1), ([`lps`],2), ([`us`],1), ([`hi`,`ds`],1),
                   ([`dsa`],2), ([`grp`],1)];
in
(* Lean: ConLeche.Model.frameIter  Model_Inductives_ContWalk.lean:1023 *)
Theorem CL_Model_frameIter:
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
                            (!(FF:num).
                               (!(c:num).
                                  c < D.k ==>
                                  (?(nP':num) (L1:(CL_ConstantVal # num) list).
                                     CL_nestContainer ctx (CL_Model_LfpDatum_member D c) = SOME (nP', L1) /\
                                     LENGTH L1 = D.nctors c /\
                                     (!(j:num).
                                        j < LENGTH L1 ==>
                                        (?(iT:CL_Name).
                                           CL_Env_findQ env (D.ctorName c j) =
                                             SOME
                                               (CL_ConstantInfo_ctorInfo (FST (EL j L1)) nP' (SND (EL j L1))
                                                  iT))))) ==>
                               (!(prog:CL_NestHole list).
                                  CL_NestCtx_hiAt ctx (LENGTH prog) = hi ==>
                                  (!(Deltah:CL_Term_Term list) (R0:(num -> 'V) -> (num -> 'V) -> bool).
                                     CL_Model_HoleRel L env (FST mp) phi ctx prog hi Deltah R0 ==>
                                     LENGTH Deltah = hi ==>
                                     (!(x:CL_Expr).
                                        MEM x ds ==> CL_Model_CtxOkP L env (FST mp) phi hi Deltah x) ==>
                                     (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
                                     (!(ctors:(CL_ConstantVal # num) list).
                                        CL_groupCtors ctx (LENGTH ds)
                                          (MAP (\(x:CL_Name # CL_Expr). FST x) grp) =
                                          SOME ctors ==>
                                        (!(Delta:CL_Term_Term list) (R:(num -> 'V) -> (num -> 'V) -> bool).
                                           CL_Model_HoleRel L env (FST mp) phi ctx
                                             (REVERSE (CL_grpNews us ds hi grp) ++ prog)
                                             (hi + LENGTH grp)
                                             Delta
                                             R ==>
                                           (!(Q:CL_ConstantVal # num -> bool).
                                              (!(x:CL_ConstantVal # num) (crest:CL_Expr).
                                                 Q x ==>
                                                 CL_nestCrest (MAP (\(x1:CL_Name # CL_Expr). FST x1) grp) us
                                                   ds
                                                   (CL_grpHoles hi grp)
                                                   (CL_Expr_instantiateLevelParams (FST x).levelParams us
                                                      (FST x).type) =
                                                   SOME crest ==>
                                                 (?(ty:CL_Expr) (u:CL_Level).
                                                    CL_inferTypeCore CL_CheckMode_verified F env FF
                                                      (hi + LENGTH grp)
                                                      crest =
                                                      CL_Except_ok ty /\
                                                    CL_ensureSortCore CL_CheckMode_verified F env FF
                                                      (hi + LENGTH grp)
                                                      ty =
                                                      CL_Except_ok u) ==>
                                                 (?(ca:CL_Term_Term).
                                                    CL_Model_Rules_Frame (hi + LENGTH grp) crest /\
                                                    CL_Model_CtxOkP L env (FST mp) phi (hi + LENGTH grp)
                                                      Delta
                                                      crest /\
                                                    CL_Verify_denote (FST mp) env phi (hi + LENGTH grp)
                                                      crest =
                                                      SOME ca /\
                                                    CL_Model_Rules_GradedTy L Delta ca)) ==>
                                              (!(x:CL_ConstantVal # num). MEM x ctors ==> Q x) ==>
                                              (!(x:CL_ConstantVal # num).
                                                 MEM x ctors ==>
                                                 CL_Model_CtorWalked L env (FST mp) phi ctx
                                                   (hi + LENGTH grp)
                                                   us
                                                   ds
                                                   (MAP (\(x1:CL_Name # CL_Expr). FST x1) grp)
                                                   (CL_grpHoles hi grp)
                                                   R
                                                   x))) ==>
                                        (!(rho:num -> 'V) (rho':num -> 'V).
                                           R0 rho rho' ==>
                                           CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho ==>
                                           CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho' ==>
                                           (!(c:num).
                                              CL_Model_InGrp D grp c ==>
                                              CL_SetTheory_FamLe L
                                                (CL_Model_LfpDatum_idx L D (CL_Level_substFn phi lps us)
                                                   (CL_Model_keyFrame L dsa hi rho)
                                                   c)
                                                (CL_Model_LfpDatum_carrier L D (CL_Level_substFn phi lps us)
                                                   (CL_Model_keyFrame L dsa hi rho)
                                                   c)
                                                (CL_Model_LfpDatum_carrier L D (CL_Level_substFn phi lps us)
                                                   (CL_Model_keyFrame L dsa hi rho')
                                                   c))) /\
                                        (!(rho:num -> 'V) (rho':num -> 'V).
                                           R0 rho rho' ==>
                                           CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho ==>
                                           CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho' ==>
                                           (!(g:num).
                                              CL_Model_InGrp D grp g ==>
                                              (!(t:'V) (j:num) (fs:'V list).
                                                 CL_Model_LfpDatum_HFits L D (CL_Level_substFn phi lps us)
                                                   (CL_Model_keyFrame L dsa hi rho)
                                                   (CL_Model_grpTuple L D (CL_Level_substFn phi lps us) grp
                                                      (CL_Model_keyFrame L dsa hi rho)
                                                      (CL_Model_keyFrame L dsa hi rho'))
                                                   t
                                                   g
                                                   j
                                                   fs ==>
                                                 CL_Model_LfpDatum_HFits L D (CL_Level_substFn phi lps us)
                                                   (CL_Model_keyFrame L dsa hi rho')
                                                   (CL_Model_LfpDatum_carrier L D
                                                      (CL_Level_substFn phi lps us)
                                                      (CL_Model_keyFrame L dsa hi rho'))
                                                   t
                                                   g
                                                   j
                                                   fs)))))))))))))))
Proof
  rpt (FIRST [gen_tac, disch_tac]) >>
  cl_use (cl_inst CL_Model_frameRel_holeRel
    (cl_common @ [([],1), ([`Deltah`],3), ([`prog`],1), ([`R0`],1)])) assume_tac >>
  cl_use (cl_inst CL_Model_grpCtors_found
    [([`env`,`D`,`ctx`,`us`,`hi`,`ds`,`grp`],2), ([`ctors`],1)]) assume_tac >>
  qpat_x_assum `!Delta R. _` (qspecl_then
    [`REVERSE (CL_Model_grpTys L env (FST mp) phi hi grp) ++ Deltah`,
     `CL_Model_frameRel L R0 D (CL_Level_substFn phi lps us) grp dsa hi`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then
    `\x. ?c j iT. CL_Model_InGrp D grp c /\ j < D.nctors c /\
          CL_Env_findQ env (D.ctorName c j) =
            SOME (CL_ConstantInfo_ctorInfo (FST x) (LENGTH ds) (SND x) iT)`
    mp_tac) >>
  BETA_TAC >>
  impl_tac >-
   (rpt strip_tac >>
    `CL_Model_EnvModel L env (FST mp)` by fs[] >>
    `c < D.k` by fs[CL_Model_InGrp_def] >>
    `MEM (CL_ConstantInfo_ctorInfo (FST x) (LENGTH ds) (SND x) iT) env.consts`
      by (irule CL_Env_findQ_mem >> first_assum (irule_at Any)) >>
    `CL_ConstWF env (CL_ConstantInfo_ctorInfo (FST x) (LENGTH ds) (SND x) iT)` by
      fs[CL_Model_EnvModel_def, CL_EnvWF_def] >>
    `~CL_Expr_hasFvar (CL_Expr_instantiateLevelParams (FST x).levelParams us (FST x).type) /\
       CL_Expr_looseBVarsBounded 0
         (CL_Expr_instantiateLevelParams (FST x).levelParams us (FST x).type)` by
      fs[CL_ConstWF_def, CL_ConstantInfo_toConstantVal_def,
         CL_Expr_hasFvar_instantiateLevelParams, CL_Expr_looseBVarsBounded_instantiateLevelParams] >>
    cl_use (cl_inst CL_Model_crest_frame
      (cl_common @ [([],1), ([`Deltah`],3),
        ([`CL_Expr_instantiateLevelParams (FST x).levelParams us (FST x).type`,`crest`],3)]))
      strip_assume_tac >>
    cl_use (cl_inst CL_Model_crest_read
      (cl_common @ [([`c`,`j`],2), ([`FST x`,`SND x`,`iT`],1)])) strip_assume_tac >>
    `crest' = crest` by metis_tac[SOME_11] >>
    qpat_x_assum `crest' = crest` SUBST_ALL_TAC >>
    qmatch_asmsub_abbrev_tac `CL_Verify_denote (FST mp) env phi (hi + LENGTH grp) crest = SOME ca` >>
    qexists_tac `ca` >> asm_simp_tac bool_ss [] >>
    cl_use (cl_inst CL_Model_CtxOkP_toCtxOk
      [([`L`],1), ([`env`,`FST mp`],1),
       ([`phi`,`hi + LENGTH grp`,`REVERSE (CL_Model_grpTys L env (FST mp) phi hi grp) ++ Deltah`,`crest`],1)])
       assume_tac >>
    cl_use (cl_inst CL_Model_gradedTy_of_sort
      [([`L`],1), ([`env`,`FST mp`],1), ([`phi`],1),
       ([`FF`,`hi + LENGTH grp`,`crest`,`ty`,`u`],3),
       ([`REVERSE (CL_Model_grpTys L env (FST mp) phi hi grp) ++ Deltah`,`ca`],2)]) ACCEPT_TAC) >>
  impl_tac >- (rpt strip_tac >>
    qpat_x_assum `!x. MEM x ctors ==> ?c j. _` (drule_then strip_assume_tac) >>
    map_every qexists_tac [`c`,`j`,`iT`] >> asm_simp_tac bool_ss []) >>
  disch_tac >>
  cl_use (cl_inst CL_Model_EnvModelM_lfpClause_of_mem
    [([`L`],1), ([`env`,`mp`],1), ([`D`],1)]) assume_tac >>
  `D.k <= D.N` by
    (qpat_x_assum `CL_Model_LfpClause L (FST mp) D`
      (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [CL_Model_LfpClause_def])) >>
  CONV_TAC (REWR_CONV CONJ_COMM) >> conj_asm1_tac >-
   (rpt (FIRST [gen_tac, disch_tac]) >>
    `g < D.k` by fs[CL_Model_InGrp_def] >>
    `j < D.nctors g` by fs[CL_Model_LfpDatum_HFits_def] >>
    cl_use (cl_inst CL_Model_grpCtor_found
      [([`env`,`D`,`ctx`,`ds`,`grp`],1), ([`ctors`],1), ([`g`,`j`],2)])
      strip_assume_tac >>
    qpat_x_assum `!x. MEM x ctors ==> CL_Model_CtorWalked _ _ _ _ _ _ _ _ _ _ _ x`
      (qspec_then `x` mp_tac) >> impl_tac >- first_assum ACCEPT_TAC >>
    PURE_REWRITE_TAC [CL_Model_CtorWalked_def] >> strip_tac >>
    cl_use (cl_inst CL_Model_crest_read
      (cl_common @ [([`g`,`j`],2), ([`FST x`,`SND x`,`iT`],1)])) strip_assume_tac >>
    `crest' = crest` by metis_tac[SOME_11] >>
    qpat_x_assum `crest' = crest` SUBST_ALL_TAC >>
    cl_use (cl_inst CL_Model_grpS_read
      (cl_common @ [([`LENGTH ds + g`],1)])) strip_assume_tac
    >>
    `!c. MEM c (MAP (\x. FST x) grp) <=> MEM c D.names` by fs[CL_Model_GrpWf_def] >>
    cl_use (cl_inst CL_Model_grpHoles_member
      [([`D`,`grp`,`hi`],2), ([`g`],1)]) strip_assume_tac
    >>
    `~(LENGTH ds + g < LENGTH ds) /\
     LENGTH ds + g - LENGTH ds = g /\
     D.k - 1 - g < LENGTH ds + D.k /\
     LENGTH ds + D.k - 1 - (D.k - 1 - g) = LENGTH ds + g`
      by intLib.ARITH_TAC >>
    `CL_Model_grpX L env (FST mp) phi D hi grp ds (hi + LENGTH grp) (LENGTH ds + g) =
       CL_Term_Term_bvar (hi + LENGTH grp - 1 - (hi + i))`
      by (qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Model_grpS _ _ _ _ _) = _` mp_tac >>
          asm_simp_tac (srw_ss()) [CL_Model_grpS_def, CL_Verify_denote_fvar]) >>
    qabbrev_tac `psi = CL_Level_substFn phi lps us` >>
    qabbrev_tac `tau = CL_Model_substTau (LENGTH ds + D.k) (hi + LENGTH grp)
                        (CL_Model_grpX L env (FST mp) phi D hi grp ds (hi + LENGTH grp))` >>
    `CL_Term_Term_liftN (SND x) (tau (D.k - 1 - g)) 0 =
       CL_Term_Term_bvar (hi + LENGTH grp - 1 - (hi + i) + SND x)` by
      asm_simp_tac (srw_ss()) [Abbr`tau`, CL_Model_substTau_def, CL_Term_Term_liftN_def] >>
    `CL_Semantics_Sat L Deltah rho /\ CL_Semantics_Sat L Deltah rho' /\
     CL_Semantics_AgreeOff (CL_Model_holeP hi ctx.nP hi) rho rho'` by
      (qpat_x_assum `CL_Model_HoleRel _ _ _ _ _ prog _ _ _` mp_tac >>
       simp[CL_Model_HoleRel_def, CL_Semantics_FrameRel_AgreesOff_def] >> metis_tac[]) >>
    `CL_Semantics_Sat L (REVERSE (D.params psi)) (CL_Model_keyFrame L dsa hi rho) /\
     CL_Semantics_Sat L (REVERSE (D.params psi)) (CL_Model_keyFrame L dsa hi rho')` by
      fs[CL_Model_KeyFit_def, CL_Model_LfpDatum_FrFit_def] >>
    qabbrev_tac `XS = CL_Model_grpTuple L D psi grp (CL_Model_keyFrame L dsa hi rho)
                       (CL_Model_keyFrame L dsa hi rho')` >>
    qabbrev_tac `XL = CL_Model_LfpDatum_carrier L D psi (CL_Model_keyFrame L dsa hi rho')` >>
    qabbrev_tac `sigmaS = CL_Semantics_consList (CL_Model_grpVals L D psi grp
                       (CL_Model_keyFrame L dsa hi rho) XS) rho` >>
    qabbrev_tac `sigmaL = CL_Semantics_consList (CL_Model_grpVals L D psi grp
                       (CL_Model_keyFrame L dsa hi rho') XL) rho'` >>
    `CL_Model_frameRel L R0 D psi grp dsa hi sigmaS sigmaL` by
      (simp[CL_Model_frameRel_def] >> qexistsl_tac [`rho`,`rho'`] >>
       asm_simp_tac bool_ss [Abbr`sigmaS`, Abbr`sigmaL`, Abbr`XS`, Abbr`XL`]) >>
    `CL_Semantics_substE L tau 0 sigmaS =
       CL_Model_LfpDatum_frame L D psi (CL_Model_keyFrame L dsa hi rho) XS` by
      (simp[Abbr`tau`, Abbr`sigmaS`, Abbr`psi`] >>
       cl_use (cl_inst CL_Model_substE_grp (cl_common @ [([`XS`,`rho`],0)])) ACCEPT_TAC) >>
    `CL_Semantics_substE L tau 0 sigmaL =
       CL_Model_LfpDatum_frame L D psi (CL_Model_keyFrame L dsa hi rho') XL` by
      (simp[Abbr`tau`, Abbr`sigmaL`, Abbr`psi`] >>
       cl_use (cl_inst CL_Model_substE_grp (cl_common @ [([`XL`,`rho'`],0)])) ACCEPT_TAC) >>
    `CL_SetTheory_InTupleSpace L (D.w psi) D.N
        (CL_Model_LfpDatum_idx L D psi (CL_Model_keyFrame L dsa hi rho)) XS` by
      (simp[Abbr`XS`, Abbr`psi`] >>
       cl_use (cl_inst CL_Model_grpTuple_mem
        ([([`L`],1), ([`env`,`phi`,`mp`],1), ([`D`],3), ([`ctx`],1), ([`lps`],1),
          ([`us`,`hi`,`ds`],1), ([`dsa`],2), ([`grp`],2), ([`Deltah`],3), ([`rho`,`rho'`],5)]))
        ACCEPT_TAC) >>
    `CL_SetTheory_InTupleSpace L (D.w psi) D.N
        (CL_Model_LfpDatum_idx L D psi (CL_Model_keyFrame L dsa hi rho')) XL` by
      (simp[Abbr`XL`, CL_Model_LfpDatum_carrier_def] >>
       asm_simp_tac bool_ss [CL_SetTheory_lfpTuple_mem]) >>
    cl_use (cl_inst CL_Model_frameVals_sat
      [([`L`],1), ([`env`,`mp`],1), ([`D`],1),
       ([`psi`,`CL_Model_keyFrame L dsa hi rho`],1), ([`XS`],1)]) assume_tac >>
    cl_use (cl_inst CL_Model_frameVals_sat
      [([`L`],1), ([`env`,`mp`],1), ([`D`],1),
       ([`psi`,`CL_Model_keyFrame L dsa hi rho'`],1), ([`XL`],1)]) assume_tac >>
    `ca = CL_Semantics_mkPisAV (CL_Term_Term_substTele tau 0 ab)
       (CL_Term_Term_substAV tau
         (CL_Term_Term_mkAppN (CL_Term_Term_bvar (SND x + (D.k - 1 - g)))
           (D.resIdx psi g j)) (LENGTH ab))` by
      (unabbrev_all_tac >> metis_tac[SOME_11]) >>
    qpat_x_assum `ca = CL_Semantics_mkPisAV _ _` SUBST_ALL_TAC >>
    cl_use (cl_inst CL_Model_ctor_transfer
      [([`L`],1), ([`env`,`FST mp`],1),
       ([`phi`,`D`,`psi`,`g`,`j`,`SND x`,`ctx`,`hi + LENGTH grp`,`cur`,`ab`,
         `REVERSE (D.params psi ++ CL_Model_LfpDatum_holeTys D psi)`],2),
       ([`tau`,`hi + LENGTH grp - 1 - (hi + i) + SND x`],1),
       ([`CL_Model_frameRel L R0 D psi grp dsa hi`],3),
       ([`sigmaS`,`sigmaL`,`CL_Model_keyFrame L dsa hi rho`,`CL_Model_keyFrame L dsa hi rho'`,
         `XS`,`XL`],5), ([`t`,`fs`],1)]) ACCEPT_TAC) >>
  rpt (FIRST [gen_tac, disch_tac]) >>
  `c < D.N` by (fs[CL_Model_InGrp_def] >> intLib.ARITH_TAC) >>
  `CL_Semantics_Sat L Deltah rho /\ CL_Semantics_Sat L Deltah rho' /\
   CL_Semantics_AgreeOff (CL_Model_holeP hi ctx.nP hi) rho rho'` by
    (qpat_x_assum `CL_Model_HoleRel _ _ _ _ _ prog _ _ _` mp_tac >>
     simp[CL_Model_HoleRel_def, CL_Semantics_FrameRel_AgreesOff_def] >> metis_tac[]) >>
  `CL_Semantics_Sat L (REVERSE (D.params (CL_Level_substFn phi lps us)))
      (CL_Model_keyFrame L dsa hi rho) /\
   CL_Semantics_Sat L (REVERSE (D.params (CL_Level_substFn phi lps us)))
      (CL_Model_keyFrame L dsa hi rho')` by fs[CL_Model_KeyFit_def, CL_Model_LfpDatum_FrFit_def] >>
  cl_use (cl_inst CL_Model_LfpClause_carrier_le_on_group'
    [([`L`],1), ([`FST mp`,`D`],1),
     ([`CL_Level_substFn phi lps us`,`CL_Model_keyFrame L dsa hi rho`,
       `CL_Model_keyFrame L dsa hi rho'`],2), ([`CL_Model_InGrp D grp`],0)])
    mp_tac >>
  impl_tac >-
    (rpt (FIRST [gen_tac, disch_tac]) >>
     cl_use (cl_inst CL_Model_grp_idx_eq
      [([`L`],1), ([`env`,`phi`,`mp`],1), ([`D`],3), ([`ctx`],1), ([`lps`],1),
       ([`us`,`hi`,`ds`],1), ([`dsa`],2), ([`grp`],2), ([`Deltah`],3),
       ([`g`],1), ([`rho`,`rho'`],5)]) ACCEPT_TAC) >>
  impl_tac >-
    (PURE_REWRITE_TAC [GSYM CL_Model_grpTuple_def, ETA_THM] >>
     rpt (FIRST [gen_tac, disch_tac]) >>
     qpat_x_assum `!rho rho'. R0 rho rho' ==> _`
       (qspecl_then [`rho`,`rho'`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `g` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspecl_then [`t`,`j`,`fs`] mp_tac) >>
     asm_simp_tac bool_ss []) >>
  disch_then (qspec_then `c` mp_tac) >> asm_simp_tac bool_ss []
QED
end
