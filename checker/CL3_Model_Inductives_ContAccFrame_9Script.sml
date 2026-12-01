Theory CL3_Model_Inductives_ContAccFrame_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Name
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Model_Env_EnvModel CLT_Semantics_Interp CLT_Semantics_Sat CLT_Semantics_Tower_TowerKit CLT_SetTheory_Core
  CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Shift CLT_Model_Rules_Inputs
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Derive_Tg CLT_Verify_Denote_Lemmas
  CLT_Verify_InferLeaves CLT_Verify_Level CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Verify_Inductives_NestedRead CLT3_Kernel_Env CL_Verify_InstLevels_1 CL_Verify_EnvWF_1
  CLT_Model_Rules_Motive CLT_Verify_EnvWF CL3_Kernel_Inductives_Positivity_1 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_ContN2_1
  CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4
  CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7
  CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10
  CL3_Model_Inductives_ContWalk_1 CL3_Model_Inductives_ContWalk_2 CL3_Model_Inductives_ContWalk_3
  CL3_Model_Inductives_ContWalk_4 CL3_Model_Inductives_ContWalk_5 CL3_Model_Inductives_ContWalk_6
  CL3_Model_Inductives_ContWalk_7 CL3_Model_Inductives_ContWalk_8 CL3_Model_Inductives_ContWalk_9
  CL3_Model_Inductives_ContWalk_10 CL3_Model_Inductives_ContWalk_11 CL3_Model_Inductives_ContWalk_12
  CL3_Model_Inductives_ContWalk_13 CL3_Model_Inductives_ContWalk_14 CL3_Model_Inductives_NestPosAcc_1
  CL3_Model_Inductives_NestPosAcc_2 CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2
  CL3_Model_Inductives_NestPosMono_3 CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Semantics_Inductives_HoleAcc_1
  CL3_Semantics_Inductives_HoleAcc_2 CL3_Semantics_Inductives_HoleAcc_3 CL3_Semantics_Inductives_HoleMono_1
  CL3_Semantics_Inductives_HoleMono_2 CL3_Semantics_Inductives_TeleAcc_1 CL3_Semantics_Inductives_TeleAcc_2
  CL3_Semantics_Inductives_TeleAcc_3 CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2 CL3_Semantics_Tower_FixTower_3
  CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5 CL3_Semantics_Tower_FixTower_6
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_9
  CL3_Semantics_Tower_FixTower_10 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_SetModel_Access_1 CL3_SetModel_Access_2 CL3_SetModel_Access_3 CL3_SetModel_Access_4 CL3_SetModel_Access_5
  CL3_SetModel_Access_6 CL3_SetModel_Access_7 CL3_SetModel_Access_8 CL3_SetModel_Access_9 CL3_Model_CtxOkP_1
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_ContAccRel_1 CL3_Model_Inductives_ContAccRel_2 CL3_Model_Inductives_ContAccRel_3
  CL3_Model_Inductives_ContAccRel_4 CL3_Model_Inductives_ContAccRel_5 CL3_Model_Inductives_ContAccRel_6
  CL3_Model_Inductives_ContAccRel_7 CL3_Model_Inductives_ContAccRel_8 CL3_Model_Inductives_ContLeaf_1
  CL3_Model_Inductives_ContLeaf_2 CL3_Model_Inductives_ContLeaf_3 CL3_Model_Inductives_ContLeaf_4
  CL3_Model_Inductives_ContLeaf_5 CL3_Model_Inductives_ContLeaf_6 CL3_Semantics_NoBVar_1
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Model_Reading_SubstFvars_1 CL3_Kernel_TypeChecker_1 CL3_Model_Inductives_TypeStep_1
  CL3_Model_Inductives_ContAccFrame_1 CL3_Model_Inductives_ContAccFrame_2 CL3_Model_Inductives_ContAccFrame_3
  CL3_Model_Inductives_ContAccFrame_4 CL3_Model_Inductives_ContAccFrame_5 CL3_Model_Inductives_ContAccFrame_6
  CL3_Model_Inductives_ContAccFrame_7 CL3_Model_Inductives_ContAccFrame_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Instantiate the section binders and discharge available premises in order. *)
fun frameIter_step th args k (asl, w) =
  let
    fun apply [] th =
        if boolSyntax.is_imp (concl th) then
          (case Lib.total discharge th of SOME th' => apply [] th' | NONE => th)
        else th
      | apply (q::qs) th =
        if boolSyntax.is_forall (concl th) then apply qs (BETA_RULE (ISPEC (Parse.parse_in_context (free_varsl (w::asl)) q) th))
        else apply (q::qs) (discharge th handle e =>
          (print ("missing premise: " ^ term_to_string (fst (boolSyntax.dest_imp (concl th))) ^ "\n"); raise e))
    and discharge th =
      let val (p, _) = boolSyntax.dest_imp (concl th)
          val h = TAC_PROOF ((asl,p), first_assum ACCEPT_TAC ORELSE (rpt conj_tac >> first_assum ACCEPT_TAC))
      in MP th h end
    val result = apply args th
  in k result (asl,w) handle e =>
    (print ("derived: " ^ term_to_string (concl result) ^ "\n");
     print ("expected goal: " ^ term_to_string w ^ "\n"); raise e)
  end;

fun frameIter_check msg tac g = tac g handle e => (print (msg ^ "\n"); raise e);

Theorem frameIter_fit_fun:
  CL_Model_fitRel L R0 D psi dsa hi =
  (\rho rho'. R0 rho rho' /\ CL_Model_KeyFit L D psi dsa hi rho /\
     CL_Model_KeyFit L D psi dsa hi rho')
Proof
  simp [FUN_EQ_THM, CL_Model_fitRel_def]
QED

(* Lean: ConLeche.Model.frameIterAcc  Model_Inductives_ContAccFrame.lean:932 *)
Theorem CL_Model_frameIterAcc:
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
                            (!(w:num).
                               CL_Level_eval phi ctx.sort = w ==>
                               (!(FF:num).
                                  (!(c:num).
                                     c < D.k ==>
                                     (?(nPp:num) (LL:(CL_ConstantVal # num) list).
                                        CL_nestContainer ctx (CL_Model_LfpDatum_member D c) = SOME (nPp, LL) /\
                                        LENGTH LL = D.nctors c /\
                                        (!(j:num).
                                           j < LENGTH LL ==>
                                           (?(iT:CL_Name).
                                              CL_Env_findQ env (D.ctorName c j) =
                                                SOME (CL_ConstantInfo_ctorInfo (FST (EL j LL)) nPp (SND (EL j LL)) iT))))) ==>
                                  (!(prog:CL_NestHole list).
                                     CL_NestCtx_hiAt ctx (LENGTH prog) = hi ==>
                                     (!(Deltah:CL_Term_Term list) (R0:(num -> 'V) -> (num -> 'V) -> bool).
                                        CL_Model_HoleRelA L env (FST mp) phi w ctx prog hi Deltah R0 ==>
                                        LENGTH Deltah = hi ==>
                                        (!(x:CL_Expr). MEM x ds ==> CL_Model_CtxOkP L env (FST mp) phi hi Deltah x) ==>
                                        (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
                                        (!(ctors:(CL_ConstantVal # num) list).
                                           CL_groupCtors ctx (LENGTH ds) (MAP (\(x:CL_Name # CL_Expr). FST x) grp) =
                                             SOME ctors ==>
                                           (!(Delta:CL_Term_Term list) (R:(num -> 'V) -> (num -> 'V) -> bool).
                                              CL_Model_HoleRelA L env (FST mp) phi w ctx
                                                (REVERSE (CL_grpNews us ds hi grp) ++ prog)
                                                (hi + LENGTH grp) Delta R ==>
                                              (!(Q:CL_ConstantVal # num -> bool).
                                                 (!(x:CL_ConstantVal # num) (crest:CL_Expr).
                                                    Q x ==>
                                                    CL_nestCrest (MAP (\(x:CL_Name # CL_Expr). FST x) grp) us ds
                                                      (CL_grpHoles hi grp)
                                                      (CL_Expr_instantiateLevelParams (FST x).levelParams us
                                                         (FST x).type) = SOME crest ==>
                                                    (?(ty:CL_Expr) (u:CL_Level).
                                                       CL_inferTypeCore CL_CheckMode_verified F env FF
                                                         (hi + LENGTH grp) crest = CL_Except_ok ty /\
                                                       CL_ensureSortCore CL_CheckMode_verified F env FF
                                                         (hi + LENGTH grp) ty = CL_Except_ok u) ==>
                                                    (?(ca:CL_Term_Term).
                                                       CL_Model_Rules_Frame (hi + LENGTH grp) crest /\
                                                       CL_Model_CtxOkP L env (FST mp) phi (hi + LENGTH grp) Delta
                                                         crest /\
                                                       CL_Verify_denote (FST mp) env phi (hi + LENGTH grp) crest =
                                                         SOME ca /\
                                                       CL_Model_Rules_GradedTy L Delta ca)) ==>
                                                 (!(x:CL_ConstantVal # num). MEM x ctors ==> Q x) ==>
                                                 (!(x:CL_ConstantVal # num).
                                                    MEM x ctors ==>
                                                    CL_Model_CtorWalkedA L env (FST mp) phi w ctx
                                                      (REVERSE (CL_grpNews us ds hi grp) ++ prog)
                                                      (hi + LENGTH grp) us ds
                                                      (MAP (\(x:CL_Name # CL_Expr). FST x) grp)
                                                      (CL_grpHoles hi grp) Delta R x))) ==>
                                           CL_Model_FrameAccOut L w ctx prog hi
                                             (CL_Model_fitRel L R0 D (CL_Level_substFn phi lps us) dsa hi)
                                             D (CL_Level_substFn phi lps us) dsa (CL_Model_InGrp D grp))))))))))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum ‘CL_Model_EnvModel _ _ _ /\ _’
    (fn th => ASSUME_TAC th >> ASSUME_TAC (CONJUNCT1 th)) >>
  ‘CL_Model_HoleRelA L env (FST mp) phi w ctx prog hi Deltah
     (CL_Model_fitRel L R0 D (CL_Level_substFn phi lps us) dsa hi)’ by
    (ONCE_REWRITE_TAC [frameIter_fit_fun] >>
     frameIter_step CL_Model_HoleRelA_restrict
       [‘L’,‘env’,‘FST mp’,‘phi’,‘w’,‘ctx’,‘prog’,‘hi’,‘Deltah’,‘R0’,
        ‘CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi’] ACCEPT_TAC) >>
  ‘!rho rho'. CL_Model_fitRel L R0 D (CL_Level_substFn phi lps us) dsa hi rho rho' ==>
      CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho /\
      CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho'’ by
    simp [CL_Model_fitRel_def] >>
  ‘!rho rho'. CL_Model_fitRel L R0 D (CL_Level_substFn phi lps us) dsa hi rho rho' ==>
      D.w (CL_Level_substFn phi lps us) = w’ by
    (rpt gen_tac >> REWRITE_TAC [CL_Model_fitRel_def] >> strip_tac >>
     ‘CL_Semantics_Sat L Deltah rho’ by
       (frameIter_check "sat" (
        qpat_x_assum ‘CL_Model_HoleRelA _ _ _ _ _ _ _ _ _ R0’
          (fn th => ASSUME_TAC (CONJUNCT1 (REWRITE_RULE [CL_Model_HoleRelA_def] th))) >>
        qpat_x_assum ‘!r r'. R0 r r' ==> CL_Semantics_Sat _ _ r /\ CL_Semantics_Sat _ _ r'’
          (qspecl_then [‘rho’,‘rho'’] mp_tac) >> simp [])) >>
     frameIter_step CL_Model_grp_sort
       ([‘L’,‘env’,‘phi’,‘mp’,‘D’,‘ctx’,‘lps’] @
        [‘us’,‘hi’,‘ds’,‘dsa’,‘grp’,‘Deltah’,‘rho’])
       (fn th => REWRITE_TAC [th] >> first_assum ACCEPT_TAC)) >>
  frameIter_step CL_Model_grp_arity
    [‘L’,‘env’,‘mp’,‘D’,‘ctx’,‘hi’,‘us’,‘ds’,‘grp’,‘CL_Level_substFn phi lps us’] ASSUME_TAC >>
  frameIter_step CL_Model_frameRelA_holeRelA
    ([‘L’,‘env’,‘phi’,‘mp’,‘D’,‘ctx’,‘lps’,‘us’,‘hi’,‘ds’,‘dsa’,‘grp’,‘w’,‘prog’,‘Deltah’] @
     [‘CL_Model_fitRel L R0 D (CL_Level_substFn phi lps us) dsa hi’]) ASSUME_TAC >>
  frameIter_step CL_Model_grpCtors_found
    [‘env’,‘D’,‘ctx’,‘us’,‘hi’,‘ds’,‘grp’,‘ctors’] ASSUME_TAC >>
  qpat_x_assum ‘!Delta R. CL_Model_HoleRelA _ _ _ _ _ _ _ _ Delta R ==> _’
    (fn th => frameIter_step th
      [‘REVERSE (CL_Model_grpTys L env (FST mp) phi hi grp) ++ Deltah’,
       ‘CL_Model_frameRelA L (CL_Model_fitRel L R0 D (CL_Level_substFn phi lps us) dsa hi)
          D (CL_Level_substFn phi lps us) grp dsa hi’,
       ‘\x:CL_ConstantVal # num. ?c j. CL_Model_InGrp D grp c /\ j < D.nctors c /\
          ?iT. CL_Env_findQ env (D.ctorName c j) =
            SOME (CL_ConstantInfo_ctorInfo (FST x) (LENGTH ds) (SND x) iT)’]
      mp_tac) >>
  impl_tac >-
    (rpt gen_tac >> BETA_TAC >> rpt strip_tac >>
     rename1 ‘CL_Env_findQ env (D.ctorName c j) =
       SOME (CL_ConstantInfo_ctorInfo (FST x) (LENGTH ds) (SND x) iT)’ >>
     ‘~CL_Expr_hasFvar (FST x).type /\ CL_Expr_looseBVarsBounded 0 (FST x).type’ by
       (frameIter_check "ctor scope" (
        drule_then ASSUME_TAC CL_Env_findQ_mem >>
        qpat_x_assum ‘CL_Model_EnvModel _ _ _’
          (fn h => ASSUME_TAC (CONJUNCT1
             (REWRITE_RULE [CL_EnvWF_def]
               (CONJUNCT1 (REWRITE_RULE [CL_Model_EnvModel_def] h))))) >>
        qpat_x_assum ‘!ci. MEM ci env.consts ==> CL_ConstWF env ci’
          (fn th => frameIter_step th
             [‘CL_ConstantInfo_ctorInfo (FST x) (LENGTH ds) (SND x) iT’] ASSUME_TAC) >>
        fs [CL_ConstWF_def, CL_ConstantInfo_toConstantVal_def])) >>
     ‘~CL_Expr_hasFvar (CL_Expr_instantiateLevelParams (FST x).levelParams us (FST x).type)’ by
       simp [CL_Expr_hasFvar_instantiateLevelParams] >>
     ‘CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiateLevelParams (FST x).levelParams us (FST x).type)’ by
       simp [CL_Expr_looseBVarsBounded_instantiateLevelParams] >>
     frameIter_step CL_Model_crest_frame
       [‘L’,‘env’,‘phi’,‘mp’,‘D’,‘ctx’,‘lps’,‘us’,‘hi’,‘ds’,‘dsa’,‘grp’,‘Deltah’,
        ‘CL_Expr_instantiateLevelParams (FST x).levelParams us (FST x).type’,‘crest’]
       strip_assume_tac >>
     ‘c < D.k’ by fs [CL_Model_InGrp_def] >>
     frameIter_step CL_Model_crest_read
       [‘L’,‘env’,‘phi’,‘mp’,‘D’,‘ctx’,‘lps’,‘us’,‘hi’,‘ds’,‘dsa’,‘grp’,‘c’,‘j’,‘FST x’,‘SND x’,‘iT’]
       strip_assume_tac >>
     qpat_x_assum ‘CL_nestCrest _ _ _ _ _ = SOME crest’
       (fn h => qpat_x_assum ‘CL_nestCrest _ _ _ _ _ = SOME _’
         (fn h' => SUBST_ALL_TAC (GSYM (SIMP_RULE (srw_ss()) [h] h')))) >>
     qmatch_asmsub_abbrev_tac ‘CL_Verify_denote _ _ _ _ crest = SOME ca’ >>
     qexists_tac ‘ca’ >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >- first_assum ACCEPT_TAC >>
     frameIter_step CL_Model_CtxOkP_toCtxOk
       [‘L’,‘env’,‘FST mp’,‘phi’,‘hi + LENGTH grp’,
        ‘REVERSE (CL_Model_grpTys L env (FST mp) phi hi grp) ++ Deltah’,‘crest’] ASSUME_TAC >>
     frameIter_step CL_Model_gradedTy_of_sort
       [‘L’,‘env’,‘FST mp’,‘phi’,‘FF’,‘hi + LENGTH grp’,‘crest’,‘ty’,‘u’,
        ‘REVERSE (CL_Model_grpTys L env (FST mp) phi hi grp) ++ Deltah’,‘ca’] ACCEPT_TAC) >>
  impl_tac >- (BETA_TAC >> first_assum ACCEPT_TAC) >>
  disch_tac >>
  frameIter_step CL_Model_frameAccOut_of
    [‘L’,‘env’,‘phi’,‘mp’,‘D’,‘ctx’,‘lps’,‘us’,‘hi’,‘ds’,‘dsa’,‘grp’,‘w’,‘prog’,‘Deltah’,
     ‘CL_Model_fitRel L R0 D (CL_Level_substFn phi lps us) dsa hi’] MATCH_MP_TAC >>
  rpt (gen_tac ORELSE disch_tac) >>
  frameIter_step CL_Model_grpCtor_found
    [‘env’,‘D’,‘ctx’,‘ds’,‘grp’,‘ctors’,‘g’,‘j’] strip_assume_tac >>
  qpat_x_assum ‘!x. MEM x ctors ==> CL_Model_CtorWalkedA _ _ _ _ _ _ _ _ _ _ _ _ _ _ x’
    (fn th => frameIter_step th [‘x’] ASSUME_TAC) >>
  PairCases_on ‘x’ >>
  RULE_ASSUM_TAC (REWRITE_RULE [pairTheory.FST, pairTheory.SND]) >>
  frameIter_step CL_Model_frameCtor_acc
    [‘L’,‘env’,‘phi’,‘mp’,‘D’,‘ctx’,‘lps’,‘us’,‘hi’,‘ds’,‘dsa’,‘grp’,‘w’,‘prog’,‘Deltah’,
     ‘CL_Model_fitRel L R0 D (CL_Level_substFn phi lps us) dsa hi’,‘g’,‘j’,‘x0’,‘x1’,‘iT’] ACCEPT_TAC
QED
