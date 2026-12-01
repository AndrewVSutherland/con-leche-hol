Theory CL3_Model_Inductives_ContAccFrame_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Model_Rules_Inputs CLT_Term_Syntax CLT_Kernel_Expr
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Name CLT_Semantics_Interp CL_Verify_Denote_1 CLT3_Kernel_Env
  CLT_SetTheory_Derive_LfpTuple CLT_SetTheory_Core CLT_Kernel_ExprOps CLT_Semantics_Tower_TowerKit
  CLT_Rules_Rel CLT_Kernel_Level CLT_Term_Subst CLT_Semantics_Sat CLT_Model_Env_EnvModel CLT_Verify_Level
  CLT_Verify_Shift CLT_Kernel_CoreDefs CLT_Verify_Denote_Lemmas CLT_Verify_Denote CLT_SetTheory_Derive_Tg
  CLT_Verify_InferLeaves CL3_Model_Inductives_NestPosAcc_1 CL3_Model_Inductives_NestPosAcc_2
  CL3_Semantics_Inductives_HoleAcc_1 CL3_Semantics_Inductives_HoleAcc_2 CL3_Semantics_Inductives_HoleAcc_3
  CL3_Model_Inductives_ContWalk_1 CL3_Model_Inductives_ContWalk_2 CL3_Model_Inductives_ContWalk_3
  CL3_Model_Inductives_ContWalk_4 CL3_Model_Inductives_ContWalk_5 CL3_Model_Inductives_ContWalk_6
  CL3_Model_Inductives_ContWalk_7 CL3_Model_Inductives_ContWalk_8 CL3_Model_Inductives_ContWalk_9
  CL3_Model_Inductives_ContWalk_10 CL3_Model_Inductives_ContWalk_11 CL3_Model_Inductives_ContWalk_12
  CL3_Model_Inductives_ContWalk_13 CL3_Model_Inductives_ContWalk_14 CL3_Model_Inductives_NestPosMono_1
  CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3 CL3_Kernel_Inductives_Positivity_1
  CL3_Model_CtxOkP_1 CL3_Model_Inductives_ContAccRel_1 CL3_Model_Inductives_ContAccRel_2
  CL3_Model_Inductives_ContAccRel_3 CL3_Model_Inductives_ContAccRel_4 CL3_Model_Inductives_ContAccRel_5
  CL3_Model_Inductives_ContAccRel_6 CL3_Model_Inductives_ContAccRel_7 CL3_Model_Inductives_ContAccRel_8
  CL3_Semantics_Inductives_TeleAcc_1 CL3_Semantics_Inductives_TeleAcc_2 CL3_Semantics_Inductives_TeleAcc_3
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Reading_SubstFvars_1 CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2
  CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2 CL3_Model_Inductives_ContN2_3
  CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5 CL3_Model_Inductives_ContN2_6
  CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8 CL3_Model_Inductives_ContN2_9
  CL3_Model_Inductives_ContN2_10 CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Semantics_SubstAV_1
  CL3_Semantics_SubstAV_2 CL3_Model_Inductives_ContLeaf_1 CL3_Model_Inductives_ContLeaf_2
  CL3_Model_Inductives_ContLeaf_3 CL3_Model_Inductives_ContLeaf_4 CL3_Model_Inductives_ContLeaf_5
  CL3_Model_Inductives_ContLeaf_6 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Verify_Inductives_NestContInv_1 CL3_Verify_Inductives_NestContInv_2 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Kernel_CheckerBase_1
  CL3_SetModel_Access_1 CL3_SetModel_Access_3 CL3_SetModel_Access_5 CL3_SetModel_Access_7 CL3_SetModel_Access_9
  CL3_Model_Inductives_ContAccFrame_1 CL3_Model_Inductives_ContAccFrame_2 CL3_Model_Inductives_ContAccFrame_3
  CL3_Model_Inductives_ContAccFrame_4 CL3_Model_Inductives_ContAccFrame_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Local proof tactic. *)
local
  fun frame_more facts th args tac (g as (asl,w)) =
    let fun parse q = Parse.parse_in_context (free_varsl (w::asl)) q
        val result = List.foldl (fn (q,t) => ISPEC (parse q) (UNDISCH_ALL t)) th args
    in (mp_tac (DISCH_ALL result) >>
       rpt (impl_tac >- (first_assum ACCEPT_TAC ORELSE (fs facts >> NO_TAC))) >>
       disch_then tac) g
    end
  fun frame_fact th args tac = frame_more [] th args tac
  fun frame_irule th (g as (asl,w)) =
    irule (UNDISCH (ISPEC (Parse.parse_in_context (free_varsl (w::asl)) ‘L’) th)) g
in
(* Lean: ConLeche.Model.frameCtor_acc  Model_Inductives_ContAccFrame.lean:477 *)
Theorem CL_Model_frameCtor_acc:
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
                            (!(w:num) (prog:CL_NestHole list).
                               CL_NestCtx_hiAt ctx (LENGTH prog) = hi ==>
                               (!(Deltah:CL_Term_Term list) (R0:(num -> 'V) -> (num -> 'V) -> bool).
                                  CL_Model_HoleRelA L env (FST mp) phi w ctx prog hi Deltah R0 ==>
                                  LENGTH Deltah = hi ==>
                                  (!(x:CL_Expr).
                                     MEM x ds ==> CL_Model_CtxOkP L env (FST mp) phi hi Deltah x) ==>
                                  (!(x:CL_Expr). MEM x ds ==> CL_Expr_LeavesBounded x) ==>
                                  (!(rho:num -> 'V) (rho':num -> 'V).
                                     R0 rho rho' ==>
                                     CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho /\
                                     CL_Model_KeyFit L D (CL_Level_substFn phi lps us) dsa hi rho') ==>
                                  (!(rho:num -> 'V) (rho':num -> 'V).
                                     R0 rho rho' ==> D.w (CL_Level_substFn phi lps us) = w) ==>
                                  (!(g:num) (j:num).
                                     CL_Model_InGrp D grp g ==>
                                     j < D.nctors g ==>
                                     (!(cv:CL_ConstantVal) (nF:num) (iT:CL_Name).
                                        CL_Env_findQ env (D.ctorName g j) =
                                          SOME (CL_ConstantInfo_ctorInfo cv (LENGTH ds) nF iT) ==>
                                        CL_Model_CtorWalkedA L env (FST mp) phi w ctx
                                          (REVERSE (CL_grpNews us ds hi grp) ++ prog)
                                          (hi + LENGTH grp)
                                          us
                                          ds
                                          (MAP (\(x:CL_Name # CL_Expr). FST x) grp)
                                          (CL_grpHoles hi grp)
                                          (REVERSE (CL_Model_grpTys L env (FST mp) phi hi grp) ++ Deltah)
                                          (CL_Model_frameRelA L R0 D (CL_Level_substFn phi lps us) grp dsa hi)
                                          (cv, nF) ==>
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
                                          j))))))))))))
Proof
  rpt strip_tac >>
  ‘g < D.k’ by fs [CL_Model_InGrp_def] >>
  ‘CL_Model_LfpClause L (FST mp) D’ by
    fs [CL_Model_EnvModelM_def] >>
  ‘!(p:CL_Name # CL_Expr). MEM p grp ==>
       LENGTH ds + LENGTH (FST (CL_Expr_piBinders (SND p))) =
       LENGTH (D.pars (CL_List_idxOf (FST p) D.names) (CL_Level_substFn phi lps us)) +
       LENGTH (D.ids (CL_List_idxOf (FST p) D.names) (CL_Level_substFn phi lps us))’ by
    frame_fact CL_Model_grp_arity
      [‘L’,‘env’,‘mp’,‘D’,‘ctx’,‘hi’,‘us’,‘ds’,‘grp’,‘CL_Level_substFn phi lps us’]
      ACCEPT_TAC >>
  frame_fact CL_Model_frameRelA_holeRelA
    [‘L’,‘env’,‘phi’,‘mp’,‘D’,‘ctx’,‘lps’,‘us’,‘hi’,‘ds’,‘dsa’,‘grp’,‘w’,‘prog’,‘Deltah’,‘R0’]
    (strip_assume_tac o REWRITE_RULE [CL_Model_HoleRelA_def]) >>
  frame_fact CL_Model_crest_read
    [‘L’,‘env’,‘phi’,‘mp’,‘D’,‘ctx’,‘lps’,‘us’,‘hi’,‘ds’,‘dsa’,‘grp’,‘g’,‘j’,‘cv’,‘nF’,‘iT’]
    strip_assume_tac >>
  qpat_x_assum ‘CL_Model_CtorWalkedA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _’
    (strip_assume_tac o SIMP_RULE (srw_ss()) [CL_Model_CtorWalkedA_def]) >>
  gs [] >>
  qabbrev_tac ‘psi = CL_Level_substFn phi lps us’ >>
  qabbrev_tac ‘b = hi + LENGTH grp’ >>
  qabbrev_tac ‘pg = REVERSE (CL_grpNews us ds hi grp) ++ prog’ >>
  qabbrev_tac ‘Delta' = REVERSE (CL_Model_grpTys L env (FST mp) phi hi grp) ++ Deltah’ >>
  qabbrev_tac ‘R = CL_Model_frameRelA L R0 D psi grp dsa hi’ >>
  qabbrev_tac ‘Delta = REVERSE (D.params psi ++ CL_Model_LfpDatum_holeTys D psi)’ >>
  qabbrev_tac ‘tau = CL_Model_substTau (LENGTH ds + D.k) b
    (CL_Model_grpX L env (FST mp) phi D hi grp ds b)’ >>
  qabbrev_tac ‘abD = CL_Term_Term_substTele tau 0 ab’ >>
  qabbrev_tac ‘result = CL_Term_Term_substAV tau
       (CL_Term_Term_mkAppN (CL_Term_Term_bvar (nF + (D.k - 1 - g))) (D.resIdx psi g j)) (LENGTH ab)’ >>
  ‘CL_NestCtx_hiAt ctx (LENGTH pg) = b’ by
    (simp [Abbr ‘b’, Abbr ‘pg’, CL_Model_grpNews_length, CL_NestCtx_hiAt_def] >>
     fs [CL_NestCtx_hiAt_def] >> decide_tac) >>
  ‘LENGTH abD = nF’ by simp [Abbr ‘abD’, CL_Model_substTele_length] >>
  ‘!rho Y. CL_Semantics_Sat L (REVERSE (D.params psi)) (CL_Model_keyFrame L dsa hi rho) ==>
      CL_SetTheory_InTupleSpace L (D.w psi) D.N (CL_Model_LfpDatum_idx L D psi (CL_Model_keyFrame L dsa hi rho)) Y ==>
      CL_Semantics_substE L tau 0 (CL_Model_frameVal L D psi grp dsa hi rho Y) =
         CL_Model_LfpDatum_frame L D psi (CL_Model_keyFrame L dsa hi rho) Y /\
      CL_Semantics_Sat L Delta (CL_Model_LfpDatum_frame L D psi (CL_Model_keyFrame L dsa hi rho) Y)’ by
    (rpt strip_tac >-
       (frame_more [Abbr ‘psi’] CL_Model_substE_grp
          [‘L’,‘env’,‘phi’,‘mp’,‘D’,‘ctx’,‘lps’,‘us’,‘hi’,‘ds’,‘dsa’,‘grp’,‘Y’,‘rho’]
          (fn th => simp [th, Abbr ‘psi’, Abbr ‘tau’, Abbr ‘b’, CL_Model_frameVal_def])) >>
     frame_fact CL_Model_frameVals_sat
       [‘L’,‘env’,‘mp’,‘D’,‘psi’,‘CL_Model_keyFrame L dsa hi rho’,‘Y’]
       (fn th => simp [th, Abbr ‘Delta’])) >>
  ‘!rho rho'. R0 rho rho' ==>
      CL_Semantics_Sat L (REVERSE (D.params psi)) (CL_Model_keyFrame L dsa hi rho) /\
      CL_Semantics_Sat L (REVERSE (D.params psi)) (CL_Model_keyFrame L dsa hi rho')’ by
    (rpt gen_tac >> disch_tac >>
     qpat_x_assum ‘!r r'. R0 r r' ==> CL_Model_KeyFit _ _ _ _ _ r /\ _’
       (qspecl_then [‘rho’,‘rho'’] mp_tac) >>
     simp [CL_Model_KeyFit_def, CL_Model_LfpDatum_FrFit_def]) >>
  ‘!sigma sigma'. R sigma sigma' ==> w <> 0 ==> CL_Semantics_FieldsBound L w sigma abD’ by
    (rpt gen_tac >> disch_tac >> disch_tac >>
     simp [Abbr ‘abD’] >>
     frame_irule CL_Model_fieldsBound_substTele >>
     qpat_x_assum ‘R sigma sigma'’ mp_tac >>
     simp [Abbr ‘R’, CL_Model_frameRelA_def, GSYM CL_Model_frameVal_def] >> strip_tac >>
     qpat_x_assum ‘sigma = _’ SUBST_ALL_TAC >>
     ‘D.k <= D.N’ by
       qpat_x_assum ‘CL_Model_LfpClause _ _ _’
         (ACCEPT_TAC o CONJUNCT1 o REWRITE_RULE [CL_Model_LfpClause_def]) >>
     ‘g < D.N’ by (irule arithmeticTheory.LESS_LESS_EQ_TRANS >> qexists_tac ‘D.k’ >> simp []) >>
     ‘D.w psi = w’ by
       (qpat_x_assum ‘!r r'. R0 r r' ==> D.w psi = w’ (qspecl_then [‘rho’,‘rho'’] mp_tac) >> simp []) >>
     ‘CL_Semantics_Sat L (REVERSE (D.params psi)) (CL_Model_keyFrame L dsa hi rho)’ by
       (qpat_x_assum ‘!r r'. R0 r r' ==> CL_Semantics_Sat _ _ _ /\ _’
          (qspecl_then [‘rho’,‘rho'’] mp_tac) >> simp []) >>
     qpat_assum ‘!r Y. _ ==> _ ==> CL_Semantics_substE L tau 0 _ = _ /\ _’
       (qspecl_then [‘rho’,‘Y’] mp_tac) >>
     impl_tac >- simp [] >> impl_tac >- simp [] >> strip_tac >>
     ASM_REWRITE_TAC [] >>
     frame_irule CL_Model_FieldsBound_of_eqOn' >>
     qexistsl_tac [‘D.fields psi g j’,‘Delta’] >> simp [] >>
     frame_irule CL_Semantics_FieldsOkB_toBound >>
     qpat_assum ‘CL_Model_LfpClause L (FST mp) D’ (fn th =>
       frame_fact (List.last (CONJUNCTS (REWRITE_RULE [CL_Model_LfpClause_def] th)))
         [‘psi’,‘CL_Model_keyFrame L dsa hi rho’,‘Y’,‘g’,‘j’]
         (fn th' => mp_tac th' >> fs []))) >>
  ‘?p. CL_Term_Term_liftN nF (tau (D.k - 1 - g)) 0 = CL_Term_Term_bvar p’ by
    (‘D.k - 1 - g < LENGTH ds + D.k’ by (qpat_x_assum ‘g < D.k’ mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
     ‘LENGTH ds + D.k - 1 - (D.k - 1 - g) = LENGTH ds + g’ by (qpat_x_assum ‘g < D.k’ mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
     ‘LENGTH ds + g < LENGTH ds + D.k’ by (qpat_x_assum ‘g < D.k’ mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
     ‘~(LENGTH ds + g < LENGTH ds)’ by (qpat_x_assum ‘g < D.k’ mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
     ‘LENGTH ds + g - LENGTH ds = g’ by (qpat_x_assum ‘g < D.k’ mp_tac >> rpt (pop_assum kall_tac) >> decide_tac) >>
     ‘!c. MEM c (MAP (\x. FST x) grp) <=> MEM c D.names’ by
       qpat_x_assum ‘CL_Model_GrpWf _ _ _ _ _ _ _’
         (ACCEPT_TAC o CONJUNCT1 o CONJUNCT2 o REWRITE_RULE [CL_Model_GrpWf_def]) >>
     frame_fact CL_Model_grpHoles_member [‘D’,‘grp’,‘hi’,‘g’] strip_assume_tac >>
     frame_more [Abbr ‘psi’] CL_Model_grpS_read
       [‘L’,‘env’,‘phi’,‘mp’,‘D’,‘ctx’,‘lps’,‘us’,‘hi’,‘ds’,‘dsa’,‘grp’,‘LENGTH ds + g’]
       strip_assume_tac >>
     ‘?q. CL_Model_grpX L env (FST mp) phi D hi grp ds b (LENGTH ds + g) = CL_Term_Term_bvar q’ by
       (qpat_x_assum ‘CL_Verify_denote _ _ _ _ (CL_Model_grpS _ _ _ _ _) = _’ mp_tac >>
        simp [CL_Model_grpS_def, CL_Verify_denote_fvar, Abbr ‘b’] >>
        disch_then (fn th => simp [GSYM th])) >>
     pop_assum strip_assume_tac >>
     fs [Abbr ‘tau’, CL_Model_substTau_def, CL_Term_Term_liftN_def]) >>
  frame_more [Abbr ‘b’,Abbr ‘pg’,Abbr ‘Delta'’,Abbr ‘R’,Abbr ‘abD’,Abbr ‘result’]
    CL_Model_walkTele_acc
    [‘L’,‘env’,‘FST mp’,‘phi’,‘w’,‘ctx’,‘pg’,‘b’,‘nF’,‘cur’,‘ks’,‘nds’,‘Delta'’,‘R’,‘abD’,‘result’]
    strip_assume_tac >>
  qabbrev_tac ‘ord = \i. CL_List_getD ks i CL_NestFieldKind_ordinary = CL_NestFieldKind_ordinary’ >>
  ‘!l u v. CL_Semantics_TAgrM 0 (CL_Model_ParamPos b ctx.nP) ord l u v ==> Af l u = Af l v’ by
     simp [Abbr ‘ord’] >>
  ‘!i G. oEL i N = SOME G ==> ord (0 + i) ==>
      !u v. CL_Semantics_TAgrM 0 (CL_Model_ParamPos b ctx.nP) ord (0 + i) u v ==>
          CL_Semantics_interp L u G = CL_Semantics_interp L v G’ by
    (rpt strip_tac >>
     qpat_assum ‘!i G. oEL i N = SOME G ==> CL_List_getD _ _ _ = _ ==> _’ (fn th =>
       frame_more [Abbr ‘ord’] th [‘i’,‘G’,‘u’,‘v’] ACCEPT_TAC)) >>
  PURE_REWRITE_TAC [CL_Model_FrameCtorAcc_def] >>
  qexists_tac ‘CL_Semantics_teleBound L w ord Af 0 N’ >>
  rpt conj_tac
  >- metis_tac [CL_Semantics_teleBound_mem]
  >- (rpt strip_tac >>
      frame_irule CL_Semantics_teleBound_agrM >>
      qexistsl_tac [‘CL_Model_ParamPos b ctx.nP’,‘0’] >>
      rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp [CL_Semantics_TAgrM_def]) >>
  rpt strip_tac >>
  frame_fact CL_Model_hfits_mixT_grp
    [‘L’,‘env’,‘D’,‘ctx’,‘us’,‘hi’,‘ds’,‘grp’,‘psi’,‘CL_Model_keyFrame L dsa hi rho’,
     ‘CL_Model_LfpDatum_carrier L D psi (CL_Model_keyFrame L dsa hi rho)’,‘Y’,‘t’,‘g’,‘j’,‘fs’]
    (fn th => RULE_ASSUM_TAC (REWRITE_RULE [th])) >>
  ‘R0 rho rho’ by
    qpat_assum ‘CL_Model_HoleRelA L env (FST mp) phi w ctx prog hi Deltah R0’ (fn th =>
      frame_fact (List.last (CONJUNCTS (REWRITE_RULE [CL_Model_HoleRelA_def] th)))
        [‘rho’,‘rho0’] ACCEPT_TAC) >>
  qabbrev_tac ‘sigma = CL_Model_frameVal L D psi grp dsa hi rho Y’ >>
  ‘R sigma sigma’ by
    (simp [Abbr ‘R’,Abbr ‘sigma’,CL_Model_frameRelA_def,GSYM CL_Model_frameVal_def] >>
     qexistsl_tac [‘rho’,‘rho’,‘Y’,‘Y’] >> simp []) >>
  ‘CL_Semantics_Sat L (REVERSE (D.params psi)) (CL_Model_keyFrame L dsa hi rho)’ by metis_tac [] >>
  qpat_assum ‘!r Y. _ ==> _ ==> CL_Semantics_substE L tau 0 _ = _ /\ _’
    (qspecl_then [‘rho’,‘Y’] mp_tac) >>
  impl_tac >- simp [] >> impl_tac >- simp [] >>
  strip_tac >>
  ‘CL_Semantics_Sat L Delta' sigma’ by metis_tac [] >>
  frame_more [Abbr ‘sigma’, Abbr ‘abD’] CL_Model_spineFitN_of_hfits
    [‘L’,‘D’,‘psi’,‘g’,‘j’,‘ab’,‘Delta’,‘Delta'’,‘N’,‘tau’,‘sigma’,‘CL_Model_keyFrame L dsa hi rho’,‘Y’,‘t’,‘fs’]
    assume_tac >>
  ‘!l u v. CL_Semantics_TAgr 0 ord l u v ==> Af l u = Af l v’ by metis_tac [CL_Semantics_TAgr_toM] >>
  ‘!i G. oEL i N = SOME G ==> ord (0 + i) ==>
      !u v. CL_Semantics_TAgr 0 ord (0 + i) u v ==>
          CL_Semantics_interp L u G = CL_Semantics_interp L v G’ by metis_tac [CL_Semantics_TAgr_toM] >>
  frame_more [Abbr ‘ord’, Abbr ‘pg’, Abbr ‘b’] CL_Semantics_teleBound_support
    [‘L’,‘w’,‘0’,‘ord’,‘Af’,‘N’,‘0’,‘CL_Model_HoleQ ctx pg b’,‘R’,‘sigma’,‘fs’]
    strip_assume_tac >>
  qexistsl_tac [‘B’,‘g'’] >>
  rpt conj_tac >- simp [Abbr ‘sigma’] >- simp [Abbr ‘sigma’] >>
  rpt strip_tac >>
  frame_fact CL_Model_hfits_mixT_grp
    [‘L’,‘env’,‘D’,‘ctx’,‘us’,‘hi’,‘ds’,‘grp’,‘psi’,‘CL_Model_keyFrame L dsa hi rho'’,
     ‘CL_Model_LfpDatum_carrier L D psi (CL_Model_keyFrame L dsa hi rho')’,‘Y'’,‘t’,‘g’,‘j’,‘fs’]
    (fn th => REWRITE_TAC [th]) >>
  qabbrev_tac ‘sigma' = CL_Model_frameVal L D psi grp dsa hi rho' Y'’ >>
  ‘R sigma sigma'’ by
    (simp [Abbr ‘R’,Abbr ‘sigma’,Abbr ‘sigma'’,CL_Model_frameRelA_def,GSYM CL_Model_frameVal_def] >>
     qexistsl_tac [‘rho’,‘rho'’,‘Y’,‘Y'’] >> simp []) >>
  ‘CL_Semantics_SpineFit L sigma' N fs’ by metis_tac [] >>
  ‘CL_Semantics_Sat L (REVERSE (D.params psi)) (CL_Model_keyFrame L dsa hi rho')’ by metis_tac [] >>
  ‘CL_Semantics_Sat L Delta' sigma'’ by metis_tac [] >>
  ‘CL_Semantics_substE L tau 0 sigma' = CL_Model_LfpDatum_frame L D psi (CL_Model_keyFrame L dsa hi rho') Y' /\
   CL_Semantics_Sat L Delta (CL_Model_LfpDatum_frame L D psi (CL_Model_keyFrame L dsa hi rho') Y')’ by
    qpat_assum ‘!r Y. _ ==> _ ==> CL_Semantics_substE L tau 0 _ = _ /\ _’ (fn th =>
      frame_fact th [‘rho'’,‘Y'’] (fn th' => simp [Abbr ‘sigma'’, th'])) >>
  ‘CL_Model_ResultAt L env (FST mp) phi ctx.nP b (b + nF) cur
     (CL_Semantics_FrameRel_underBothTele L R N)
     (CL_Term_Term_substAV tau
       (CL_Term_Term_mkAppN (CL_Term_Term_bvar (nF + (D.k - 1 - g))) (D.resIdx psi g j)) (LENGTH ab))’ by
    (qpat_x_assum ‘CL_Model_ResultAt _ _ _ _ _ _ _ _ _ result’ mp_tac >> simp [Abbr ‘result’]) >>
  frame_more [Abbr ‘result’, Abbr ‘abD’, Abbr ‘sigma’, Abbr ‘sigma'’] CL_Model_hfits_of_spineFitN
    [‘L’,‘env’,‘FST mp’,‘phi’,‘D’,‘psi’,‘g’,‘j’,‘nF’,‘ctx’,‘b’,‘cur’,‘ab’,‘Delta’,‘Delta'’,‘N’,‘tau’,‘p’,‘R’,
     ‘sigma’,‘sigma'’,‘CL_Model_keyFrame L dsa hi rho’,‘CL_Model_keyFrame L dsa hi rho'’,‘Y’,‘Y'’,‘t’,‘fs’]
    ACCEPT_TAC
QED
end
