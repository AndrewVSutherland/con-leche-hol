Theory CL3_Model_Inductives_BlockRecLaw_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Verify_Denote_OpenVars CLT_Kernel_Expr CLT_SetTheory_Derive_Pt CLT_Kernel_Name
  CLT_Semantics_Interp CLT_Model_Env_Laws CLT_Semantics_WellDenoted CLT_Kernel_CoreDefs CLT_Kernel_Level
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Level CLT_Verify_Denote
  CL3_Model_Inductives_BlockRecLaw_1 CL3_Model_Inductives_BlockRecLaw_2 CL3_Model_Inductives_BlockRecLaw_3
  CL3_Model_Inductives_BlockRecLaw_4 CL3_Model_Inductives_BlockRecLaw_5 CL3_Model_Inductives_BlockRecLaw_6
  CL3_Model_Inductives_BlockRecLaw_7 CL3_Model_Inductives_BlockRecLaw_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockRecRuleLaw_gen  Model_Inductives_BlockRecLaw.lean:940 *)
Theorem CL_Model_blockRecRuleLaw_gen:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m3 ==>
       (!(phi:CL_Name -> num) (n:CL_Name) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rl:CL_RecRule) (KK:num) (c:num) (leafF:(CL_Name -> num) -> num -> CL_Term_Term) (pdomsF:(CL_Name -> num) -> CL_Term_Term list) (fdomsF:(CL_Name -> num) -> CL_Term_Term list) (esF:(CL_Name -> num) -> CL_Term_Term list) (ihsF:(CL_Name -> num) -> CL_Term_Term list) (mkF:(CL_Name -> num) -> CL_Term_Term) (RbF:(CL_Name -> num) -> CL_Term_Term).
          rP <= mI ==>
          c < KK ==>
          (!(psi:CL_Name -> num). m3 n psi = leafF psi c) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             CL_Model_BlockIotaAt L KK c (leafF psi) (pdomsF psi) (fdomsF psi) (esF psi) (mkF psi)
               (ihsF psi)
               (RbF psi)
               rho) ==>
          CL_Model_RecRulePinsOk L env m3 phi cv rP rl ==>
          CL_Model_RecRuleKWit L env m3 phi n cv mI rP isK rl ==>
          CL_Model_RecRuleExtraNK L env m3 phi n cv mI rP isK rl ==>
          CL_Model_RecRuleFit L env m3 phi cv mI rP rl ==>
          (!(us:CL_Level list).
             LENGTH us = LENGTH cv.levelParams ==>
             (?(Ra:CL_Term_Term).
                CL_Verify_denote m3 env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us rl.rhs) =
                  SOME Ra /\
                (!(rho:num -> 'V). CL_Semantics_WellDenoted L rho Ra) /\
                (!(cvj:CL_ConstantVal) (cnP:num) (cnF:num) (iT:CL_Name).
                   CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) ==>
                   (!(usj:CL_Level list) (rho:num -> 'V) (xs:CL_Term_Term list) (ys:CL_Term_Term list) (TVa:CL_Term_Term) (TVja:CL_Term_Term) (restR:CL_Term_Term) (restC:CL_Term_Term).
                      LENGTH xs = mI ==>
                      LENGTH ys = cnP + rl.nfields ==>
                      LENGTH usj = LENGTH cvj.levelParams ==>
                      CL_Level_substFn phi cvj.levelParams usj =
                        CL_Level_substFn phi cvj.levelParams
                          (FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP)) ==>
                      (!(y:CL_Term_Term). MEM y ys ==> CL_Semantics_WellDenoted L rho y) ==>
                      (CL_Semantics_interp L rho
                         (CL_Term_Term_mkAppN (m3 rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys) =
                         CL_SetTheory_pt L ==>
                       CL_Model_IotaIndexPin L rho restC cnP mI rP xs) ==>
                      CL_Verify_denote m3 env phi 0
                        (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) =
                        SOME TVa ==>
                      CL_Verify_denote m3 env phi 0
                        (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type) =
                        SOME TVja ==>
                      CL_Model_TeleFitPA L rho TVa
                        (xs ++
                           [CL_Term_Term_mkAppN (m3 rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys])
                        restR ==>
                      CL_Model_TeleFitPA L rho TVja ys restC ==>
                      ((!(a:num -> 'V).
                          (!(c':num).
                             c' < KK ==>
                             CL_Semantics_interp L rho (leafF (CL_Level_substFn phi cv.levelParams us) c') =
                               a c') ==>
                          CL_Model_BlockRuleDataAt L KK a (pdomsF (CL_Level_substFn phi cv.levelParams us))
                            (fdomsF (CL_Level_substFn phi cv.levelParams us))
                            (esF (CL_Level_substFn phi cv.levelParams us))
                            (mkF (CL_Level_substFn phi cv.levelParams us))
                            (ihsF (CL_Level_substFn phi cv.levelParams us))
                            (RbF (CL_Level_substFn phi cv.levelParams us))
                            rho
                            rP
                            cnP
                            xs
                            ys
                            (m3 rl.ctor (CL_Level_substFn phi cvj.levelParams usj))
                            Ra) \/
                       CL_Semantics_interp L rho
                         (CL_Term_Term_mkAppN (leafF (CL_Level_substFn phi cv.levelParams us) c)
                            (xs ++
                               [CL_Term_Term_mkAppN (m3 rl.ctor (CL_Level_substFn phi cvj.levelParams usj))
                                  ys])) =
                         CL_SetTheory_pt L /\
                       CL_Semantics_interp L rho (CL_Term_Term_mkAppN Ra (TAKE rP xs ++ DROP cnP ys)) =
                         CL_SetTheory_pt L) /\
                      ((!(a:CL_Term_Term). MEM a xs ==> CL_Semantics_WellDenoted L rho a) ==>
                       (!(b:CL_Term_Term). MEM b ys ==> CL_Semantics_WellDenoted L rho b) ==>
                       CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN Ra (TAKE rP xs ++ DROP cnP ys))))))) ==>
          CL_Model_RecRuleLaw L env m3 phi n cv mI rP isK rl))
Proof
  rpt strip_tac >>
  irule CL_Model_recRuleLaw_of_main >>
  asm_rewrite_tac [] >>
  REWRITE_TAC [CL_Model_RecRuleMain_def] >> gen_tac >> disch_tac >>
  qpat_x_assum ‘!us. _ ==> ?Ra. _’ (qspec_then ‘us’ mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choose_then ‘Ra’ strip_assume_tac) >>
  qexists_tac ‘Ra’ >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (
    qpat_x_assum ‘CL_Model_RecRulePinsOk _ _ _ _ _ _ _’
      (mp_tac o Q.SPEC ‘us’ o REWRITE_RULE [CL_Model_RecRulePinsOk_def]) >>
    impl_tac >- first_assum ACCEPT_TAC >>
    disch_then ACCEPT_TAC) >>
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum ‘!cvj cnP cnF iT. _ ==> _’
    (qspecl_then [‘cvj’,‘cnP’,‘cnF’,‘iT’] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [‘usj’,‘rho’,‘xs’,‘ys’,‘TVa’,‘TVja’,‘restR’,‘restC’] mp_tac) >>
  rpt (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (CONJUNCTS_THEN2 assume_tac assume_tac) >>
  conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
  qpat_x_assum ‘!psi. m3 n psi = _’ (fn th => ONCE_REWRITE_TAC [th]) >>
  qpat_x_assum ‘_ \/ _’ strip_assume_tac
  >- (
    qpat_x_assum ‘!psi rho. CL_Model_BlockIotaAt _ _ _ _ _ _ _ _ _ _ _’
      (qspecl_then [‘CL_Level_substFn phi cv.levelParams us’,‘rho’] assume_tac) >>
    qpat_x_assum ‘CL_SetTheory L’ (fn hL =>
      qpat_x_assum ‘CL_Model_BlockIotaAt _ _ _ _ _ _ _ _ _ _ _’ (fn hiota =>
        qpat_x_assum ‘c < KK’ (fn hc =>
          match_mp_tac (REWRITE_RULE [AND_IMP_INTRO]
            (MATCH_MP (MATCH_MP (MATCH_MP CL_Model_blockRecRuleEq_of_data hL) hiota) hc))))) >>
    asm_rewrite_tac []) >>
  asm_rewrite_tac []
QED
