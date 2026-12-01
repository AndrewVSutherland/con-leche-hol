Theory CL3_Model_Inductives_GenRecRules_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CL_Verify_Shift_1 CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_Expr CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_ClassRead CLT_Kernel_Name
  CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Env CLT_Kernel_ExprOps
  CLT3_Kernel_FEnv CLT_Verify_Shift CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Kernel_Inductives_RecCheck_1
  CL3_Model_Inductives_TargetRuleData_1 CL3_Model_Inductives_GenRecAssembly_1
  CL3_Model_Inductives_GenRecAssembly_2 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Model_Inductives_TargetResidue_1 CL3_Model_Inductives_GenRecRules_1
  CL3_Model_Inductives_GenRecRules_2 CL3_Model_Inductives_GenRecRules_3 CL3_Model_Inductives_GenRecRules_4
  CL3_Model_Inductives_GenRecRules_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genFrameAt  Model_Inductives_GenRecRules.lean:397 *)
Theorem CL_Model_genFrameAt:
  !(mode:CL_CheckMode) (FF:num) (fe1:CL_FEnv).
    CL_FEnv_ok fe1 ==>
    (!(env1:CL_Env) (fe:CL_FEnv).
       CL_FEnv_ok fe ==>
       (!(p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
          CL_GenRecRun mode FF fe1 env1 fe p nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R)))
            (FST (SND (SND (SND R))))
            (FST (SND (SND (SND (SND R)))))
            (FST (SND (SND (SND (SND (SND R))))))
            (FST (SND (SND (SND (SND (SND (SND R)))))))
            (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
            (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
            (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
            (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
            (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
          CL_ClassGenScoped (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R) ==>
          (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL j (CL_tgtRs out) = SOME r ==>
             (!(i:num) (ctor:CL_ConstantVal # num).
                oEL i (SND (SND (SND r))) = SOME ctor ==>
                (!(rhs:CL_Expr).
                   oEL i (FST (SND r)) = SOME rhs ==>
                   (?(cls:num) (x:CL_ClassCtor) (fvs:CL_Expr list) (res:CL_Expr).
                      oEL j (FST (SND R)).recCls = SOME cls /\
                      CL_BlockShape_rulePrefixAt p j =
                        LENGTH (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R).pre /\
                      CL_Model_tgtRP p j =
                        LENGTH (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R).pre /\
                      CL_Model_tgtMajor out j =
                        CL_List_getD (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R).cls cls
                          CL_instInhabitedTargetMajor /\
                      CL_Model_tgtCtorOf out j i = ctor /\
                      CL_Model_tgtCrest out j i = x.tyD /\
                      CL_openPisAtFvars (SND ctor) x.tyD
                        (LENGTH (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R).pre) =
                        SOME (fvs, res) /\
                      CL_Model_tgtFieldFvs p out j i = fvs /\
                      CL_Model_tgtCbody p out j i = res /\
                      CL_Model_tgtB p out j i =
                        LENGTH (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R).pre + SND ctor /\
                      CL_Model_genCtorAt (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R)
                        (FST (SND R))
                        j
                        i =
                        x /\
                      x.nF = SND ctor /\
                      MEM x
                        (CL_List_getD (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R).ctors cls []) /\
                      CL_Model_tgtRhsOf out j i = rhs /\
                      CL_ScB 0 rhs /\
                      CL_ScB (LENGTH (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R).pre) x.tyD /\
                      (!(e:CL_Expr).
                         MEM e
                           (CL_List_getD (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R).cls cls CL_instInhabitedTargetMajor).ds ==>
                         CL_ScB (LENGTH (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R).pre) e) /\
                      0 < LENGTH (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R).slots))))))
Proof
  rpt strip_tac >>
  qspecl_then [‘mode’,‘FF’,‘fe1’,‘env1’,‘fe’,‘p’,‘nb’,‘pos’,‘block’,‘out’,‘R’]
    mp_tac CL_genRuleAt >>
  impl_tac >- simp [] >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [‘j’,‘r’] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [‘i’,‘ctor’] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspec_then ‘rhs’ mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qx_choosel_then [‘rc’,‘cls’,‘x’,‘gen’] strip_assume_tac) >>
  qabbrev_tac ‘g = CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R’ >>
  ‘LENGTH g.pre = g.nP + LENGTH g.slots’ by
    (sg ‘CL_ClassGen_prefixBinders g = SOME g.pre’
     >- fs [CL_ClassGenScoped_def] >>
     drule_then (drule_then strip_assume_tac) CL_ClassGen_prefixBinders_scoped >>
     first_assum ACCEPT_TAC) >>
  ‘CL_BlockShape_rulePrefixAt p j = LENGTH g.pre’ by
    (qpat_x_assum ‘CL_ClassRecTyRun _ _ _ _ _ _ _ _ _’ mp_tac >>
     simp [CL_ClassRecTyRun_def, CL_BlockShape_rulePrefixAt_def,
           CL_List_getD_def, CL_Option_getD_def]) >>
  ‘CL_Model_tgtRP p j = LENGTH g.pre’ by
    fs [CL_Model_tgtRP_def, CL_BlockShape_rulePrefixAt_def] >>
  ‘CL_Model_tgtMajor out j = CL_List_getD g.cls cls CL_instInhabitedTargetMajor’ by
    simp [CL_Model_tgtMajor_def, Once CL_List_getD_def, CL_Option_getD_def] >>
  ‘CL_Model_tgtCtorOf out j i = ctor’ by metis_tac [CL_Model_tgtCtorOf_at] >>
  ‘CL_Model_tgtCrest out j i = x.tyD’ by
    (qpat_x_assum ‘CL_ClassCtorRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _’ mp_tac >>
     simp [CL_ClassCtorRun_def, CL_Model_tgtCrest_def, Abbr ‘g’,
           CL_GenRecRun_g_def, CL_genRecGen_def] >>
     strip_tac >> simp [CL_Option_getD_def]) >>
  ‘MEM x (CL_List_getD g.ctors cls [])’ by
    (qpat_x_assum ‘oEL i (CL_List_getD g.ctors cls []) = SOME x’ mp_tac >>
     simp [oEL_EQ_EL, MEM_EL] >> metis_tac []) >>
  ‘CL_Model_genClsOf (FST (SND R)) j = cls’ by
    simp [CL_Model_genClsOf_def, CL_List_getD_def, CL_Option_getD_def] >>
  ‘CL_Model_genCtorAt g (FST (SND R)) j i = x’ by
    (simp [CL_Model_genCtorAt_def] >>
     simp [Once CL_List_getD_def, CL_Option_getD_def]) >>
  ‘CL_Model_tgtRhsOf out j i = rhs’ by
    simp [CL_Model_tgtRhsOf_def, CL_List_getD_def, CL_Option_getD_def] >>
  ‘CL_ScB 0 rhs’ by
    (qpat_x_assum ‘CL_ClassRuleRun _ _ _ _ _ _ _ _ _ _ _’ mp_tac >>
     simp [CL_ClassRuleRun_def, CL_ScB_def] >>
     metis_tac [CL_Expr_WScoped_of_not_hasFvar]) >>
  ‘CL_ScB (LENGTH g.pre) x.tyD’ by
    (irule CL_ScB_mono >> qexists_tac ‘g.nP’ >>
     fs [CL_ClassGenScoped_def] >> metis_tac []) >>
  ‘!e. MEM e (CL_List_getD g.cls cls CL_instInhabitedTargetMajor).ds ==>
       CL_ScB (LENGTH g.pre) e’ by
    (rpt strip_tac >> irule CL_ScB_mono >> qexists_tac ‘g.nP’ >>
     fs [CL_ClassGenScoped_def] >> metis_tac []) >>
  drule_then strip_assume_tac CL_Model_genRule_slots_pos >>
  drule_then (qx_choosel_then [‘fvs’,‘res’] assume_tac) CL_Model_classGenRule_open >>
  ‘CL_openPisAtFvars (SND ctor) x.tyD (LENGTH g.pre) = SOME (fvs,res)’ by
    metis_tac [] >>
  qpat_x_assum ‘LENGTH g.pre = g.nP + LENGTH g.slots’ kall_tac >>
  qexistsl_tac [‘cls’,‘x’,‘fvs’,‘res’] >>
  simp [CL_Model_tgtFieldFvs_def, CL_Model_tgtCbody_def, CL_Model_tgtB_def,
        CL_Option_getD_def]
QED
