Theory CL3_Model_BasisAtBlock_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Model_Env_Laws CL_Verify_EnvWF_1 CLT_Kernel_Env CLT_Term_Syntax CLT_Verify_EnvPreds CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Verify_Denote_Pinned CLT_Kernel_Basis_Names CLT_Kernel_Level CLT_Kernel_ExprOps
  CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_EnvWF CL3_Verify_PinRen_1 CL3_Verify_PinRen_2
  CL3_Verify_PinRen_3 CL3_Model_BasisRename_1 CL3_Model_BasisRename_2 CL3_Model_BasisRename_3
  CL3_Model_BasisRename_4 CL3_Model_BasisRename_5 CL3_Model_BasisRename_6 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Cover_1
  CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5 CL3_Kernel_Env_1 CL3_Kernel_Env_2
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_BasisAtBlock_1 CL3_Model_BasisAtBlock_2 CL3_Model_BasisAtBlock_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem coverStep_constRen_rec[local]:
  !cv mI rP isK rules c'.
    CL_Verify_ConstRen (CL_ConstantInfo_recInfo cv mI rP isK rules) c' ==>
    ?cv' rules'. c' = CL_ConstantInfo_recInfo cv' mI rP isK rules' /\
      (!r'. MEM r' rules' ==> r'.fire = CL_RecRuleFire_plain ==>
        ?r. MEM r rules /\ r'.ctor = r.ctor /\ r.fire = CL_RecRuleFire_plain)
Proof
  rpt gen_tac >> PURE_REWRITE_TAC [CL_Verify_ConstRen_def] >> strip_tac
  >- (qexistsl_tac [‘cv’,‘rules’] >> metis_tac []) >>
  ‘CL_Verify_pinShapeOk (CL_pinnedInfo
       (CL_ConstantInfo_name (CL_ConstantInfo_recInfo cv mI rP isK rules)))’
    by metis_tac [CL_Verify_pinnedInfo_wf] >>
  drule_all CL_Verify_PinCopy_recr >> strip_tac >>
  qexistsl_tac [‘cv'’,‘rules'’] >> simp [] >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >> gvs [] >> metis_tac []
QED

Theorem coverStep_find_keep[local]:
  !L0 E env env'. CL_Model_RenRel T L0 E env env' ==>
    !n. CL_Env_findQ env' n = CL_Env_findQ env n \/
      ?cv cv' mI rP isK rules rules'.
        CL_Env_findQ env n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) /\
        CL_Env_findQ env' n = SOME (CL_ConstantInfo_recInfo cv' mI rP isK rules')
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  qpat_x_assum ‘CL_Model_RenRel _ _ _ _ _’
    (strip_assume_tac o SIMP_RULE (srw_ss()) [CL_Model_RenRel_def]) >>
  drule_then (qspec_then ‘n’ strip_assume_tac) CL_Verify_RenEnv_find
  >- simp [] >>
  Cases_on ‘?cv mI rP isK rules. c = CL_ConstantInfo_recInfo cv mI rP isK rules’
  >- (pop_assum strip_assume_tac >> gvs [] >>
      drule coverStep_constRen_rec >> strip_tac >> gvs [] >> metis_tac []) >>
  ‘c' = c’ by metis_tac [] >> simp []
QED

Theorem coverStep_ind_ctor[local]:
  !L0 E env env'. CL_Model_RenRel T L0 E env env' ==>
    (!n cv caps. CL_Env_findQ env' n = SOME (CL_ConstantInfo_indInfo cv caps) <=>
                 CL_Env_findQ env n = SOME (CL_ConstantInfo_indInfo cv caps)) /\
    (!n cv a b iT. CL_Env_findQ env' n = SOME (CL_ConstantInfo_ctorInfo cv a b iT) <=>
                   CL_Env_findQ env n = SOME (CL_ConstantInfo_ctorInfo cv a b iT))
Proof
  rpt gen_tac >> disch_then (assume_tac o MATCH_MP coverStep_find_keep) >>
  conj_tac >> rpt gen_tac >> first_x_assum (qspec_then ‘n’ strip_assume_tac) >> simp []
QED

Theorem coverStep_look[local]:
  !L0 E env env'. CL_Model_RenRel T L0 E env env' ==>
    !CC n. CL_Model_ctorLook (CL_Env_findQ env') CC n =
           CL_Model_ctorLook (CL_Env_findQ env) CC n
Proof
  rpt gen_tac >> disch_then (assume_tac o MATCH_MP coverStep_find_keep) >>
  gen_tac >> irule CL_Model_ctorLook_congr >> gen_tac >>
  first_x_assum (qspec_then ‘n’ strip_assume_tac) >>
  Cases_on ‘CL_Env_findQ env n’ >> gvs [] >>
  metis_tac [CL_Model_ctorEntry_def]
QED

Theorem coverStep_model_fields[local]:
  !L env m. CL_Model_EnvModel L env m ==>
    CL_Verify_BasisPinnedTT env m /\ CL_RecCtorsStored env
Proof
  simp [CL_Model_EnvModel_def]
QED

Theorem coverStep_link_new[local]:
  !env n cv cv' mI rP isK rules rules' r (r':CL_RecRule) cvj a b iT us.
    CL_Verify_PinLinked env n (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
    CL_Verify_ConstRen (CL_ConstantInfo_recInfo cv mI rP isK rules)
                     (CL_ConstantInfo_recInfo cv' mI rP isK rules') ==>
    MEM r rules ==> r.fire = CL_RecRuleFire_plain ==> r'.ctor = r.ctor ==>
    CL_Env_findQ env r'.ctor = SOME (CL_ConstantInfo_ctorInfo cvj a b iT) ==>
    LENGTH us = LENGTH cv'.levelParams ==>
    (CL_ConstantInfo_toConstantVal (CL_pinnedInfo r.ctor)).levelParams = [] ==>
    MAP (\p. CL_Level_subst cv'.levelParams us (CL_Level_param p)) cvj.levelParams =
      MAP (\p. CL_Level_subst
        (CL_ConstantInfo_toConstantVal (CL_pinnedInfo n)).levelParams us (CL_Level_param p))
        (CL_ConstantInfo_toConstantVal (CL_pinnedInfo r'.ctor)).levelParams
Proof
  rpt strip_tac >>
  ‘LENGTH (cv':CL_ConstantVal).levelParams = LENGTH (cv:CL_ConstantVal).levelParams’ by
    (drule CL_Verify_ConstRen_len >> simp [CL_ConstantInfo_toConstantVal_def]) >>
  qpat_x_assum ‘CL_Verify_PinLinked _ _ _’
    (mp_tac o Q.SPEC ‘r’ o SIMP_RULE (srw_ss()) [CL_Verify_PinLinked_def]) >>
  simp [] >> disch_then (qspecl_then [‘cvj’,‘a’,‘b’,‘iT’] mp_tac) >>
  ‘CL_Env_findQ env r.ctor = SOME (CL_ConstantInfo_ctorInfo cvj a b iT)’ by metis_tac [] >>
  simp [] >> disch_then (qspec_then ‘us’ mp_tac) >> gvs []
QED

Theorem coverStep_link[local]:
  !L L0 E env env' mE m.
    CL_Model_EnvModel L E mE ==> CL_Model_EnvModel L env m ==>
    CL_Model_RenRel T L0 E env env' ==>
    (!p. MEM p L0 ==> !cv mI rP isK rules.
      p = CL_ConstantInfo_recInfo cv mI rP isK rules ==>
      !r. MEM r rules ==>
      (CL_ConstantInfo_toConstantVal (CL_pinnedInfo r.ctor)).levelParams = []) ==>
    !n ci. CL_Env_findQ env' n = SOME ci ==> MEM n CL_reservedBasisNames ==>
      CL_Verify_PinLinked env' n ci
Proof
  rpt gen_tac >> rpt (disch_then (assume_tac)) >>
  qpat_x_assum ‘CL_Model_EnvModel L E mE’ (strip_assume_tac o MATCH_MP coverStep_model_fields) >>
  qpat_x_assum ‘CL_Model_EnvModel L env m’ (strip_assume_tac o MATCH_MP coverStep_model_fields) >>
  drule_then strip_assume_tac coverStep_ind_ctor >>
  qpat_x_assum ‘CL_Model_RenRel _ _ _ _ _’ (strip_assume_tac o REWRITE_RULE [CL_Model_RenRel_def]) >>
  rw [CL_Verify_PinLinked_def] >>
  rename1 ‘CL_Env_findQ env' n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules)’ >>
  rename1 ‘CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj a b iT)’ >>
  Cases_on ‘IS_SOME (CL_Env_findQ E n)’
  >- (
    ‘CL_Env_findQ E n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules)’ by metis_tac [] >>
    ‘CL_Env_findQ E rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj a b iT)’ by (
      qpat_x_assum ‘CL_RecCtorsStored E’ (mp_tac o REWRITE_RULE [CL_RecCtorsStored_def]) >>
      disch_then (qspecl_then [‘n’,‘cv’,‘mI’,‘rP’,‘isK’,‘rules’] mp_tac) >>
      simp [] >> disch_then (qspec_then ‘rl’ mp_tac) >> simp [] >>
      Cases_on ‘CL_Env_findQ E rl.ctor’ >> gvs [] >> metis_tac [optionTheory.IS_SOME_DEF]) >>
    ‘CL_Verify_PinLinked E n (CL_ConstantInfo_recInfo cv mI rP isK rules)’ by
      metis_tac [CL_Verify_BasisPinnedTT_def] >>
    qpat_x_assum ‘CL_Verify_PinLinked _ _ _’
      (mp_tac o Q.SPEC ‘rl’ o SIMP_RULE (srw_ss()) [CL_Verify_PinLinked_def]) >>
    simp [] >> disch_then (qspecl_then [‘cvj’,‘a’,‘b’,‘iT’] mp_tac) >>
    simp [] >> disch_then (qspec_then ‘us’ mp_tac) >> simp []) >>
  drule_then (qspec_then ‘n’ strip_assume_tac) CL_Verify_RenEnv_find >> gvs [] >>
  ‘CL_Verify_ConstRen (CL_ConstantInfo_recInfo cv mI rP isK rules) c’ by
    metis_tac [CL_Verify_ConstRen_symm] >>
  qpat_assum ‘CL_Verify_ConstRen (CL_ConstantInfo_recInfo cv _ _ _ rules) c’
    (strip_assume_tac o MATCH_MP coverStep_constRen_rec) >> gvs [] >>
  qpat_assum ‘CL_Verify_ConstRen (CL_ConstantInfo_recInfo cv' _ _ _ rules') (CL_ConstantInfo_recInfo cv _ _ _ rules)’
    (strip_assume_tac o MATCH_MP coverStep_constRen_rec) >> gvs [] >>
  qpat_x_assum ‘!r'. MEM r' rules ==> _’ (qspec_then ‘rl’ mp_tac) >> simp [] >> strip_tac >>
  ‘CL_Verify_PinLinked env n (CL_ConstantInfo_recInfo cv' mI rP isK rules')’ by
    metis_tac [CL_Verify_BasisPinnedTT_def] >>
  ‘MEM (CL_ConstantInfo_recInfo cv' mI rP isK rules') L0’ by metis_tac [] >>
  ‘(CL_ConstantInfo_toConstantVal (CL_pinnedInfo r.ctor)).levelParams = []’ by (
    qpat_assum ‘!p. MEM p L0 ==> !cv mI rP isK rules. _’
      (qspec_then ‘CL_ConstantInfo_recInfo cv' mI rP isK rules'’ mp_tac) >> simp [] >>
    disch_then (qspecl_then [‘cv'’,‘mI’,‘rP’,‘isK’,‘rules'’] mp_tac) >> simp []) >>
  ‘CL_Env_findQ env r.ctor = SOME (CL_ConstantInfo_ctorInfo cvj a b iT)’ by metis_tac [] >>
  mp_tac (Q.SPECL
    [‘env’,‘n’,‘cv'’,‘cv’,‘mI’,‘rP’,‘isK’,‘rules'’,‘rules’,‘r’,‘rl’,‘cvj’,‘a’,‘b’,‘iT’,‘us’]
    coverStep_link_new) >> gvs []
QED

Theorem coverStep_stored[local]:
  !L env env' mp L0 E.
    CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
    CL_Model_RenRel T L0 E env env' ==>
    !D. MEM D (SND mp) ==>
      (!c. c < D.k ==> CL_Env_findQ env' (CL_Model_LfpDatum_member D c) =
                       CL_Env_findQ env (CL_Model_LfpDatum_member D c)) /\
      (!c. c < D.N ==> !j. j < D.nctors c ==>
        CL_Env_findQ env' (D.ctorName c j) = CL_Env_findQ env (D.ctorName c j))
Proof
  rpt gen_tac >> strip_tac >>
  disch_then (strip_assume_tac o MATCH_MP coverStep_ind_ctor) >> rpt strip_tac >>
  ‘CL_Model_LfpStored L env D’ by fs [CL_Model_EnvModelM_def] >>
  fs [CL_Model_LfpStored_def] >> metis_tac []
QED

Theorem coverStep_cover[local]:
  !L env env' mp L0 E.
    CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
    CL_Model_RenRel T L0 E env env' ==>
    CL_Model_LfpCover L env (SND mp) [] ==> CL_Model_LfpCover L env' (SND mp) []
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  drule_then strip_assume_tac coverStep_ind_ctor >>
  drule_then assume_tac coverStep_look >>
  mp_tac (Q.SPECL [‘L’,‘env’,‘env'’,‘mp’,‘L0’,‘E’] coverStep_stored) >> simp [] >> strip_tac >>
  fs [CL_Model_LfpCover_def] >> rpt strip_tac
  >~ [‘CL_Model_LfpOwn env' D’] >- (
    ‘CL_Model_LfpOwn env D’ by (first_x_assum irule >> simp []) >>
    ‘D.N = D.k’ by (first_x_assum irule >> simp []) >>
    qpat_assum ‘!D. MEM D (SND mp) ==> (!c. c < D.k ==> _) /\ _’
      (strip_assume_tac o UNDISCH o Q.SPEC ‘D’) >>
    (fn (g as (_,w)) =>
      mp_tac (ISPECL [``env:CL_Env``,lhand w,rand w] CL_Model_LfpOwn_monoOn) g) >>
    impl_tac >- (FIRST [FIRST_ASSUM ACCEPT_TAC, simp []]) >>
    impl_tac >- (FIRST [FIRST_ASSUM ACCEPT_TAC, simp []]) >>
    impl_tac >- (FIRST [FIRST_ASSUM ACCEPT_TAC, simp []]) >>
    impl_tac >- (rpt strip_tac >> irule CL_Model_nestContainer_congr >> simp []) >>
    simp []) >>
  qpat_assum ‘!D. MEM D (SND mp) ==> !mm. mm < D.k ==> !cv caps. _ ==> caps.all = D.names’
    (fn th => mp_tac (Q.SPECL [‘cv’,‘caps’] (UNDISCH (Q.SPEC ‘mm’ (UNDISCH (Q.SPEC ‘D’ th)))))) >>
  simp []
QED
fun coverStep_context k =
  qpat_assum ‘CL_SetTheory _’ (fn st =>
  qpat_assum ‘CL_Model_EnvModel _ env _’ (fn base =>
  qpat_assum ‘CL_Model_EnvModelM _ env _ (SND _)’ (fn md =>
  qpat_assum ‘CL_Model_RenRel T _ _ env env'’ (fn rel =>
    let
      val ll = rand (concl st)
      val en = lhand (concl base)
      val en' = rand (concl rel)
      val blocks = rand (concl md)
      val mp = rand blocks
      val args = snd (strip_comb (concl rel))
      val l0 = List.nth (args,1)
      val ee = List.nth (args,2)
    in k (st,base,md,rel,ll,en,en',mp,blocks,l0,ee) end))))

(* Lean: ConLeche.Model.coverStep_keep  Model_BasisAtBlock.lean:276 *)
Theorem CL_Model_coverStep_keep:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(E:CL_Env) (env:CL_Env) (env':CL_Env) (L0:CL_ConstantInfo list) (mpE:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L E (FST mpE) /\ CL_Model_EnvModelM L E (FST mpE) (SND mpE) ==>
       (!(mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
          CL_Model_RenRel T L0 E env env' ==>
          CL_EnvWF env' ==>
          (!(p:CL_ConstantInfo).
             MEM p L0 ==>
             (!(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
                p = CL_ConstantInfo_recInfo cv mI rP isK rules ==>
                (!(r:CL_RecRule).
                   MEM r rules ==> (CL_ConstantInfo_toConstantVal (CL_pinnedInfo r.ctor)).levelParams = []))) ==>
          (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
             (CL_Model_EnvModel L env' (FST mp') /\ CL_Model_EnvModelM L env' (FST mp') (SND mp')) /\
             FST mp' = CL_Model_renAcval (FST mp) env env' /\
             (CL_Model_LfpCover L env (SND mp) [] ==> CL_Model_LfpCover L env' (SND mp') []))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> gen_tac >>
  rpt (disch_then strip_assume_tac) >>
  ‘!n ci. CL_Env_findQ env' n = SOME ci ==> MEM n CL_reservedBasisNames ==>
     CL_Verify_PinLinked env' n ci’ by (
    qpat_assum ‘CL_Model_EnvModel _ E _’ (fn thE =>
    qpat_assum ‘CL_Model_EnvModel _ env _’ (fn th =>
    qpat_assum ‘CL_Model_RenRel T _ E env env'’ (fn rel =>
      let
        val [ll,ee,me] = snd (strip_comb (concl thE))
        val [_,en,m] = snd (strip_comb (concl th))
        val [_,l0,_,_,en'] = snd (strip_comb (concl rel))
        val linked = ISPECL [ll,l0,ee,en,en',me,m] coverStep_link
      in
        FIRST_ASSUM (fn lf => ACCEPT_TAC (LIST_MP [thE,th,rel,lf] linked))
      end)))) >>
  drule_then strip_assume_tac coverStep_ind_ctor >>
  ‘CL_Verify_RenEnv env env'’ by fs [CL_Model_RenRel_def] >>
  ‘CL_RecCtorsStored env'’ by (
    qpat_assum ‘CL_SetTheory _’ (fn st =>
    qpat_assum ‘CL_Model_EnvModel _ env _’ (fn mdl =>
      let val [ll,en,m] = snd (strip_comb (concl mdl))
      in mp_tac (ISPECL [en,``env':CL_Env``,m]
                  (MP (ISPEC ll CL_Model_recCtors_ren) st)) end)) >> simp []) >>
  ‘!n cv mI rP isK rules. CL_Env_findQ env' n = SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) ==>
    ~MEM n CL_reservedBasisNames \/ ~isK ==>
    !r. MEM r rules ==>
      CL_Env_findQ env' r.ctor = CL_Env_findQ env r.ctor /\
      !cvj a b iT. CL_Env_findQ env r.ctor = SOME (CL_ConstantInfo_ctorInfo cvj a b iT) ==>
         CL_Model_ctorTypeFamily (CL_Env_findQ env') cvj = CL_Model_ctorTypeFamily (CL_Env_findQ env) cvj’ by (
    rpt gen_tac >> strip_tac >> disch_tac >> gen_tac >> strip_tac >> conj_tac
    >- (
      qpat_assum ‘CL_RecCtorsStored env'’ (fn h =>
      qpat_assum ‘CL_Env_findQ env' n = SOME (CL_ConstantInfo_recInfo _ _ _ _ _)’ (fn hr =>
      qpat_assum ‘MEM r rules’ (fn hm =>
        let
          val rc = REWRITE_RULE [CL_RecCtorsStored_def] h
          val args = snd (strip_comb (rand (rand (concl hr))))
          val rule = MP (SPECL (rand (lhand (concl hr)) :: args) rc) hr
        in strip_assume_tac (MP (SPEC (lhand (concl hm)) rule) hm) end))) >>
      qpat_assum ‘CL_Env_findQ env' r.ctor = SOME (CL_ConstantInfo_ctorInfo _ _ _ _)’ (fn hf =>
      qpat_assum ‘!n cv a b iT. CL_Env_findQ env' n = SOME (CL_ConstantInfo_ctorInfo cv a b iT) <=> _’ (fn hi =>
        let
          val args = snd (strip_comb (rand (rand (concl hf))))
          val back = EQ_MP (SPECL (rand (lhand (concl hf)) :: args) hi) hf
        in ACCEPT_TAC (TRANS hf (SYM back)) end))) >>
    rpt strip_tac >> irule CL_Model_ctorFamily_ind_congr >> rpt strip_tac >>
    first_x_assum MATCH_ACCEPT_TAC) >>
  coverStep_context (fn (_,_,md,rel,ll,en,en',mp,_,l0,ee) =>
    assume_tac (MP (MP (ISPECL [ll,en,en',mp,l0,ee] coverStep_stored) md) rel)) >>
  ‘!D. MEM D (SND mp) ==>
     CL_Model_LfpClause L (CL_Model_renAcval (FST mp) env env') D /\
     CL_Model_LfpStored L env' D /\
     CL_Model_LfpReads L (CL_Model_renAcval (FST mp) env env') env' D /\
     CL_Model_LfpCtorReads L (CL_Model_renAcval (FST mp) env env') env' D /\
     CL_Model_LfpCaps L env' D’ by (
    gen_tac >> strip_tac >>
    coverStep_context (fn (st,base,md,rel,ll,en,en',mp,_,l0,ee) =>
    qpat_assum ‘MEM D (SND mp)’ (fn memD =>
      let
        val ren = CONJUNCT1 (REWRITE_RULE [CL_Model_RenRel_def] rel)
        val copy = MATCH_MP CL_Verify_RenEnv_copy ren
        val DD = lhand (concl memD)
        val keep = MP (SPEC DD (MP (MP (ISPECL [ll,en,en',mp,l0,ee] coverStep_stored) md) rel)) memD
        val rule = MP (ISPEC ll CL_Model_lfp_keep) st
        val result = MP (MP (ISPECL [en,en',mp] rule) (CONJ base md)) copy
      in ACCEPT_TAC (LIST_MP [memD,CONJUNCT1 keep,CONJUNCT2 keep] (SPEC DD result)) end))) >>
  coverStep_context (fn (st,base,md,rel,ll,en,en',mp,blocks,_,_) =>
    let
      val ren = CONJUNCT1 (REWRITE_RULE [CL_Model_RenRel_def] rel)
      val core = MP (ISPEC ll CL_Model_EnvModelM_renameCore) st
      val core = MP (MP (ISPECL [en,en',mp] core) (CONJ base md)) ren
    in
      mp_tac core >>
      impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
      impl_tac >- (fs [CL_Model_RenRel_def]) >>
      impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
      impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
      disch_then (mp_tac o SPEC blocks)
    end) >>
  impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  strip_tac >> qexists_tac ‘mp'’ >> simp [] >>
  coverStep_context (fn (_,_,md,rel,ll,en,en',mp,_,l0,ee) =>
    ACCEPT_TAC (MP (MP (ISPECL [ll,en,en',mp,l0,ee] coverStep_cover) md) rel))
QED
