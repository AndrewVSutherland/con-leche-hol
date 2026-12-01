Theory CL3_Verify_IsModelRecords_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Cached_IndRec CLT3_Kernel_Error CLT3_Kernel_Inductives_StructParts CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_ClassRead
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Env
  CLT3_Kernel_Inductives_Positivity CLT3_Cached_StateC CLT3_Kernel_FEnv CLT3_Kernel_CheckerBase
  CLT3_Kernel_Inductives_BlockRec CL_Kernel_Name_1 CLT3_Cached_CheckerC CLT3_Kernel_Inductives_BlockInstall
  CLT3_Cached_IndBlock CLT3_Kernel_Inductives_BlockTail CLT3_Cached_IndPositivity CLT3_Cached_IndTail
  CLT3_Kernel_Inductives_StreamRecs CLT_Kernel_CoreDefs CLT3_Kernel_TrustAxioms CLT3_Kernel_Basis
  CLT3_Cached_ParsedC CLT3_Cached_IotaReadC CLT3_Kernel_DeclCheck CLT3_Kernel_NatOpPinSet CLT3_Kernel_Name
  CLT3_Cached_IndPass CLT3_Kernel_Basis_Names CLT3_Kernel_StdAxioms CLT3_Kernel_CoreDefs CLT_Kernel_Basis_Names
  CLT3_Kernel_Checker CLT3_Cached_Justify CLT3_Kernel_Expr CLT3_Cached_Decls CLT_Kernel_Basis_Quot
  CLT_Kernel_Basis CLT_Kernel_Basis_Builder CLT_Kernel_Level CL3_Verify_Cached_DeclPushes_1
  CL3_Verify_Cached_DeclPushes_2 CL3_Verify_Cached_DeclPushes_3 CL3_Verify_Cached_DeclPushes_4
  CL3_Verify_Cached_DeclPushes_5 CL3_Verify_Cached_IndPositivityC_1 CL3_Verify_Cached_IndPositivityC_2
  CL3_Verify_Cached_IndPositivityC_3 CL3_Verify_Cached_IndBlockC_1 CL3_Verify_Cached_IndBlockC_2
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Kernel_Inductives_BlockShape_1 CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_Install_1 CL3_Verify_Cached_WalkersC_1
  CL3_Verify_Inductives_BlockShapeInv_1 CL3_Verify_Inductives_BlockShapeInv_2
  CL3_Verify_Inductives_BlockShapeInv_3 CL3_Cached_Decls_1 CL3_Cached_Decls_2 CL3_Cached_Decls_3
  CL3_Verify_Cached_IotaReadC_1 CL3_Kernel_Inductives_IotaRead_1 CL3_Verify_Cached_PushChain_1
  CL3_Verify_Cached_PushChain_2 CL3_Verify_Cached_PushChain_3 CL3_Verify_Cached_PushChain_4
  CL3_Verify_Cached_PushChain_5 CL3_Verify_Cached_PushChain_6 CL3_Verify_Inductives_IotaRead_1
  CL3_Verify_Inductives_IotaRead_2 CL3_Verify_Inductives_IotaRead_3 CL3_Verify_Cached_PureRun_1
  CL3_Verify_IsModelRecords_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem record_gen_grouping[local]:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    !(p:CL_BlockShape) (nestedBit:bool) (params:CL_Expr list) (tbl:CL_NestCtorNf list) (rd:CL_ClassRead) (Ms0:CL_TargetMajor list) (block:CL_ConstantInfo list).
       CL_Cached_Yields (CL_Cached_genRecCheckC mode fe p nestedBit params tbl rd Ms0 block)
         (\(x:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
            !(cvTs:CL_ConstantVal list) (cs:(CL_ConstantVal # (num # num)) list) (rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list).
              CL_blockSplit block = SOME (cvTs, (cs, rs)) ==>
              MAP (\(x1:CL_ConstantVal # num). (FST x1).name) (CL_BlockShape_allCtors p) =
                MAP (\(x1:CL_ConstantVal # (num # num)). (FST x1).name) cs)
Proof
  simp [CL_Cached_Yields_def, CL_Cached_genRecCheckC_def,
        CL_StateT_bind_ok] >> rpt strip_tac >>
  qpat_x_assum `CL_targetRecPins _ _ _ = _` mp_tac >>
  simp [CL_targetRecPins_def, LET_THM] >>
  rpt (IF_CASES_TAC >> gvs [CL_StateT_bind_throw, CL_StateT_throw_apply])
QED

Theorem record_ind_members[local]:
  CL_Cached_checkBlockIndsC mode fe p isRec s = CL_Except_ok (r,s') ==>
  (SND r).members = p.members
Proof
  simp [CL_Cached_checkBlockIndsC_def] >> Cases_on `p.members` >>
  simp [CL_StateT_throw_apply, CL_StateT_bind_ok, pairTheory.EXISTS_PROD,
        LET_THM, CL_StateT_pure_apply, CL_BlockShape_withSort_def] >>
  rpt strip_tac >> gvs [CL_BlockShape_withSort_def]
QED
(* Lean: ConLeche.Cached.genRecCheckC_grouping  Verify_IsModelRecords.lean:331 *)
Theorem CL_Cached_genRecCheckC_grouping:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (nestedBit:bool) (params:CL_Expr list) (tbl:CL_NestCtorNf list) (rd:CL_ClassRead) (Ms0:CL_TargetMajor list) (block:CL_ConstantInfo list).
       CL_Cached_Yields (CL_Cached_genRecCheckC mode fe p nestedBit params tbl rd Ms0 block)
         (\(x:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
            !(cvTs:CL_ConstantVal list) (cs:(CL_ConstantVal # (num # num)) list) (rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list).
              CL_blockSplit block = SOME (cvTs, (cs, rs)) ==>
              MAP (\(x1:CL_ConstantVal # num). (FST x1).name) (CL_BlockShape_allCtors p) =
                MAP (\(x1:CL_ConstantVal # (num # num)). (FST x1).name) cs))
Proof
  metis_tac [record_gen_grouping]
QED

Theorem record_pass_members[local]:
  !(mode:CL_CheckMode) (fe:CL_FEnv) (p0:CL_BlockShape) (isRec:bool).
       CL_Cached_Yields (CL_Cached_checkBlockPassS mode fe p0 isRec)
         (\(r:CL_FEnv CL_BlockPass). r.p.members = p0.members)
Proof
  simp [CL_Cached_Yields_def, CL_Cached_checkBlockPassS_def,
        CL_StateT_bind_ok, pairTheory.EXISTS_PROD, LET_THM,
        CL_StateT_pure_apply] >> rpt strip_tac >> gvs [] >>
  imp_res_tac record_ind_members >> fs []
QED

(* Lean: ConLeche.Cached.checkBlockPassS_members  Verify_IsModelRecords.lean:369 *)
Theorem CL_Cached_checkBlockPassS_members:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p0:CL_BlockShape) (isRec:bool).
       CL_Cached_Yields (CL_Cached_checkBlockPassS mode fe p0 isRec)
         (\(r:CL_FEnv CL_BlockPass). r.p.members = p0.members))
Proof
  metis_tac [record_pass_members]
QED

(* Lean: ConLeche.Cached.checkBlockTailS_grouping  Verify_IsModelRecords.lean:383 *)
Theorem CL_Cached_checkBlockTailS_grouping:
  !(mode:CL_CheckMode) (block:CL_ConstantInfo list) (q:CL_FEnv CL_BlockPass) (Q:CL_ProjTable list).
    CL_Cached_Yields (CL_Cached_checkBlockTailS mode block q Q)
      (\(x:unit).
         !(cvTs:CL_ConstantVal list) (cs:(CL_ConstantVal # (num # num)) list) (rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list).
           CL_blockSplit block = SOME (cvTs, (cs, rs)) ==>
           MAP (\(x1:CL_ConstantVal # num). (FST x1).name) (CL_BlockShape_allCtors q.p) =
             MAP (\(x1:CL_ConstantVal # (num # num)). (FST x1).name) cs)
Proof
  rpt gen_tac >> Cases_on `q` >>
  simp [CL_Cached_Yields_def, CL_Cached_checkBlockTailS_def,
        CL_StateT_bind_ok, LET_THM] >>
  rpt strip_tac >> imp_res_tac (REWRITE_RULE [CL_Cached_Yields_def] record_gen_grouping)
QED

Theorem record_reduce_member[local]:
  CL_Cached_reduceMemberS mode fe m n s = CL_Except_ok (m',s') ==>
  m'.ctors = m.ctors
Proof
  simp [CL_Cached_reduceMemberS_def, LET_THM] >>
  rpt (IF_CASES_TAC >> simp [CL_StateT_throw_apply, CL_StateT_pure_apply]) >>
  simp [CL_StateT_bind_ok] >> rpt strip_tac >>
  qpat_x_assum `(if _ then _ else _) _ = _` mp_tac >>
  IF_CASES_TAC >> simp [CL_StateT_bind_throw, CL_StateT_throw_apply, CL_StateT_pure_apply] >>
  rpt strip_tac >> gvs []
QED

Theorem record_reduce_members[local]:
  !ms s ms' s'. CL_Cached_reduceMembersS mode fe n ms s = CL_Except_ok (ms',s') ==>
  MAP (\m. m.ctors) ms' = MAP (\m. m.ctors) ms
Proof
  Induct >> simp [CL_Cached_reduceMembersS_def, CL_StateT_bind_ok, CL_StateT_pure_apply] >>
  rpt strip_tac >> gvs [] >> metis_tac [record_reduce_member]
QED

Theorem record_ks_grouping[local]:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    !(block:CL_ConstantInfo list) (p:CL_BlockShape).
       CL_Cached_Yields (CL_Cached_checkBlockKS mode fe block p)
         (\(x:CL_FEnv).
            ALL_DISTINCT (MAP (\(x1:CL_ConstantVal # num). (FST x1).name) (CL_BlockShape_allCtors p)) /\
            (!(cvTs:CL_ConstantVal list) (cs:(CL_ConstantVal # (num # num)) list) (rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list).
               CL_blockSplit block = SOME (cvTs, (cs, rs)) ==>
               MAP (\(x1:CL_ConstantVal # num). (FST x1).name) (CL_BlockShape_allCtors p) =
                 MAP (\(x1:CL_ConstantVal # (num # num)). (FST x1).name) cs))
Proof
  simp [CL_Cached_Yields_def, CL_Cached_checkBlockKS_def, LET_THM] >>
  rpt gen_tac >>
  rpt (IF_CASES_TAC >> simp [CL_StateT_bind_throw, CL_StateT_throw_apply]) >>
  simp [CL_StateT_bind_ok, CL_StateT_pure_apply] >> rpt strip_tac >> gvs [] >>
  imp_res_tac record_reduce_members >> imp_res_tac (REWRITE_RULE [CL_Cached_Yields_def] record_pass_members) >>
  imp_res_tac (REWRITE_RULE [CL_Cached_Yields_def] CL_Cached_checkBlockTailS_grouping) >>
  gvs [CL_BlockShape_allCtors_def]
QED

(* Lean: ConLeche.Cached.checkBlockKS_grouping  Verify_IsModelRecords.lean:395 *)
Theorem CL_Cached_checkBlockKS_grouping:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(block:CL_ConstantInfo list) (p:CL_BlockShape).
       (!(ms:CL_MemberShape). MEM ms p.members ==> ms.declared = ms.cvT) ==>
       CL_Cached_Yields (CL_Cached_checkBlockKS mode fe block p)
         (\(x:CL_FEnv).
            ALL_DISTINCT (MAP (\(x1:CL_ConstantVal # num). (FST x1).name) (CL_BlockShape_allCtors p)) /\
            (!(cvTs:CL_ConstantVal list) (cs:(CL_ConstantVal # (num # num)) list) (rs:(CL_ConstantVal # (num # (num # (bool # CL_RecRule list)))) list).
               CL_blockSplit block = SOME (cvTs, (cs, rs)) ==>
               MAP (\(x1:CL_ConstantVal # num). (FST x1).name) (CL_BlockShape_allCtors p) =
                 MAP (\(x1:CL_ConstantVal # (num # num)). (FST x1).name) cs)))
Proof
  metis_tac [record_ks_grouping]
QED

Theorem record_ind_step[local]:
  CL_Cached_checkDeclStepC mode pins fe (CL_Declaration_indDecl block n) s =
    CL_Except_ok (fe',s') ==>
  ?p s1 s2. CL_readBlock n block = CL_Except_ok p /\
       CL_Cached_checkBlockKS mode fe block p s1 = CL_Except_ok (fe',s2) /\
       CL_blockReadsOk (CL_FEnv_findQ fe') p = CL_Except_ok ()
Proof
  simp [CL_Cached_checkDeclStepC_def, CL_Cached_checkDeclC_def,
        CL_Cached_checkDeclKindC_def, CL_Cached_checkIndDeclC_def, LET_THM] >>
  Cases_on `CL_indParamsOk n block` >>
  Cases_on `CL_readBlock n block` >>
  Cases_on `CL_basisNamesOk (CL_Declaration_indDecl block n)` >>
  simp [CL_StateT_bind_ok, CL_StateT_bind_throw, CL_StateT_throw_apply,
        CL_StateT_pure_apply] >>
  rpt strip_tac >>
  qpat_x_assum `(case CL_Cached_blockReadsOkC _ _ of
    CL_Except_ok _ => _ | CL_Except_error _ => _) _ = _` mp_tac >>
  CASE_TAC >> simp [CL_StateT_throw_apply, CL_StateT_pure_apply,
                        GSYM CL_Cached_blockReadsOkC_eq] >>
  rpt strip_tac >> gvs [] >>
  metis_tac []
QED

Theorem record_step_blockRead[local]:
  CL_Cached_Yields (CL_Cached_checkDeclStepC mode pins fe (CL_Declaration_indDecl block n))
    (\_. CL_BlockRead n block)
Proof
  rw [CL_Cached_Yields_def] >> drule record_ind_step >>
  rw [CL_BlockRead_def] >> qexists_tac `p` >> simp [] >>
  drule (REWRITE_RULE [CL_Cached_Yields_def] record_ks_grouping) >> simp []
QED

Theorem record_own_ind[local]:
  CL_Cached_checkRecordC mode pins J fe (CL_Declaration_indDecl block n) =
    CL_Cached_checkDeclStepC mode pins fe (CL_Declaration_indDecl block n)
Proof
  Cases_on `J` >> simp [CL_Cached_checkRecordC_def, CL_Cached_justifiable_def]
QED

(* Lean: ConLeche.Cached.checkDeclStepC_blockRead  Verify_IsModelRecords.lean:423 *)
Theorem CL_Cached_checkDeclStepC_blockRead:
  !(mode:CL_CheckMode) (pins:CL_NatOpPinSet list) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(block:CL_ConstantInfo list) (nP:num).
       CL_Cached_Yields (CL_Cached_checkDeclStepC mode pins fe (CL_Declaration_indDecl block nP))
         (\(x:CL_FEnv). CL_BlockRead nP block))
Proof
  simp [record_step_blockRead]
QED

(* Lean: ConLeche.Cached.declsRun_blockRead  Verify_IsModelRecords.lean:447 *)
Theorem CL_Cached_declsRun_blockRead:
  !(mode:CL_CheckMode) (pins:CL_NatOpPinSet list) (maxNatSize:num) (J:CL_Cached_Solution option) (ds:CL_Declaration list) (p:num # CL_FEnv) (q:num # CL_FEnv).
    CL_Cached_DeclsRun mode pins maxNatSize J ds p q ==>
    (!(d:CL_Declaration).
       MEM d ds ==>
       (!(block:CL_ConstantInfo list) (nP:num).
          d = CL_Declaration_indDecl block nP ==> CL_BlockRead nP block))
Proof
  ntac 4 gen_tac >> ho_match_mp_tac CL_Cached_DeclsRun_strongind >>
  simp [MEM] >> rpt strip_tac >> gvs [] >>
  imp_res_tac CL_Cached_declStep_ok >> gvs [record_own_ind] >>
  metis_tac [REWRITE_RULE [CL_Cached_Yields_def] record_step_blockRead]
QED

(* Lean: ConLeche.Cached.checkDeclStepC_reads  Verify_IsModelRecords.lean:504 *)
Theorem CL_Cached_checkDeclStepC_reads:
  !(mode:CL_CheckMode) (pins:CL_NatOpPinSet list) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(block:CL_ConstantInfo list) (nP:num).
       CL_Cached_Yields (CL_Cached_checkDeclStepC mode pins fe (CL_Declaration_indDecl block nP))
         (\(fe':CL_FEnv).
            !(p:CL_BlockShape).
              CL_readBlock nP block = CL_Except_ok p ==>
              CL_blockReadsOk (CL_FEnv_findQ fe') p = CL_Except_ok ()))
Proof
  rw [CL_Cached_Yields_def] >> drule record_ind_step >> rw []
QED

Theorem record_chain_ok[local]:
  CL_Cached_PushChain env fe ==> CL_FEnv_ok fe
Proof
  simp [CL_Cached_PushChain_def] >> strip_tac >>
  metis_tac [CL_FEnv_ok_mkFEnv]
QED

Theorem record_ind_reads_at_end[local]:
  CL_Cached_PushChain env fe /\
  CL_Cached_PushChain fe.env out /\
  CL_Cached_checkDeclStepC mode pins src (CL_Declaration_indDecl block n) s =
    CL_Except_ok (fe,s') /\ MEM ci (CL_declConstants (CL_Declaration_indDecl block n)) ==>
  CL_RecReads (CL_Env_findQ out.env) ci
Proof
  strip_tac >> drule record_ind_step >> strip_tac >>
  fs [CL_declConstants_def] >>
  `CL_RecReads (CL_FEnv_findQ fe) ci` by
    (drule CL_Cached_blockConstants_rec >> drule CL_blockReadsOk_reads >>
     simp [CL_RecReads_def] >> metis_tac []) >>
  irule CL_RecReads_mono >> qexists_tac `CL_FEnv_findQ fe` >> simp [] >>
  metis_tac [CL_Cached_PushChain_findQ, CL_PushChain_findQ_some, record_chain_ok]
QED

Theorem record_head_reads[local]:
  CL_Cached_PushChain env fe /\ CL_Cached_PushChain fe.env out /\
  CL_Cached_checkRecordC mode pins J src d s = CL_Except_ok (fe,s') /\
  MEM ci (CL_declConstants d) ==>
  CL_RecReads (CL_Env_findQ out.env) ci \/ ?k cv. ci = CL_quotAt k cv
Proof
  Cases_on `d` >>
  simp [CL_declConstants_def, record_own_ind]
  >~ [`CL_Cached_checkDeclStepC _ _ _ (CL_Declaration_indDecl _ _) _ = _`]
  >- (rpt strip_tac >> DISJ1_TAC >> irule record_ind_reads_at_end >>
      metis_tac [CL_declConstants_def]) >>
  rpt (IF_CASES_TAC >> simp []) >>
  rpt strip_tac >> gvs [CL_RecReads_def] >> metis_tac []
QED

(* Lean: ConLeche.Cached.declsRun_reads  Verify_IsModelRecords.lean:534 *)
Theorem CL_Cached_declsRun_reads:
  !(mode:CL_CheckMode) (pins:CL_NatOpPinSet list) (maxNatSize:num) (J:CL_Cached_Solution option) (ds:CL_Declaration list) (p:num # CL_FEnv) (q:num # CL_FEnv).
    CL_Cached_DeclsRun mode pins maxNatSize J ds p q ==>
    (!(env0:CL_Env).
       CL_Cached_PushChain env0 (SND p) ==>
       (!(d:CL_Declaration).
          MEM d ds ==>
          (!(ci:CL_ConstantInfo).
             MEM ci (CL_declConstants d) ==>
             CL_RecReads (CL_Env_findQ (SND q).env) ci \/
             (?(k:CL_QuotKind) (cv:CL_ConstantVal). ci = CL_quotAt k cv))))
Proof
  ntac 4 gen_tac >> ho_match_mp_tac CL_Cached_DeclsRun_strongind >>
  simp [MEM] >> rpt strip_tac >> gvs [] >>
  imp_res_tac CL_Cached_declStep_ok >> gvs [] >>
  rename1 `CL_Cached_checkRecordC _ _ _ (SND pp) _ _ = CL_Except_ok (fe1,st1)` >>
  rename1 `CL_RecReads (CL_Env_findQ (SND out).env) ci \/ _` >>
  `CL_FEnv_ok (SND pp)` by (drule record_chain_ok >> simp []) >>
  `CL_Cached_PushChain env0 fe1` by
    (drule_all (REWRITE_RULE [CL_Cached_Yields_def] CL_Cached_checkRecordC_push) >> simp []) >>
  TRY (first_assum (fn ih => (drule_all ih >> simp [] >> NO_TAC))) >>
  `CL_Cached_PushChain fe1.env fe1` by
    metis_tac [record_chain_ok, CL_Cached_PushChain_self, CL_Cached_PushChain_canon] >>
  `CL_Cached_PushChain fe1.env (SND out)` by
    (drule CL_Cached_declsRun_chain >>
     disch_then (qspec_then `fe1.env` mp_tac) >> simp []) >>
  drule_all record_head_reads >> simp []
QED
