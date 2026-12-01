Theory CL3_Verify_Inductives_BlockInv_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Prelude CLT3_Prelude CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Name CLT_Kernel_CoreDefs CLT_Kernel_PropWhen
  CLT3_Kernel_Inductives_BlockInstall CLT_Kernel_Expr CLT3_Kernel_ExprOps CLT_Kernel_ExprOps CLT3_Kernel_Error
  CLT3_Kernel_Env CLT3_Kernel_Install CLT3_Kernel_FEnv CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_BlockTail CLT3_Kernel_Inductives_StreamRecs
  CL3_Kernel_Install_1 CL3_Kernel_Inductives_StructParts_1 CL3_Kernel_Inductives_BlockInstall_1
  CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_BlockTail_1 CL3_Kernel_Inductives_StreamRecs_1
  CL3_Verify_Inductives_BlockInv_1 CL3_Verify_Inductives_BlockInv_2 CL3_Verify_Inductives_BlockInv_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.blockCapsAt_congr  Verify_Inductives_BlockInv.lean:528 *)
Theorem CL_blockCapsAt_congr:
  !(p:CL_BlockShape) (q:CL_BlockShape).
    p.nP = q.nP ==>
    CL_BlockShape_memberNames p = CL_BlockShape_memberNames q ==>
    MAP (\(x:CL_MemberShape). x.ctors) p.members = MAP (\(x:CL_MemberShape). x.ctors) q.members ==>
    MAP (\(x:CL_MemberShape). x.nIdx) p.members = MAP (\(x:CL_MemberShape). x.nIdx) q.members ==>
    MAP (\(x:CL_MemberShape). x.declared) p.members = MAP (\(x:CL_MemberShape). x.declared) q.members ==>
    (!(mi:num) (isRec:bool). CL_blockCapsAt p mi isRec = CL_blockCapsAt q mi isRec)
Proof
  rpt strip_tac >>
  let val lem = ISPEC ``CL_instInhabitedMemberShape`` CL_getD_map_congr
  in
    qpat_assum `MAP (\x:CL_MemberShape. x.ctors) _ = _` (assume_tac o BETA_RULE o MATCH_MP lem) >>
    qpat_assum `MAP (\x:CL_MemberShape. x.nIdx) _ = _` (assume_tac o BETA_RULE o MATCH_MP lem) >>
    qpat_assum `MAP (\x:CL_MemberShape. x.declared) _ = _` (assume_tac o BETA_RULE o MATCH_MP lem)
  end >>
  asm_simp_tac std_ss [CL_blockCapsAt_def]
QED

(* Lean: ConLeche.blockRecs_congr  Verify_Inductives_BlockInv.lean:537 *)
Theorem CL_blockRecs_congr:
  !(p:CL_BlockShape) (q:CL_BlockShape).
    CL_BlockShape_k p = CL_BlockShape_k q ==> (!(l:CL_RecShape list). CL_blockRecs p l = CL_blockRecs q l)
Proof
  rpt gen_tac >> strip_tac >>
  Induct >> simp [CL_blockRecs_def, CL_recFire_def]
QED

(* Lean: ConLeche.blockTables_congr  Verify_Inductives_BlockInv.lean:546 *)
Theorem CL_blockTables_congr:
  !(p:CL_BlockShape) (q:CL_BlockShape).
    p.nP = q.nP ==>
    CL_BlockShape_lps p = CL_BlockShape_lps q ==>
    (!(l:CL_MemberShape list) (l':CL_MemberShape list).
       MAP (\(x:CL_MemberShape). x.declared) l = MAP (\(x:CL_MemberShape). x.declared) l' ==>
       MAP (\(x:CL_MemberShape). x.ctors) l = MAP (\(x:CL_MemberShape). x.ctors) l' ==>
       MAP (\(x:CL_MemberShape). x.nIdx) l = MAP (\(x:CL_MemberShape). x.nIdx) l' ==>
       CL_blockTables p l = CL_blockTables q l')
Proof
  rpt gen_tac >> strip_tac >> strip_tac >>
  Induct >> Cases_on `l'` >> simp [CL_blockTables_def] >>
  rpt strip_tac >>
  `CL_MemberShape_structCtorQ h = CL_MemberShape_structCtorQ h'` by
    asm_simp_tac std_ss [CL_MemberShape_structCtorQ_def] >>
  `CL_blockTables p l = CL_blockTables q t` by
    (first_x_assum (qspec_then `t` mp_tac) >> simp []) >>
  asm_simp_tac std_ss []
QED

(* Lean: ConLeche.blockInstall_reduced  Verify_Inductives_BlockInv.lean:560 *)
Theorem CL_blockInstall_reduced:
  !(FF:num) (env:CL_Env) (p0:CL_BlockShape) (ms:CL_MemberShape list).
    (!(m:CL_MemberShape). MEM m p0.members ==> m.declared = m.cvT) ==>
    CL_reduceMembers_CheckM (CL_fueledOps CL_CheckMode_verified FF) env p0.nP p0.members = CL_Except_ok ms ==>
    CL_blockConstants
      (<| members := ms ; recs := p0.recs ; nP := p0.nP ; elim := p0.elim ; resSort := p0.resSort ; large := p0.large ; isProp := p0.isProp |> : CL_BlockShape) =
      CL_blockConstants p0 /\
    CL_blockTables
      (<| members := ms ; recs := p0.recs ; nP := p0.nP ; elim := p0.elim ; resSort := p0.resSort ; large := p0.large ; isProp := p0.isProp |> : CL_BlockShape)
      ms =
      CL_blockTables p0 p0.members
Proof
  rpt gen_tac >> rpt disch_tac >>
  drule_all CL_reduceMembers_inv >> strip_tac >>
  qabbrev_tac `p1 =
    (<| members := ms; recs := p0.recs; nP := p0.nP; elim := p0.elim;
        resSort := p0.resSort; large := p0.large; isProp := p0.isProp |> : CL_BlockShape)` >>
  `p1.members = ms /\ p1.nP = p0.nP /\ p1.recs = p0.recs` by simp [Abbr `p1`] >>
  `CL_BlockShape_memberNames p1 = CL_BlockShape_memberNames p0` by
    asm_simp_tac std_ss [CL_BlockShape_memberNames_def] >>
  `!i r. CL_blockCapsAt p1 i r = CL_blockCapsAt p0 i r` by
    (qspecl_then [`p1`, `p0`] mp_tac CL_blockCapsAt_congr >> asm_simp_tac std_ss []) >>
  `CL_BlockShape_k p1 = CL_BlockShape_k p0` by
    (qpat_assum `MAP (\x:CL_MemberShape. x.declared) ms = _`
      (mp_tac o AP_TERM ``LENGTH : CL_ConstantVal list -> num``) >>
     simp [CL_BlockShape_k_def]) >>
  `CL_BlockShape_lps p1 = CL_BlockShape_lps p0` by
    (simp [CL_BlockShape_lps_def] >>
     Cases_on `ms` >> Cases_on `p0.members` >>
     fs [CL_List_headQ_def, CL_Option_getD_def] >> metis_tac [CL_MemberAt_def]) >>
  `CL_blockIsRec p1 = CL_blockIsRec p0` by
    (asm_simp_tac std_ss [CL_blockIsRec_def] >>
     PURE_ONCE_REWRITE_TAC [GSYM (BETA_RULE (Q.ISPECL
       [`(\cs. EXISTS (\c:CL_ConstantVal # num.
          CL_Expr_piDomsMentionAny (CL_BlockShape_memberNames p0) (FST c).type) cs)`,
        `(\m:CL_MemberShape. m.ctors)`] EXISTS_MAP))] >>
     asm_simp_tac std_ss []) >>
  `CL_BlockShape_ctorGroups p1 = CL_BlockShape_ctorGroups p0` by
    (let val zip_ctors = GEN_ALL (BETA_RULE (Q.ISPECL
       [`l:CL_MemberShape list`, `(\m:CL_MemberShape. m.cvT.name)`,
        `(\m:CL_MemberShape. m.ctors)`] ZIP_MAP_MAP))
     in asm_simp_tac std_ss [CL_BlockShape_ctorGroups_def, GSYM zip_ctors] end) >>
  conj_tac
  >- (drule CL_blockRecs_congr >> strip_tac >>
      asm_simp_tac std_ss [CL_blockConstants_def, CL_blockFormers_def, CL_blockCtors_def]) >>
  qspecl_then [`p1`, `p0`] mp_tac CL_blockTables_congr >> asm_simp_tac std_ss []
QED

(* Lean: ConLeche.checkBlockTail_inv  Verify_Inductives_BlockInv.lean:618 *)
Theorem CL_checkBlockTail_inv:
  !(mode:CL_CheckMode) (block:CL_ConstantInfo list) (q:CL_Env CL_BlockPass) (Q:CL_ProjTable list) (FF:num).
    CL_checkBlockTail_CheckM (CL_fueledOps mode FF) block q Q = CL_Except_ok () ==>
    (?(isorts:CL_Level list list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
       CL_BlockIdxSortsRun mode FF q.env1 q.p q.p.members isorts /\
       CL_checkBlockRec_CheckM (CL_fueledOps mode FF)
         (CL_consBlockCtors q.p.nP (CL_BlockShape_ctorGroups q.p) q.env1)
         q.p
         (CL_blockNestedBit q.p q.kinds)
         q.params
         q.tbl
         q.rd
         q.cls
         block =
         CL_Except_ok out /\
       CL_streamKCheck_CheckM q.p q.p.recs out = CL_Except_ok () /\
       CL_streamRecsCheck_CheckM (CL_fueledOps mode FF)
         (CL_mkFEnv
            (CL_consBlockRecsT q.p 0 out (CL_consBlockCtors q.p.nP (CL_BlockShape_ctorGroups q.p) q.env1)))
         q.p.recs
         out =
         CL_Except_ok () /\
       CL_checkBlockTables_CheckM (CL_consBlockCtors q.p.nP (CL_BlockShape_ctorGroups q.p) q.env1) Q =
         CL_Except_ok ())
Proof
  rpt gen_tac >>
  simp [CL_checkBlockTail_CheckM_def, CL_Except_bind_ok] >>
  strip_tac >> drule CL_checkBlockIdxSorts_inv >>
  strip_tac >> metis_tac []
QED
