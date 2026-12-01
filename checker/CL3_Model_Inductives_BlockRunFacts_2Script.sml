Theory CL3_Model_Inductives_BlockRunFacts_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Term_Syntax CLT_Kernel_Level CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_Expr CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_Kernel_Basis_Names CL3_Verify_Inductives_BlockShapeInv_1 CL3_Verify_Inductives_BlockShapeInv_2
  CL3_Verify_Inductives_BlockShapeInv_3 CL3_Verify_Inductives_BlockInv_1 CL3_Verify_Inductives_BlockInv_2
  CL3_Verify_Inductives_BlockInv_3 CL3_Verify_Inductives_BlockInv_4 CL3_Semantics_Inductives_DeclBlock_1
  CL3_Semantics_Inductives_DeclBlock_2 CL3_Model_Inductives_DeclBlockStep_1 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_RunEnv_1
  CL3_Model_Inductives_RunEnv_2 CL3_Model_Inductives_RunEnv_3 CL3_Kernel_CheckerBase_1
  CL3_Kernel_Inductives_BlockTail_1 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4
  CL3_Model_Cover_5 CL3_Model_Inductives_BlockRunFacts_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.declBlock  Model_Inductives_BlockRunFacts.lean:126 *)
Theorem CL_Model_declBlock:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env:CL_Env) (env2:CL_Env) (block:CL_ConstantInfo list) (nPd:num) (p0:CL_BlockShape) (mp:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L env (FST mp) /\ CL_Model_EnvModelM L env (FST mp) (SND mp) ==>
       CL_readBlock nPd block = CL_Except_ok p0 ==>
       (!(c:CL_ConstantInfo). MEM c block ==> ~MEM (CL_ConstantInfo_name c) CL_reservedBasisNames) ==>
       CL_Semantics_BlockRun FF env block p0 env2 ==>
       CL_Model_LfpCover L env (SND mp) [] ==>
       CL_Model_NatFacts env ==>
       (?(mp':(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
          (CL_Model_EnvModel L env2 (FST mp') /\ CL_Model_EnvModelM L env2 (FST mp') (SND mp')) /\
          CL_Model_LfpCover L env2 (SND mp') [] /\
          (!(n:CL_Name). IS_SOME (CL_Env_findQ env n) ==> FST mp' n = FST mp n)) /\
       CL_Model_NatFacts env2)
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> rpt (disch_then strip_assume_tac) >>
  conj_tac >| [ALL_TAC, metis_tac [CL_Model_natFacts_block]] >>
  imp_res_tac CL_readBlock_declared >>
  imp_res_tac CL_readBlock_names >>
  `p0.members <> [] /\
   (!m. MEM m p0.members ==> m.cvT.levelParams = CL_BlockShape_lps p0) /\
   (!c. MEM c (CL_BlockShape_allCtors p0) ==> (FST c).levelParams = CL_BlockShape_lps p0)` by
    (drule CL_readBlock_inv >> simp [CL_BlockShapeOk_def]) >>
  qpat_x_assum `CL_Semantics_BlockRun _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Semantics_BlockRun_def]) >>
  imp_res_tac CL_reduceMembers_inv >>
  `!m. MEM m ms ==> m.cvT.levelParams = CL_BlockShape_lps p0` by
    (rpt strip_tac >>
     `MEM (m.declared) (MAP (\(x:CL_MemberShape). x.declared) p0.members)` by
       (qpat_x_assum `MAP (\x. x.declared) ms = _` (ONCE_REWRITE_TAC o single o GSYM) >>
        simp [MEM_MAP] >> metis_tac []) >>
     qpat_x_assum `MEM _ (MAP _ _)` (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM_MAP]) >>
     `m.cvT.levelParams = m.declared.levelParams` by
       metis_tac [CL_MemberAt_def] >>
     metis_tac []) >>
  qabbrev_tac `p1 = (<| members := ms ; recs := p0.recs ; nP := p0.nP ; elim := p0.elim ; resSort := p0.resSort ; large := p0.large ; isProp := p0.isProp |> : CL_BlockShape)` >>
  `p1.members = ms /\ p1.recs = p0.recs /\ p1.nP = p0.nP` by
    simp [Abbr `p1`] >>
  `CL_BlockShape_lps p1 = CL_BlockShape_lps p0` by
    (Cases_on `ms` >-
       gvs [MAP_EQ_NIL] >>
     `CL_BlockShape_lps p1 = h.cvT.levelParams` by
       simp [CL_BlockShape_lps_def, CL_List_headQ_def, CL_Option_getD_def] >>
     metis_tac [MEM]) >>
  `CL_BlockShape_allCtors p1 = CL_BlockShape_allCtors p0` by
    simp [CL_BlockShape_allCtors_def] >>
  `!m:CL_MemberShape. MEM m ms ==> ~MEM m.cvT.name CL_reservedBasisNames` by
    (rpt strip_tac >>
     `MEM m.cvT.name (MAP (\(x:CL_MemberShape). x.cvT.name) p0.members)` by
       (qpat_x_assum `MAP (\x. x.cvT.name) ms = _` (ONCE_REWRITE_TAC o single o GSYM) >>
        simp [MEM_MAP] >> metis_tac []) >>
     qpat_x_assum `MEM _ (MAP _ _)` (strip_assume_tac o SIMP_RULE (srw_ss()) [MEM_MAP]) >>
     metis_tac []) >>
  qpat_x_assum `CL_SetTheory L` (fn h =>
    irule (Q.SPECL [`FF`, `env`, `env2`, `block`, `p1`, `mp`]
      (MATCH_MP CL_Model_declBlockAt h))) >>
  simp [] >> rpt conj_tac >> TRY (simp [Abbr `p1`]) >> metis_tac []
QED
