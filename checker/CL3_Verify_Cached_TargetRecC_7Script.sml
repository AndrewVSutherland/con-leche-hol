Theory CL3_Verify_Cached_TargetRecC_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_FEnv
  CLT_Kernel_Name CLT3_Kernel_Inductives_SumInstall CL3_Kernel_Inductives_RecCheck_1
  CL3_Kernel_Inductives_BlockTail_1 CL3_Verify_CheckerF_1 CL3_Verify_CheckerF_2 CL3_Verify_CheckerF_3
  CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Verify_Inductives_BlockWF_1
  CL3_Verify_Inductives_BlockWF_2 CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2
  CL3_Verify_Inductives_DirectInv_3 CL3_Verify_Cached_TargetRecC_1 CL3_Verify_Cached_TargetRecC_2
  CL3_Verify_Cached_TargetRecC_3 CL3_Verify_Cached_TargetRecC_4 CL3_Verify_Cached_TargetRecC_5
  CL3_Verify_Cached_TargetRecC_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.consBlockRecsT_tables  Verify_Cached_TargetRecC.lean:242 *)
Theorem CL_Cached_consBlockRecsT_tables:
  !(q:CL_BlockShape) (m:num) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (env:CL_Env).
    (CL_consBlockRecsT q m out env).tables = env.tables
Proof
  rpt gen_tac >> qid_spec_tac `env` >> qid_spec_tac `m` >>
  Induct_on `out` >> simp [CL_consBlockRecsT_def] >>
  rpt gen_tac >> rename1 `CL_consBlockRecsT _ _ (hd::_) _` >> PairCases_on `hd` >> simp [CL_consBlockRecsT_def]
QED

Theorem targetRec_push_mkFEnv[local]:
  !env ci. CL_FEnv_push (CL_mkFEnv env) ci =
    CL_mkFEnv <|consts := ci :: env.consts; tables := env.tables|>
Proof
  rpt gen_tac >> qmatch_abbrev_tac `xx = yy` >>
  `CL_FEnv_ok xx /\ CL_FEnv_ok yy` by
    simp [Abbr `xx`, Abbr `yy`, CL_FEnv_ok_push, CL_FEnv_ok_mkFEnv] >>
  `xx.env = yy.env /\ xx.idx = yy.idx /\ xx.base = yy.base /\
   xx.ovl = yy.ovl /\ xx.tbls = yy.tbls` by
    simp [Abbr `xx`, Abbr `yy`, CL_mkFEnv_def, CL_FEnv_push_def,
          CL_FEnv_ofParts_def, CL_mkIdxGo_def] >>
  simp [CL_FEnv_component_equality] >> fs [CL_FEnv_ok_def]
QED

(* Lean: ConLeche.Cached.pushAll_blockRecInfosTF_mkFEnv  Verify_Cached_TargetRecC.lean:257 *)
Theorem CL_Cached_pushAll_blockRecInfosTF_mkFEnv:
  !(p:CL_BlockShape) (m:num) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (env:CL_Env).
    CL_FEnv_pushAll (CL_blockRecInfosTF p m out) (CL_mkFEnv env) = CL_mkFEnv (CL_consBlockRecsT p m out env)
Proof
  rpt gen_tac >> qid_spec_tac `env` >> qid_spec_tac `m` >>
  Induct_on `out` >> simp [CL_blockRecInfosTF_def, CL_FEnv_pushAll_def, CL_consBlockRecsT_def] >>
  rpt gen_tac >> rename1 `CL_consBlockRecsT _ _ (hd::_) _` >> PairCases_on `hd` >>
  simp [CL_blockRecInfosTF_def, CL_FEnv_pushAll_def, CL_consBlockRecsT_def, targetRec_push_mkFEnv]
QED

(* Lean: ConLeche.Cached.find?_consBlockRecsT_le  Verify_Cached_TargetRecC.lean:269 *)
Theorem CL_Cached_findQ_consBlockRecsT_le:
  !(q:CL_BlockShape) (m:num) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (env:CL_Env) (n:CL_Name).
    IS_SOME (CL_Env_findQ env n) ==> IS_SOME (CL_Env_findQ (CL_consBlockRecsT q m out env) n)
Proof
  rpt gen_tac >> qid_spec_tac `n` >> qid_spec_tac `env` >> qid_spec_tac `m` >>
  Induct_on `out` >> simp [CL_consBlockRecsT_def] >>
  rpt gen_tac >> rename1 `CL_consBlockRecsT _ _ (hd::_) _` >> PairCases_on `hd` >> simp [CL_consBlockRecsT_def] >>
  disch_tac >> first_x_assum irule >>
  gvs [CL_Env_findQ_def, FIND_thm] >> IF_CASES_TAC >> gvs []
QED

(* Lean: ConLeche.Cached.find?_consBlockRecsT_of_bare  Verify_Cached_TargetRecC.lean:280 *)
Theorem CL_Cached_findQ_consBlockRecsT_of_bare:
  !(q:CL_BlockShape) (m:num) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (envA:CL_Env) (envB:CL_Env).
    (!(n:CL_Name). IS_SOME (CL_Env_findQ envA n) ==> IS_SOME (CL_Env_findQ envB n)) ==>
    (!(n:CL_Name).
       IS_SOME
         (CL_Env_findQ
            (CL_consBlockRecsBare q m
               (MAP (\(t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)). (FST t, (FST (SND t)).nIdx)) out)
               envA)
            n) ==>
       IS_SOME (CL_Env_findQ (CL_consBlockRecsT q m out envB) n))
Proof
  rpt gen_tac >> qid_spec_tac `envB` >> qid_spec_tac `envA` >> qid_spec_tac `m` >>
  Induct_on `out` >> simp [CL_consBlockRecsBare_def, CL_consBlockRecsT_def] >>
  rpt gen_tac >> rename1 `CL_consBlockRecsT _ _ (hd::_) _` >> PairCases_on `hd` >> simp [CL_consBlockRecsBare_def, CL_consBlockRecsT_def] >>
  rpt gen_tac >> disch_tac >> first_x_assum match_mp_tac >>
  gen_tac >>
  gvs [CL_Env_findQ_def, FIND_thm, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def] >>
  IF_CASES_TAC >> gvs []
QED

(* Lean: ConLeche.Cached.mem_consBlockRecsT  Verify_Cached_TargetRecC.lean:294 *)
Theorem CL_Cached_mem_consBlockRecsT:
  !(q:CL_BlockShape) (m:num) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (env:CL_Env) (c:CL_ConstantInfo).
    MEM c (CL_consBlockRecsT q m out env).consts ==>
    MEM c env.consts \/
    (?(i:num) (t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       oEL i out = SOME t /\
       c =
         CL_ConstantInfo_recInfo (FST t) (CL_BlockShape_majorIdxAt q (m + i))
           (CL_BlockShape_rulePrefixAt q (m + i))
           (CL_recKExpected q (FST (SND t)))
           (CL_generatedRules (CL_BlockShape_rulePrefixAt q (m + i)) (FST (SND t)) (SND (SND t))))
Proof
  rpt gen_tac >> qid_spec_tac `c` >> qid_spec_tac `env` >> qid_spec_tac `m` >>
  Induct_on `out` >> simp [CL_consBlockRecsT_def] >>
  rpt gen_tac >> rename1 `CL_consBlockRecsT _ _ (hd::_) _` >> PairCases_on `hd` >> simp [CL_consBlockRecsT_def] >>
  rpt gen_tac >> disch_tac >> first_x_assum drule >> simp [] >>
  disch_then (DISJ_CASES_THEN strip_assume_tac)
  >- (gvs [] >> disj2_tac >> qexists_tac `0` >> simp [oEL_def])
  >- simp []
  >- (disj2_tac >> qexistsl_tac [`SUC i`, `t`] >>
      `m + SUC i = (m + 1) + i` by decide_tac >>
      simp [oEL_def])
QED

Theorem targetRec_sumRules_getElem[local]:
  !rhss cs rl. MEM rl (CL_sumRules cs rhss) ==>
    ?i rhs ctor. oEL i rhss = SOME rhs /\ oEL i cs = SOME ctor /\
                 rl.rhs = rhs /\ rl.nfields = SND ctor
Proof
  Induct_on `rhss` >> simp [CL_sumRules_def] >>
  gen_tac >> Cases_on `cs` >> simp [CL_sumRules_def] >>
  rpt gen_tac >> strip_tac
  >- (gvs [] >> qexists_tac `0` >> simp [oEL_def])
  >- (first_x_assum drule >> strip_tac >>
      qexists_tac `SUC i` >> gvs [oEL_def])
QED

(* Lean: ConLeche.Cached.generatedRules_getElem  Verify_Cached_TargetRecC.lean:312 *)
Theorem CL_Cached_generatedRules_getElem:
  !(rP:num) (M:CL_TargetMajor) (rhss:CL_Expr list) (rl:CL_RecRule).
    MEM rl (CL_generatedRules rP M rhss) ==>
    (?(j:num) (rhs:CL_Expr) (ctor:CL_ConstantVal # num).
       oEL j rhss = SOME rhs /\ oEL j M.ctors = SOME ctor /\ rl.rhs = rhs /\ rl.nfields = SND ctor)
Proof
  rpt gen_tac >> Cases_on `M.member` >>
  simp [CL_generatedRules_def, MEM_MAP] >> strip_tac >> gvs [] >>
  metis_tac [targetRec_sumRules_getElem]
QED
