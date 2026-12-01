Theory CL3_Model_Inductives_BlockRecData_11
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Prelude CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env CL_Kernel_ExprOps_1 CLT_Verify_Denote CLT_Verify_Denote_Lemmas
  CLT3_Kernel_Inductives_BlockShape CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2
  CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4 CL3_Model_Inductives_BlockStageRec_1
  CL3_Model_Inductives_BlockStageRec_2 CL3_Model_Inductives_BlockStageRec_3
  CL3_Model_Inductives_BlockStageRec_4 CL3_Model_Inductives_BlockStageRec_5
  CL3_Model_Inductives_BlockStageRec_6 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3
  CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10
Libs intLib wordsLib dep_rewrite

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.readOpenedDoms_eq  Model_Inductives_BlockRecData.lean:1257 *)
Theorem CL_Model_readOpenedDoms_eq:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (envC:CL_Env) (psi:CL_Name -> num) (fvs:CL_Expr list) (pps:CL_Term_Term list) (dpt:num).
    LENGTH fvs = LENGTH pps ==>
    (!(i:num) (x:CL_Expr).
       oEL i fvs = SOME x ==>
       (?(pd:CL_Term_Term).
          oEL i pps = SOME pd /\ CL_Verify_denote acval envC psi (dpt + i) (CL_Expr_fvarTypeD x) = SOME pd)) ==>
    CL_Model_readOpenedDoms acval envC psi dpt fvs = pps
Proof
  ntac 3 gen_tac >> Induct_on `fvs` >> Cases_on `pps` >>
  simp [CL_Model_readOpenedDoms_def] >> rpt strip_tac
  >- (qpat_x_assum `!i x. _` (qspecl_then [`0`,`h'`] mp_tac) >>
      simp [oEL_def, CL_Option_getD_def])
  >> first_x_assum irule >> rpt strip_tac
  >> qpat_x_assum `!i x. _` (qspecl_then [`SUC i`,`x`] mp_tac)
  >> fs [oEL_def, ADD_CLAUSES, GSYM ADD1]
QED

(* Lean: ConLeche.Model.DenoteSpine.getD_eq  Model_Inductives_BlockRecData.lean:1307 *)
Theorem CL_Model_DenoteSpine_getD_eq:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (d:num) (ass:CL_Expr list) (vs:CL_Term_Term list).
    CL_Verify_DenoteSpine acval env phi d ass vs ==>
    MAP (\(e:CL_Expr). CL_Option_getD (CL_Verify_denote acval env phi d e) CL_Term_instInhabitedTerm) ass =
      vs
Proof
  ntac 4 gen_tac >> ho_match_mp_tac CL_Verify_DenoteSpine_ind >>
  simp [CL_Option_getD_def]
QED

Triviality blockRec_find_cons:
  !env c n.
    CL_Env_findQ <|consts := c :: env.consts; tables := env.tables|> n =
    if CL_ConstantInfo_name c = n then SOME c else CL_Env_findQ env n
Proof
  simp [CL_Env_findQ_def, FIND_thm]
QED

Triviality blockRec_find_skip:
  !R q rs n m env.
    (!r. MEM r rs ==> n <> (FST r).name) ==>
    CL_Env_findQ (CL_consBlockRecsR R q m rs env) n = CL_Env_findQ env n
Proof
  ntac 2 gen_tac >> Induct_on `rs` >> simp [CL_consBlockRecsR_def] >>
  rpt strip_tac >>
  `n <> (FST h).name` by
    (qpat_x_assum `!r. r = h \/ MEM r rs ==> _` (qspec_then `h` mp_tac) >> simp []) >>
  `!r. MEM r rs ==> n <> (FST r).name` by
    (rpt strip_tac >> qpat_x_assum `!x. x = h \/ MEM x rs ==> _`
       (qspec_then `r` mp_tac) >> simp []) >>
  qpat_x_assum `!n m env. _` (fn ih => DEP_REWRITE_TAC [ih]) >>
  simp [blockRec_find_cons, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.Model.find?_consBlockRecsR_at  Model_Inductives_BlockRecData.lean:1343 *)
Theorem CL_Model_findQ_consBlockRecsR_at:
  !(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (q:CL_BlockShape) (m:num) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (env:CL_Env).
    ALL_DISTINCT
      (MAP (\(x:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))). (FST x).name) rs) ==>
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==> CL_Env_findQ env (FST r).name = NONE) ==>
    (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       oEL j rs = SOME r ==>
       CL_Env_findQ (CL_consBlockRecsR R q m rs env) (FST r).name =
         SOME
           (CL_ConstantInfo_recInfo (FST r) (CL_BlockShape_majorIdxAt q (m + j))
              (CL_BlockShape_rulePrefixAt q (m + j))
              (FST (R (m + j) r))
              (SND (R (m + j) r))))
Proof
  ntac 2 gen_tac >> Induct_on `rs` >- simp [oEL_def] >>
  simp [oEL_def, ALL_DISTINCT] >> rpt gen_tac >> strip_tac >> strip_tac >>
  `!x. MEM x rs ==> (FST h).name <> (FST x).name` by
    (gen_tac >> disch_tac >> disch_tac >>
     qpat_x_assum `~MEM _ _` mp_tac >> simp [MEM_MAP] >>
     qexists_tac `x` >> simp []) >>
  Cases_on `j` >> fs []
  >- (REWRITE_TAC [Once CL_consBlockRecsR_def] >>
      DEP_REWRITE_TAC [blockRec_find_skip] >>
      simp [blockRec_find_cons, CL_ConstantInfo_name_def,
            CL_ConstantInfo_toConstantVal_def])
  >> rpt strip_tac >> REWRITE_TAC [Once CL_consBlockRecsR_def]
  >> qmatch_goalsub_abbrev_tac `CL_consBlockRecsR R q _ rs env1`
  >> `!x. MEM x rs ==> CL_Env_findQ env1 (FST x).name = NONE` by
       (rw [Abbr `env1`, blockRec_find_cons, CL_ConstantInfo_name_def,
            CL_ConstantInfo_toConstantVal_def] >>
        qpat_x_assum `!r. r = h \/ MEM r rs ==> _` (qspec_then `x` mp_tac) >>
        simp [])
  >> qpat_x_assum `!k e. _` (qspecl_then [`m + 1`,`env1`] mp_tac)
  >> impl_tac >- first_assum ACCEPT_TAC
  >> disch_then (qspecl_then [`n`,`r`] mp_tac)
  >> simp [ADD_CLAUSES, GSYM ADD1]
QED
