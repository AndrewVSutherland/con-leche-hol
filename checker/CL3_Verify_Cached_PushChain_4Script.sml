Theory CL3_Verify_Cached_PushChain_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Name CLT_Kernel_Env CL_Kernel_Name_1 CLT_Kernel_Expr
  CLT3_Kernel_Env CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_Positivity
  CLT3_Kernel_Inductives_RecCheck CLT3_Cached_IndRec CLT3_Kernel_FEnv CLT3_Kernel_Install
  CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Error CLT3_Cached_IndTail CLT3_Cached_StateC
  CLT3_Kernel_Inductives_BlockTail CLT3_Kernel_Inductives_StreamRecs CLT3_Cached_IndBlock CLT3_Cached_CheckerC CLT3_Cached_IndPass CLT3_Prelude
  CL3_Verify_Cached_DeclPushes_1 CL3_Verify_Cached_DeclPushes_2 CL3_Verify_Cached_DeclPushes_3
  CL3_Verify_Cached_DeclPushes_4 CL3_Verify_Cached_DeclPushes_5 CL3_Kernel_Inductives_BlockInstall_1
  CL3_Kernel_Install_1 CL3_Verify_Cached_PushChain_1 CL3_Verify_Cached_PushChain_2
  CL3_Verify_Cached_PushChain_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.blockRecNameSetOk_nodup  Verify_Cached_PushChain.lean:329 *)
Theorem CL_Cached_blockRecNameSetOk_nodup:
  !(p:CL_BlockShape).
    CL_blockRecNameSetOk p ==>
    ALL_DISTINCT (MAP (\(x:CL_MemberShape). x.cvT.name) p.members) ==>
    ALL_DISTINCT (MAP (\(x:CL_RecShape). x.cvR.name) p.recs)
Proof
  simp [CL_blockRecNameSetOk_def, EVERY_MEM] >> rpt strip_tac >>
  irule CL_Cached_nodup_of_covering >>
  qexists_tac `MAP (\ms:CL_MemberShape. CL_Name_str ms.cvT.name (CL_Str "rec")) p.members` >>
  simp [] >>
  `ALL_DISTINCT (MAP (\n. CL_Name_str n (CL_Str "rec"))
     (MAP (\ms:CL_MemberShape. ms.cvT.name) p.members))`
    by (irule ALL_DISTINCT_MAP_INJ >> simp []) >>
  fs [MAP_MAP_o, o_DEF]
QED

(* The initial checks give freshness even without an invariant on the literal flags. *)
Theorem targetRecPins_run_distinct:
  CL_targetRecPins p block s = CL_Except_ok (v,s') ==>
  ALL_DISTINCT (MAP (\(r:CL_RecShape). r.cvR.name) p.recs)
Proof
  Cases_on `ALL_DISTINCT (MAP (\(r:CL_RecShape). r.cvR.name) p.recs)` >>
  fs [CL_targetRecPins_def, CL_StateT_if_apply, CL_StateT_bind_ok, CL_StateT_throw_apply] >>
  rpt (IF_CASES_TAC >> fs [CL_StateT_if_apply, CL_StateT_bind_ok, CL_StateT_throw_apply])
QED

Theorem checkConstantValC_run_fresh:
  CL_Cached_checkConstantValC mode fe cv a b c s = CL_Except_ok (v,s') ==>
  CL_FEnv_findQ fe cv.name = NONE
Proof
  Cases_on `CL_FEnv_findQ fe cv.name` >>
  simp [CL_Cached_checkConstantValC_def, CL_StateT_bind_ok, CL_StateT_throw_apply]
QED

Theorem classStreamRecsC_run_fresh:
  !rs s v s'. CL_Cached_classStreamRecsC mode fe rs s = CL_Except_ok (v,s') ==>
  !rc. MEM rc rs ==> CL_FEnv_findQ fe rc.cvR.name = NONE
Proof
  Induct >> simp [CL_Cached_classStreamRecsC_def, CL_StateT_bind_ok] >>
  metis_tac [checkConstantValC_run_fresh]
QED

Theorem genRecCheckC_run_fresh:
  CL_Cached_genRecCheckC mode fe p nested params tbl rd Ms0 block s = CL_Except_ok (v,s') ==>
  ALL_DISTINCT (MAP (\(r:CL_RecShape). r.cvR.name) p.recs) /\
  !rc. MEM rc p.recs ==> CL_FEnv_findQ fe rc.cvR.name = NONE
Proof
  simp [CL_Cached_genRecCheckC_def, Once CL_StateT_bind_ok] >>
  strip_tac >> conj_tac
  >- (drule targetRecPins_run_distinct >> simp [])
  >> qpat_x_assum `CL_StateT_bind (CL_Cached_classStreamRecsC _ _ _) _ _ = _` mp_tac >>
  simp [Once CL_StateT_bind_ok] >> strip_tac >>
  drule classStreamRecsC_run_fresh >> simp []
QED

(* Lean: ConLeche.Cached.genRecCheck_recFresh  Verify_Cached_PushChain.lean:347 *)
Theorem CL_Cached_genRecCheck_recFresh:
  !(mode:CL_CheckMode) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (nested:bool) (params:CL_Expr list) (tbl:CL_NestCtorNf list) (rd:CL_ClassRead) (Ms0:CL_TargetMajor list) (block:CL_ConstantInfo list).
       CL_Cached_Yields (CL_Cached_genRecCheckC mode fe p nested params tbl rd Ms0 block)
         (\(x:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
            ALL_DISTINCT (MAP (\(x1:CL_RecShape). x1.cvR.name) p.recs) /\
            (!(rc:CL_RecShape). MEM rc p.recs ==> CL_FEnv_findQ fe rc.cvR.name = NONE)))
Proof
  rw [CL_Cached_Yields_def] >> drule genRecCheckC_run_fresh >> simp []
QED

(* Lean: ConLeche.Cached.PushChain.pushAll  Verify_Cached_PushChain.lean:363 *)
Theorem CL_Cached_PushChain_pushAll:
  !(env:CL_Env) (L:CL_ConstantInfo list) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    CL_Cached_PushChain env fe ==>
    CL_Cached_FreshNames fe.env (MAP (\(x:CL_ConstantInfo). CL_ConstantInfo_name x) L) ==>
    CL_Cached_PushChain env (CL_FEnv_pushAll L fe)
Proof
  gen_tac >> Induct >> simp [CL_FEnv_pushAll_def, ETA_THM] >> rpt strip_tac >>
  `CL_FEnv_findQ fe (CL_ConstantInfo_name h) = NONE`
    by (drule_all CL_Cached_PushChain_findQ >>
        simp [] >> fs [CL_Cached_FreshNames_def]) >>
  `CL_Cached_PushChain env (CL_FEnv_push fe h)` by metis_tac [CL_Cached_PushChain_push] >>
  `CL_Cached_FreshNames (CL_FEnv_push fe h).env (MAP CL_ConstantInfo_name L)`
    by (simp [CL_FEnv_push_def] >>
        qspecl_then [`fe.env`, `h`, `MAP CL_ConstantInfo_name L`] mp_tac CL_Cached_FreshNames_step >>
        simp []) >>
  metis_tac [CL_FEnv_ok_push]
QED

(* Lean: ConLeche.Cached.PushChain.pushTables  Verify_Cached_PushChain.lean:373 *)
Theorem CL_Cached_PushChain_pushTables:
  !(env:CL_Env) (Q:CL_ProjTable list) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    CL_Cached_PushChain env fe ==>
    (!(t:CL_ProjTable). MEM t Q ==> CL_Env_findQ env t.structName = NONE) ==>
    CL_Cached_PushChain env (CL_FEnv_pushTables Q fe)
Proof
  gen_tac >> Induct >> simp [CL_FEnv_pushTables_def, ETA_THM] >>
  metis_tac [CL_FEnv_ok_pushTable, CL_Cached_PushChain_pushTable]
QED

Theorem blockFormers_zip_names:
  !l i p isRec.
    MAP CL_ConstantInfo_name
      (MAP (\x. CL_ConstantInfo_indInfo (FST x) (CL_blockCapsAt p (SND x) isRec)) (CL_List_zipIdx l i)) =
    MAP (\(x:CL_ConstantVal). x.name) l
Proof
  Induct >> simp [CL_List_zipIdx_def, CL_ConstantInfo_name_def,
                  CL_ConstantInfo_toConstantVal_def]
QED

Theorem blockRecs_names:
  !p l. MAP CL_ConstantInfo_name (CL_blockRecs p l) = MAP (\(r:CL_RecShape). r.cvR.name) l
Proof
  gen_tac >> Induct >> simp [CL_blockRecs_def, CL_ConstantInfo_name_def,
                            CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.Cached.blockConstants_names  Verify_Cached_PushChain.lean:382 *)
Theorem CL_Cached_blockConstants_names:
  !(p:CL_BlockShape).
    MAP (\(x:CL_ConstantInfo). CL_ConstantInfo_name x) (CL_blockConstants p) =
      MAP (\(x:CL_MemberShape). x.declared.name) p.members ++
        MAP (\(x:CL_ConstantVal # num). (FST x).name) (CL_BlockShape_allCtors p) ++
        MAP (\(x:CL_RecShape). x.cvR.name) p.recs
Proof
  simp [ETA_THM, CL_blockConstants_def, CL_blockFormers_def, ELIM_UNCURRY, blockFormers_zip_names,
       blockRecs_names, CL_blockCtors_def, CL_BlockShape_ctorGroups_def, CL_BlockShape_allCtors_def,
       MAP_FLAT, MAP_MAP_o, o_DEF, CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.Cached.checkBlockTailS_fresh  Verify_Cached_PushChain.lean:407 *)
Theorem CL_Cached_checkBlockTailS_fresh:
  !(mode:CL_CheckMode) (block:CL_ConstantInfo list) (q:CL_FEnv CL_BlockPass) (Q:CL_ProjTable list).
    CL_Cached_Yields (CL_Cached_checkBlockTailS mode block q Q)
      (\(x:unit).
         ALL_DISTINCT (MAP (\(x1:CL_RecShape). x1.cvR.name) q.p.recs) /\
         (!(rc:CL_RecShape).
            MEM rc q.p.recs ==>
            CL_FEnv_findQ (CL_Cached_consBlockCtorsF q.p.nP (CL_BlockShape_ctorGroups q.p) q.env1)
              rc.cvR.name =
              NONE))
Proof
  gen_tac >> gen_tac >> Cases_on `q` >>
  rw [CL_Cached_checkBlockTailS_def, CL_Cached_Yields_def, CL_StateT_bind_ok] >>
  drule genRecCheckC_run_fresh >> simp []
QED
