Theory CL3_Verify_Inductives_IotaRead_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Error CLT3_Kernel_ExprOps CLT3_Kernel_FEnv
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_IotaEq CLT3_Kernel_Inductives_IotaRead
  CLT_Kernel_Basis CLT_Kernel_Basis_Names CLT_Kernel_Basis_Quot CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Inductives_IotaEq CLT_Kernel_Level CLT_Kernel_Name CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT3_Kernel_Env CLT3_Kernel_Name CL_Kernel_Name_1
  CL3_Kernel_Inductives_IotaRead_1 CL3_Kernel_Install_1 CL3_Verify_Cached_PushChain_1
  CL3_Verify_Cached_PushChain_2 CL3_Verify_Cached_PushChain_3 CL3_Verify_Cached_PushChain_4
  CL3_Verify_Cached_PushChain_5 CL3_Verify_Cached_PushChain_6 CL3_Verify_EnvBound_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.RecReads  Verify_Inductives_IotaRead.lean:21 *)
Definition CL_RecReads_def:
  (CL_RecReads : (CL_Name -> CL_ConstantInfo option) -> CL_ConstantInfo -> bool)
    (findQ:CL_Name -> CL_ConstantInfo option)
    (ci:CL_ConstantInfo) <=>
    !(cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rules:CL_RecRule list).
      ci = CL_ConstantInfo_recInfo cv mI rP isK rules ==>
      (!(i:num) (rl:CL_RecRule). oEL i rules = SOME rl ==> CL_ruleReadsB findQ cv mI rP i rl)
End

(* Lean: ConLeche.listRel_mono  Verify_Inductives_IotaRead.lean:27 *)
Theorem CL_listRel_mono:
  !(r:'alpha -> 'beta -> bool) (r':'alpha -> 'beta -> bool).
    (!(a:'alpha) (b:'beta). r a b ==> r' a b) ==>
    (!(ass:'alpha list) (bs:'beta list). CL_listRel r ass bs ==> CL_listRel r' ass bs)
Proof
  rpt gen_tac >> strip_tac >> Induct >> Cases_on `bs` >>
  simp [CL_listRel_def] >> metis_tac []
QED

(* Lean: ConLeche.annWitness_mono  Verify_Inductives_IotaRead.lean:41 *)
Theorem CL_annWitness_mono:
  !(f:CL_Name -> CL_ConstantInfo option) (g:CL_Name -> CL_ConstantInfo option).
    (!(n:CL_Name) (c:CL_ConstantInfo). f n = SOME c ==> g n = SOME c) ==>
    (!(D:CL_Expr). CL_annWitness f D ==> CL_annWitness g D)
Proof
  rpt gen_tac >> strip_tac >> Cases_on `D` >>
  TRY (simp [CL_annWitness_def] >> NO_TAC) >>
  rename1 `CL_annWitness f (CL_Expr_const n us) ==> _` >>
  Cases_on `us` >> simp [CL_annWitness_def] >>
  Cases_on `f (CL_Name_str n (CL_Str "missing"))` >> simp [] >>
  first_x_assum drule >> simp []
QED

Theorem CL_iotaread_identval_mono_local:
  !g f ps a v. (!n c. f n = SOME c ==> g n = SOME c) ==>
    CL_annIdentVal f ps a v ==> CL_annIdentVal g ps a v
Proof
  gen_tac >> ho_match_mp_tac CL_annIdentVal_ind >>
  simp [CL_annIdentVal_def] >> metis_tac [CL_annWitness_mono]
QED

(* Lean: ConLeche.annIdent_mono  Verify_Inductives_IotaRead.lean:50 *)
Theorem CL_annIdent_mono:
  !(f:CL_Name -> CL_ConstantInfo option) (g:CL_Name -> CL_ConstantInfo option).
    (!(n:CL_Name) (c:CL_ConstantInfo). f n = SOME c ==> g n = SOME c) ==>
    (!(n:CL_Name) (a:num). CL_annIdent f n a ==> CL_annIdent g n a)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> simp [CL_annIdent_def] >>
  Cases_on `f n` >> simp [] >>
  `g n = SOME x` by res_tac >> qpat_x_assum `g n = SOME x` SUBST1_TAC >>
  Cases_on `x` >> simp [] >> strip_tac >>
  irule (REWRITE_RULE [GSYM AND_IMP_INTRO] CL_iotaread_identval_mono_local) >>
  qexists_tac `f` >> simp []
QED

(* Lean: ConLeche.annEq_mono  Verify_Inductives_IotaRead.lean:68 *)
Theorem CL_annEq_mono:
  !(f:CL_Name -> CL_ConstantInfo option) (g:CL_Name -> CL_ConstantInfo option).
    (!(n:CL_Name) (c:CL_ConstantInfo). f n = SOME c ==> g n = SOME c) ==>
    (!(s:CL_Expr) (c:CL_Expr). CL_annEq f s c ==> CL_annEq g s c)
Proof
  `!g f s c. (!n ci. f n = SOME ci ==> g n = SOME ci) ==>
     CL_annEq f s c ==> CL_annEq g s c` suffices_by metis_tac [] >>
  gen_tac >> ho_match_mp_tac CL_annEq_ind >>
  simp [CL_annEq_def] >> metis_tac [CL_annIdent_mono]
QED

(* Lean: ConLeche.paramsAnnEq_mono  Verify_Inductives_IotaRead.lean:91 *)
Theorem CL_paramsAnnEq_mono:
  !(f:CL_Name -> CL_ConstantInfo option) (g:CL_Name -> CL_ConstantInfo option).
    (!(n:CL_Name) (c:CL_ConstantInfo). f n = SOME c ==> g n = SOME c) ==>
    (!(cvj:CL_ConstantVal) (cnP:num) (cv:CL_ConstantVal) (rl:CL_RecRule).
       CL_paramsAnnEq f cvj cnP cv rl ==> CL_paramsAnnEq g cvj cnP cv rl)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  simp [CL_paramsAnnEq_def] >> rpt (CASE_TAC >> simp []) >>
  match_mp_tac CL_listRel_mono >> metis_tac [CL_annEq_mono]
QED

(* Lean: ConLeche.iotaPartsRel_mono  Verify_Inductives_IotaRead.lean:98 *)
Theorem CL_iotaPartsRel_mono:
  !(f:CL_Name -> CL_ConstantInfo option) (g:CL_Name -> CL_ConstantInfo option).
    (!(n:CL_Name) (c:CL_ConstantInfo). f n = SOME c ==> g n = SOME c) ==>
    (!(cvj:CL_ConstantVal) (cnP:num) (cv:CL_ConstantVal) (rl:CL_RecRule) (p':CL_IotaParts) (p:CL_IotaParts).
       CL_iotaPartsRel f cvj cnP cv rl p' p ==> CL_iotaPartsRel g cvj cnP cv rl p' p)
Proof
  rpt gen_tac >> strip_tac >>
  `!a b. CL_annEq f a b ==> CL_annEq g a b` by metis_tac [CL_annEq_mono] >>
  drule CL_listRel_mono >>
  simp [CL_iotaPartsRel_def] >> metis_tac [CL_paramsAnnEq_mono]
QED

(* Lean: ConLeche.ruleReadsB_mono  Verify_Inductives_IotaRead.lean:108 *)
Theorem CL_ruleReadsB_mono:
  !(f:CL_Name -> CL_ConstantInfo option) (g:CL_Name -> CL_ConstantInfo option).
    (!(n:CL_Name) (c:CL_ConstantInfo). f n = SOME c ==> g n = SOME c) ==>
    (!(cv:CL_ConstantVal) (mI:num) (rP:num) (i:num) (rl:CL_RecRule).
       CL_ruleReadsB f cv mI rP i rl ==> CL_ruleReadsB g cv mI rP i rl)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> simp [CL_ruleReadsB_def] >>
  Cases_on `CL_iotaPartsOf cv mI rP i rl` >> simp [] >>
  Cases_on `f rl.ctor` >> simp [] >>
  rename1 `f rl.ctor = SOME ci` >> `g rl.ctor = SOME ci` by res_tac >>
  qpat_x_assum `g rl.ctor = SOME ci` SUBST1_TAC >>
  Cases_on `ci` >> simp [] >> CASE_TAC >> simp [] >> strip_tac >>
  irule CL_iotaPartsRel_mono >> qexists_tac `f` >> simp []
QED

(* Lean: ConLeche.RecReads.mono  Verify_Inductives_IotaRead.lean:120 *)
Theorem CL_RecReads_mono:
  !(f:CL_Name -> CL_ConstantInfo option) (g:CL_Name -> CL_ConstantInfo option).
    (!(n:CL_Name) (c:CL_ConstantInfo). f n = SOME c ==> g n = SOME c) ==>
    (!(ci:CL_ConstantInfo). CL_RecReads f ci ==> CL_RecReads g ci)
Proof
  rw [CL_RecReads_def] >> irule CL_ruleReadsB_mono >>
  qexists_tac `f` >> simp [] >> res_tac
QED

(* Lean: ConLeche.forM_except_ok  Verify_Inductives_IotaRead.lean:125 *)
Theorem CL_forM_except_ok:
  !(f:'alpha -> (CL_CheckError, unit) CL_Except) (l:'alpha list).
    CL_List_forM_exc l f = CL_Except_ok () ==> (!(a:'alpha). MEM a l ==> f a = CL_Except_ok ())
Proof
  gen_tac >> Induct >> simp [CL_List_forM_exc_def, CL_Except_bind_ok] >>
  strip_tac >> rename1 `f h = CL_Except_ok u` >> Cases_on `u` >>
  metis_tac []
QED

Theorem CL_iotaread_mem_zipidx_local:
  !rules i rl n. oEL i rules = SOME rl ==> MEM (rl,n + i) (CL_List_zipIdx rules n)
Proof
  Induct >> simp [oEL_def] >>
  Cases_on `i` >> simp [oEL_def, CL_List_zipIdx_def] >>
  rw [] >> TRY disj2_tac >> res_tac >> fs [ADD1, AC ADD_ASSOC ADD_COMM]
QED

(* Lean: ConLeche.recReadsOk_reads  Verify_Inductives_IotaRead.lean:139 *)
Theorem CL_recReadsOk_reads:
  !(findQ:CL_Name -> CL_ConstantInfo option) (ci:CL_ConstantInfo).
    CL_recReadsOk findQ ci = CL_Except_ok () ==> CL_RecReads findQ ci
Proof
  rw [CL_RecReads_def] >> gvs [CL_recReadsOk_def] >>
  `MEM (rl,i) (CL_List_zipIdx rules 0)` by
    metis_tac [CL_iotaread_mem_zipidx_local, ADD_CLAUSES] >>
  drule_then (qspec_then `(rl,i)` mp_tac) CL_forM_except_ok >>
  fs [AllCaseEqs()]
QED

(* Lean: ConLeche.blockReadsOk_reads  Verify_Inductives_IotaRead.lean:151 *)
Theorem CL_blockReadsOk_reads:
  !(findQ:CL_Name -> CL_ConstantInfo option) (p:CL_BlockShape).
    CL_blockReadsOk findQ p = CL_Except_ok () ==>
    (!(ci:CL_ConstantInfo). MEM ci (CL_blockRecs p p.recs) ==> CL_RecReads findQ ci)
Proof
  rw [CL_blockReadsOk_def] >> irule CL_recReadsOk_reads >>
  drule_then (qspec_then `ci` mp_tac) CL_forM_except_ok >> fs []
QED

Theorem CL_iotaread_find_append_local:
  !p l r. (!x. MEM x l ==> ~p x) ==> FIND p (l ++ r) = FIND p r
Proof
  gen_tac >> Induct >> simp [FIND_thm]
QED

(* Lean: ConLeche.PushChain.find?_some  Verify_Inductives_IotaRead.lean:156 *)
Theorem CL_PushChain_findQ_some:
  !(env:CL_Env) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    CL_Cached_PushChain env fe ==>
    (!(n:CL_Name) (c:CL_ConstantInfo). CL_Env_findQ env n = SOME c ==> CL_Env_findQ fe.env n = SOME c)
Proof
  rw [CL_Cached_PushChain_def, CL_Env_findQ_def] >>
  `!x. MEM x new ==> ~(CL_ConstantInfo_name x = n)` by metis_tac [optionTheory.NOT_SOME_NONE] >>
  mp_tac (Q.SPECL [`new`, `(env:CL_Env).consts`]
    (Q.ISPEC `\x. CL_ConstantInfo_name x = (n:CL_Name)` CL_iotaread_find_append_local)) >>
  fs []
QED

(* Lean: ConLeche.iotaEqAt_inv  Verify_Inductives_IotaRead.lean:178 *)
Theorem CL_iotaEqAt_inv:
  !(cvj:CL_ConstantVal) (cnP:num) (cv:CL_ConstantVal) (mI:num) (rP:num) (rl:CL_RecRule) (e:CL_Expr).
    CL_iotaEqAt cvj cnP cv mI rP rl = SOME e ==>
    (?(pre:CL_Expr list) (idx:CL_Expr list) (pd:CL_Expr list) (fd:CL_Expr list) (rest:CL_Expr) (body:CL_Expr) (ctorBody:CL_Expr) (concl:CL_Expr) (u:CL_Level).
       CL_Expr_stripPis rP cv.type = SOME (pre, rest) /\
       CL_Expr_stripPis (mI - rP + 1) rest = SOME (idx, body) /\
       CL_motiveLevelQ pre (mI - rP) body = SOME u /\
       CL_Expr_stripPis cnP
         (CL_Expr_instantiateLevelParams cvj.levelParams (CL_RecRule_ctorLevels rl cvj.levelParams) cvj.type) =
         SOME (pd, ctorBody) /\
       CL_Expr_stripPis rl.nfields
         (CL_Expr_instantiateLift ctorBody (REVERSE (CL_RecRule_iotaParams rl rP cnP)) 0) =
         SOME (fd, concl) /\
       LENGTH (CL_RecRule_iotaParams rl rP cnP) = cnP /\
       rP <= mI /\
       LENGTH (DROP cnP (CL_Expr_getAppArgs concl)) = mI - rP /\
       e =
         CL_iotaEqMk cv rP (mI - rP) pre body u rl
           (<| fieldDoms := fd ; idx := DROP cnP (CL_Expr_getAppArgs concl) ; us := CL_RecRule_ctorLevels rl cvj.levelParams ; params := CL_RecRule_iotaParams rl rP cnP |> : CL_IotaParts))
Proof
  rpt gen_tac >>
  simp [CL_iotaEqAt_def, CL_iotaFrame_def, CL_iotaPartsAt_def, AllCaseEqs(), pairTheory.EXISTS_PROD] >>
  strip_tac >> rpt (first_assum (irule_at Any)) >> simp []
QED

(* Lean: ConLeche.annIdentVal_one_inv  Verify_Inductives_IotaRead.lean:211 *)
Theorem CL_annIdentVal_one_inv:
  !(f:CL_Name -> CL_ConstantInfo option) (ps:CL_Name list) (v:CL_Expr).
    CL_annIdentVal f ps 1 v ==>
    (?(p:CL_Name). ps = [p] /\ v = CL_Expr_lam (CL_Expr_sort (CL_Level_param p)) (CL_Expr_bvar 0))
Proof
  `!f ps a v. a = 1 ==> CL_annIdentVal f ps a v ==>
     ?p. ps = [p] /\ v = CL_Expr_lam (CL_Expr_sort (CL_Level_param p)) (CL_Expr_bvar 0)`
    suffices_by metis_tac [] >>
  ho_match_mp_tac CL_annIdentVal_ind >> simp [CL_annIdentVal_def]
QED
