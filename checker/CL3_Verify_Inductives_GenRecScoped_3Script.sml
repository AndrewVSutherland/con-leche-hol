Theory CL3_Verify_Inductives_GenRecScoped_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Kernel_Inductives_RecCheck
  CLT3_Kernel_Inductives_BlockInstall CLT3_Kernel_Error CLT_Kernel_ExprOps CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_ExprOps CLT_Verify_Shift CL_Verify_Leaves_1 CL_Verify_Shift_2 CL_Verify_Denote_IndFrame_1
  CLT_Kernel_Level CLT_Verify_Inductives_NestedRead CLT_Kernel_Basis_Names CL_Verify_InstLevels_1
  CL_Verify_EnvWF_1 CLT_Verify_EnvWF CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_PositivityInv_1
  CL3_Verify_Inductives_PositivityInv_2 CL3_Verify_Inductives_PositivityInv_3 CL3_Verify_Inductives_GenRecRun_1
  CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4
  CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7
  CL3_Verify_Inductives_GenRecRun_8 CL3_Verify_CheckerF_1 CL3_Verify_CheckerF_2 CL3_Verify_CheckerF_3
  CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4 CL3_Verify_Cached_Erase_1
  CL3_Verify_Cached_Erase_2 CL3_Verify_Cached_Erase_3 CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Inductives_RecCheckScope_1 CL3_Verify_Inductives_RecCheckScope_2
  CL3_Verify_Inductives_ReplaceApps_1 CL3_Verify_Inductives_ReplaceApps_2 CL3_Verify_Inductives_ReplaceApps_3
  CL3_Verify_Inductives_ReplaceApps_4 CL3_Verify_Inductives_NestNfScope_1 CL3_Verify_Inductives_NestNfScope_2
  CL3_Verify_Inductives_NestNfScope_3 CL3_Verify_Inductives_NestNfScope_4 CL3_Verify_Inductives_NestScope_1
  CL3_Verify_Inductives_NestScope_2 CL3_Verify_InferLemmas_1 CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3
  CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5 CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7
  CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9 CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11
  CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13 CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15
  CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17 CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19
  CL3_Verify_InferLemmas_20 CL3_Kernel_CheckerBase_1 CL3_Verify_Inductives_RecCheckRun_1
  CL3_Verify_Inductives_RecCheckRun_2 CL3_Verify_Inductives_GenRecScoped_1 CL3_Verify_Inductives_GenRecScoped_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.genRun_ctx  Verify_Inductives_GenRecScoped.lean:362 *)
Theorem CL_genRun_ctx:
  !(mode:CL_CheckMode) (FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nestedBit:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun mode FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nestedBit pos block out
         (FST R)
         (FST (SND R))
         (FST (SND (SND R)))
         (FST (SND (SND (SND R))))
         (FST (SND (SND (SND (SND R)))))
         (FST (SND (SND (SND (SND (SND R))))))
         (FST (SND (SND (SND (SND (SND (SND R)))))))
         (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
         (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    (?(cvTa0:CL_ConstantVal) (rest:CL_Expr).
       CL_List_headQ (CL_BlockShape_formers p) = SOME cvTa0 /\
       CL_openPisAtFvars p.nP cvTa0.type 0 = SOME ((FST (SND (SND R))).params, rest) /\
       (FST (SND (SND R))) = CL_BlockShape_nestCtx p (FST (SND (SND R))).params (CL_Env_findQ env1) /\
       CL_nestHoles (FST (SND (SND R))) = SOME (FST (SND (SND (SND R)))))
Proof
  rpt gen_tac >> simp [CL_GenRecRun_def, CL_mkFEnv_findQ_fun] >> strip_tac >>
  drule CL_blockNestCtx_inv >> strip_tac >>
  gvs [CL_BlockShape_nestCtx_def] >> metis_tac []
QED

(* Lean: ConLeche.genRun_params  Verify_Inductives_GenRecScoped.lean:375 *)
Theorem CL_genRun_params:
  !(mode:CL_CheckMode) (FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nestedBit:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun mode FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nestedBit pos block out
         (FST R)
         (FST (SND R))
         (FST (SND (SND R)))
         (FST (SND (SND (SND R))))
         (FST (SND (SND (SND (SND R)))))
         (FST (SND (SND (SND (SND (SND R))))))
         (FST (SND (SND (SND (SND (SND (SND R)))))))
         (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
         (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    (!(cv:CL_ConstantVal). MEM cv (CL_BlockShape_formers p) ==> CL_ScB 0 cv.type) ==>
    (LENGTH (FST (SND (SND R))).params = p.nP /\
     (!(i:num) (x:CL_Expr). oEL i (FST (SND (SND R))).params = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar i ty /\ CL_ScB i ty)))
Proof
  rpt gen_tac >> disch_then (strip_assume_tac o MATCH_MP CL_genRun_ctx) >>
  strip_tac >>
  ‘MEM cvTa0 (CL_BlockShape_formers p)’ by
    (Cases_on ‘CL_BlockShape_formers p’ >> gvs [CL_List_headQ_def]) >>
  ‘CL_ScB 0 cvTa0.type’ by metis_tac [] >>
  drule_all CL_ScB_openPis >> simp []
QED

Theorem grs_mem_oel:
  MEM x xs <=> ?i. oEL i xs = SOME x
Proof
  simp [MEM_EL, oEL_EQ_EL]
QED

(* Lean: ConLeche.genRun_params_scb  Verify_Inductives_GenRecScoped.lean:385 *)
Theorem CL_genRun_params_scb:
  !(mode:CL_CheckMode) (FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nestedBit:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun mode FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nestedBit pos block out
         (FST R)
         (FST (SND R))
         (FST (SND (SND R)))
         (FST (SND (SND (SND R))))
         (FST (SND (SND (SND (SND R)))))
         (FST (SND (SND (SND (SND (SND R))))))
         (FST (SND (SND (SND (SND (SND (SND R)))))))
         (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
         (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    (!(cv:CL_ConstantVal). MEM cv (CL_BlockShape_formers p) ==> CL_ScB 0 cv.type) ==>
    (!(x:CL_Expr). MEM x (FST (SND (SND R))).params ==> CL_ScB p.nP x)
Proof
  rpt gen_tac >> ntac 2 disch_tac >>
  drule_all CL_genRun_params >> strip_tac >>
  simp [grs_mem_oel] >> rpt strip_tac >>
  first_x_assum (drule_then strip_assume_tac) >>
  gvs [] >> irule CL_ScB_fvar >> fs [oEL_EQ_EL]
QED

Theorem grs_key_run:
  CL_List_mapM_exc (CL_classKeyOf_CheckM n ps) cs = CL_Except_ok ks ==>
  MEM k ks ==>
  ?k0. k = CL_classKeyCanon ps k0 /\
       (!x. MEM x k.ds ==> CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= n)
Proof
  rpt strip_tac >>
  qpat_x_assum ‘MEM k ks’ (strip_assume_tac o REWRITE_RULE [grs_mem_oel]) >>
  drule CL_mapM_ok_length >> strip_tac >>
  ‘i < LENGTH cs’ by fs [oEL_EQ_EL] >>
  ‘oEL i cs = SOME (EL i cs)’ by simp [oEL_EQ_EL] >>
  drule CL_mapM_ok_getElemQ >> disch_then drule >> strip_tac >>
  ‘b = k’ by metis_tac [optionTheory.SOME_11] >> gvs [] >>
  drule CL_classKeyOf_run >> metis_tac []
QED

(* Lean: ConLeche.genRun_keys_scoped  Verify_Inductives_GenRecScoped.lean:395 *)
Theorem CL_genRun_keys_scoped:
  !(mode:CL_CheckMode) (FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nestedBit:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun mode FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nestedBit pos block out
         (FST R)
         (FST (SND R))
         (FST (SND (SND R)))
         (FST (SND (SND (SND R))))
         (FST (SND (SND (SND (SND R)))))
         (FST (SND (SND (SND (SND (SND R))))))
         (FST (SND (SND (SND (SND (SND (SND R)))))))
         (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
         (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    (!(cv:CL_ConstantVal). MEM cv (CL_BlockShape_formers p) ==> CL_ScB 0 cv.type) ==>
    (!(key:CL_ClassKey). MEM key (FST (SND (SND (SND (SND R))))) ==> (!(x:CL_Expr). MEM x key.ds ==> CL_Expr_WScoped p.nP x))
Proof
  rpt gen_tac >> ntac 2 disch_tac >>
  drule_all CL_genRun_params >> strip_tac >>
  drule_then (drule_then assume_tac) CL_genRun_params_scb >>
  qpat_x_assum ‘CL_GenRecRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _’
    (strip_assume_tac o REWRITE_RULE [CL_GenRecRun_def]) >>
  rpt strip_tac >> drule_all grs_key_run >> strip_tac >>
  ‘CL_Expr_fvarB x <= p.nP’ by metis_tac [] >>
  gvs [CL_classKeyCanon_def, CL_targetCanonParams_def, MEM_MAP] >>
  irule CL_replaceFVars_WScoped_of_below >> simp [] >>
  (rpt conj_tac
   >- metis_tac [CL_ScB_def, grs_mem_oel]
   >- simp [oEL_THM]
   >- metis_tac [CL_Expr_fvarB_le])
QED

Theorem grs_canon_leaf:
  CL_openPisAtFvars n e 0 = SOME (ps, rest) ==>
  ~CL_Expr_hasFvar e ==> LENGTH ps = n ==>
  CL_Expr_WScoped n (CL_targetCanonParams ps y) ==>
  MEM l (CL_Expr_fvarLeaves (CL_targetCanonParams ps y)) ==>
  MEM (CL_Expr_fvar (FST l) (SND l)) ps
Proof
  simp [CL_targetCanonParams_def] >> rpt strip_tac >>
  drule CL_Expr_fvarLeaves_replaceFVars >> simp [] >> strip_tac
  >- (rename1 ‘oEL j ps = NONE’ >>
      drule CL_Expr_fvarLeaves_lt_of_wscoped >>
      disch_then (qspec_then ‘(j,ty)’ mp_tac) >>
      impl_tac >- (first_assum ACCEPT_TAC) >>
      simp [] >> strip_tac >> fs [oEL_THM]) >>
  drule CL_Verify_openPisAtFvars_leaves >>
  disch_then (qspec_then ‘l’ mp_tac) >>
  drule CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar >>
  simp [] >> metis_tac [grs_mem_oel]
QED

(* Lean: ConLeche.genRun_keys_leaves  Verify_Inductives_GenRecScoped.lean:420 *)
Theorem CL_genRun_keys_leaves:
  !(mode:CL_CheckMode) (FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nestedBit:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun mode FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nestedBit pos block out
         (FST R)
         (FST (SND R))
         (FST (SND (SND R)))
         (FST (SND (SND (SND R))))
         (FST (SND (SND (SND (SND R)))))
         (FST (SND (SND (SND (SND (SND R))))))
         (FST (SND (SND (SND (SND (SND (SND R)))))))
         (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
         (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    (!(cv:CL_ConstantVal). MEM cv (CL_BlockShape_formers p) ==> CL_ScB 0 cv.type) ==>
    (!(key:CL_ClassKey). MEM key (FST (SND (SND (SND (SND R))))) ==>
       (!(x:CL_Expr). MEM x key.ds ==>
          (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves x) ==> MEM (CL_Expr_fvar (FST l) (SND l)) (FST (SND (SND R))).params)))
Proof
  rpt gen_tac >> ntac 2 disch_tac >>
  drule_then strip_assume_tac CL_genRun_ctx >>
  drule_then (drule_then assume_tac) CL_genRun_keys_scoped >>
  drule_all CL_genRun_params >> strip_tac >>
  ‘MEM cvTa0 (CL_BlockShape_formers p)’ by
    (Cases_on ‘CL_BlockShape_formers p’ >> gvs [CL_List_headQ_def]) >>
  ‘~CL_Expr_hasFvar cvTa0.type’ by metis_tac [CL_ScB_closed] >>
  qpat_x_assum ‘CL_GenRecRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _’
    (strip_assume_tac o REWRITE_RULE [CL_GenRecRun_def]) >>
  rpt strip_tac >> drule_all grs_key_run >> strip_tac >>
  ‘CL_Expr_WScoped p.nP x’ by metis_tac [] >>
  gvs [CL_classKeyCanon_def, MEM_MAP] >>
  metis_tac [grs_canon_leaf]
QED

Theorem grs_major_at:
  oEL i Ms0 = SOME M ==>
  LENGTH Ms0 = LENGTH keys ==>
  (!i key. oEL i keys = SOME key ==>
     ?M. oEL i Ms0 = SOME M /\ (?x. CL_ClassMajorRun mode FF fe p ps key M x)) ==>
  ?key. MEM key keys /\ CL_TargetMajorRun (CL_fueledOps mode FF) fe p ps ps
    (CL_Expr_mkAppN (CL_Expr_const key.ind key.lvls) key.ds) M
Proof
  rpt strip_tac >>
  ‘i < LENGTH keys’ by fs [oEL_EQ_EL] >>
  ‘oEL i keys = SOME (EL i keys)’ by simp [oEL_EQ_EL] >>
  first_x_assum drule >> strip_tac >>
  ‘M' = M’ by metis_tac [optionTheory.SOME_11] >>
  gvs [CL_ClassMajorRun_def] >>
  qexists_tac ‘EL i keys’ >> simp [EL_MEM] >>
  drule CL_targetMajorOf_run >> simp []
QED

Theorem grs_findIdx_bound:
  !xs i j. CL_List_findIdxQ_go f xs i = SOME j ==> j < i + LENGTH xs
Proof
  Induct >> simp [CL_List_findIdxQ_go_def] >> rw [] >>
  fs [] >> res_tac >> decide_tac
QED

Theorem grs_out_ctors:
  CL_EnvWF env ==>
  CL_targetCtorsOf (CL_mkFEnv env) II = SOME (n,cs) ==>
  !c. MEM c cs ==> CL_ScB 0 (FST c).type
Proof
  rw [CL_targetCtorsOf_def, CL_mkFEnv_findQ_fun] >>
  irule (SIMP_RULE std_ss [] CL_nestContainer_scb) >>
  rpt (first_assum (irule_at Any)) >>
  simp [CL_NestCtxOk_def, CL_NestCtxB_def] >>
  fs [CL_EnvWF_def, CL_ConstWF_def] >> metis_tac [CL_Env_findQ_mem]
QED

(* Lean: ConLeche.genRun_Ms₀  Verify_Inductives_GenRecScoped.lean:454 *)
Theorem CL_genRun_Ms0:
  !(mode:CL_CheckMode) (FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nestedBit:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun mode FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nestedBit pos block out
         (FST R)
         (FST (SND R))
         (FST (SND (SND R)))
         (FST (SND (SND (SND R))))
         (FST (SND (SND (SND (SND R)))))
         (FST (SND (SND (SND (SND (SND R))))))
         (FST (SND (SND (SND (SND (SND (SND R)))))))
         (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
         (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    CL_EnvWF envC ==>
    (!(cv:CL_ConstantVal). MEM cv (CL_BlockShape_formers p) ==> CL_ScB 0 cv.type) ==>
    (!(ctorList:(CL_ConstantVal # num) list). MEM ctorList (CL_BlockShape_memberCtors p) ==> (!(c:CL_ConstantVal # num). MEM c ctorList ==> CL_ScB 0 (FST c).type)) ==>
    (!(M:CL_TargetMajor). MEM M (FST (SND (SND (SND (SND (SND R)))))) ==>
       (!(x:CL_Expr). MEM x M.ds ==> CL_ScB p.nP x) /\
       (M.member = NONE ==> (!(x:CL_Expr). MEM x M.ds ==> CL_Expr_fvarB x <= p.nP)) /\
       (!(ctor:CL_ConstantVal # num). MEM ctor M.ctors ==> CL_ScB 0 (CL_targetCtorAt M (FST ctor))) /\
       (!(t:num). M.member = SOME t ==> t < LENGTH (CL_BlockShape_memberNames p)) /\
       (M.member = NONE ==>
          (?(cv:CL_ConstantVal) (caps:CL_IndCaps). CL_Env_findQ envC M.ind = SOME (CL_ConstantInfo_indInfo cv caps))))
Proof
  rpt gen_tac >> disch_tac >>
  drule_then assume_tac CL_genRun_params_scb >>
  drule_then assume_tac CL_genRun_keys_scoped >>
  ‘CL_FEnv_ok (CL_mkFEnv env1)’ by simp [CL_FEnv_ok_mkFEnv] >>
  drule_then (drule_then (strip_assume_tac o SIMP_RULE bool_ss [])) CL_GenRecRun_majors >>
  ntac 3 disch_tac >> gen_tac >>
  disch_then (strip_assume_tac o REWRITE_RULE [grs_mem_oel]) >>
  drule_all grs_major_at >> strip_tac >>
  qpat_x_assum ‘CL_TargetMajorRun _ _ _ _ _ _ _’
    (strip_assume_tac o SIMP_RULE (srw_ss()) [Once CL_TargetMajorRun_cases]) >>
  gvs [CL_Expr_getAppArgs_mkAppN, CL_Expr_getAppArgs_def, CL_targetCtorAt_def]
  >| [
    rpt conj_tac >> rpt strip_tac
    >- metis_tac [MEM_TAKE]
    >- (first_x_assum irule >> qexists_tac ‘ms.ctors’ >>
        fs [CL_BlockShape_memberCtors_def, MEM_MAP] >> metis_tac [grs_mem_oel])
    >- (fs [CL_List_findIdxQ_def] >> drule grs_findIdx_bound >> simp []),
    rpt conj_tac >> rpt strip_tac
    >- (‘MEM x key.ds’ by metis_tac [MEM_TAKE] >>
        ‘CL_Expr_WScoped p.nP x’ by
          (qpat_x_assum ‘!k y. _ /\ _ ==> CL_Expr_WScoped _ _’
             (qspecl_then [‘key’, ‘x’] mp_tac) >> simp []) >>
        ‘CL_Expr_bvarB x = 0’ by res_tac >>
        simp [CL_ScB_def] >> irule CL_Expr_bvarB_le >> simp [])
    >- (irule CL_ScB_of_closed >>
        simp [CL_Expr_hasFvar_instantiateLevelParams, CL_Expr_looseBVarsBounded_instantiateLevelParams] >>
        metis_tac [grs_out_ctors, CL_ScB_closed])
    >- (‘CL_FEnv_ok (CL_mkFEnv envC)’ by simp [CL_FEnv_ok_mkFEnv] >>
        drule_then (drule_then mp_tac) CL_targetCtorsOf_indInfo >>
        simp [CL_mkFEnv_findQ_fun])
  ]
QED

(* Lean: ConLeche.genRun_Ms  Verify_Inductives_GenRecScoped.lean:513 *)
Theorem CL_genRun_Ms:
  !(mode:CL_CheckMode) (FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nestedBit:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun mode FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nestedBit pos block out
         (FST R)
         (FST (SND R))
         (FST (SND (SND R)))
         (FST (SND (SND (SND R))))
         (FST (SND (SND (SND (SND R)))))
         (FST (SND (SND (SND (SND (SND R))))))
         (FST (SND (SND (SND (SND (SND (SND R)))))))
         (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
         (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    (LENGTH (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) = LENGTH (FST (SND (SND (SND (SND (SND R)))))) /\
     (!(c:num) (M:CL_TargetMajor). oEL c (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) = SOME M ==>
        (?(M0:CL_TargetMajor).
           oEL c (FST (SND (SND (SND (SND (SND R)))))) = SOME M0 /\
           M = (<| ind := M0.ind ; lvls := M0.lvls ; ds := M0.ds ; nPc := M0.nPc ; nIdx := M0.nIdx ; ctors := M0.ctors ; member := M0.member ; nfs := M.nfs ; pfvs := M0.pfvs |> : CL_TargetMajor) /\
           (!(e:CL_NestCtorNf). MEM e M.nfs ==> MEM e (FST (SND (SND (SND (SND (SND (SND R))))))).ctorNfs))))
Proof
  rpt gen_tac >> simp [CL_GenRecRun_def] >> strip_tac >>
  drule CL_classesNfs_run >> strip_tac >> simp [] >> rpt strip_tac >>
  ‘c < LENGTH (FST (SND (SND (SND (SND (SND R))))))’ by fs [oEL_EQ_EL] >>
  ‘oEL c (FST (SND (SND (SND (SND (SND R)))))) =
     SOME (EL c (FST (SND (SND (SND (SND (SND R)))))))’ by simp [oEL_EQ_EL] >>
  first_x_assum drule >> strip_tac >>
  qexists_tac ‘EL c (FST (SND (SND (SND (SND (SND R))))))’ >>
  gvs [] >> metis_tac [CL_targetMajorNfs_sub]
QED

(* Lean: ConLeche.genRun_out_leaves  Verify_Inductives_GenRecScoped.lean:528 *)
Theorem CL_genRun_out_leaves:
  !(mode:CL_CheckMode) (FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nestedBit:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun mode FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nestedBit pos block out
         (FST R)
         (FST (SND R))
         (FST (SND (SND R)))
         (FST (SND (SND (SND R))))
         (FST (SND (SND (SND (SND R)))))
         (FST (SND (SND (SND (SND (SND R))))))
         (FST (SND (SND (SND (SND (SND (SND R)))))))
         (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
         (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
         (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    (!(cv:CL_ConstantVal). MEM cv (CL_BlockShape_formers p) ==> CL_ScB 0 cv.type) ==>
    (!(c:num) (M:CL_TargetMajor). oEL c (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) = SOME M ==> M.member = NONE ==>
       (!(x:CL_Expr). MEM x M.ds ==>
          (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves x) ==> MEM (CL_Expr_fvar (FST l) (SND l)) (FST (SND (SND R))).params)))
Proof
  rpt gen_tac >> disch_tac >>
  drule_then strip_assume_tac CL_genRun_Ms >>
  drule_then assume_tac CL_genRun_keys_leaves >>
  ‘CL_FEnv_ok (CL_mkFEnv env1)’ by simp [CL_FEnv_ok_mkFEnv] >>
  drule_then (drule_then strip_assume_tac) CL_GenRecRun_majors >>
  rpt strip_tac >>
  qpat_x_assum ‘!c M. _ ==> ?M0. _’ (drule_then strip_assume_tac) >>
  fs [CL_TargetMajor_component_equality] >> drule_all grs_major_at >> strip_tac >>
  drule CL_TargetMajorRun_outside_facts >> simp [] >> strip_tac >>
  gvs [CL_Expr_getAppArgs_mkAppN, CL_Expr_getAppArgs_def] >>
  metis_tac [MEM_TAKE]
QED
