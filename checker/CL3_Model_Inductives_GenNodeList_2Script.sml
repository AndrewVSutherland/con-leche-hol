Theory CL3_Model_Inductives_GenNodeList_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_Expr CLT3_Kernel_Inductives_GenRec CLT3_Kernel_FEnv CLT3_Kernel_Env
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_StructParts
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Kernel_Inductives_RecCheck_1
  CL3_Model_Inductives_GenRecStage_1 CL3_Model_Inductives_GenRecStage_2 CL3_Model_Inductives_GenRecStage_3
  CL3_Kernel_CheckerBase_1 CL3_Kernel_Inductives_GenRec_1 CL3_Model_Inductives_TargetRuleData_1
  CL3_Model_Inductives_GenNodeList_1 CL3_Verify_CheckerF_1 CLT_Prelude
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genRecCls_lt  Model_Inductives_GenNodeList.lean:130 *)
Theorem CL_Model_genRecCls_lt:
  !(FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    !(i:num) (c:num).
      oEL i (FST (SND R)).recCls = SOME c ==>
      c < LENGTH (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) /\ LENGTH (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) = LENGTH (FST (SND (SND (SND (SND (SND R)))))) /\
      LENGTH (FST (SND (SND (SND (SND (SND R)))))) = LENGTH (CL_ClassRead_classes (FST (SND R)))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule CL_GenRecRun_keys_length >> strip_tac >>
  ‘CL_FEnv_ok (CL_mkFEnv env1)’ by simp [CL_FEnv_ok_mkFEnv] >>
  drule_all CL_GenRecRun_majors >> strip_tac >>
  qpat_x_assum ‘CL_GenRecRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _’
    (STRIP_ASSUME_TAC o REWRITE_RULE [CL_GenRecRun_def, CL_mkFEnv_env]) >>
  drule CL_classesNfs_run >> strip_tac >>
  ‘MEM c (FST (SND R)).recCls’ by
    (qpat_x_assum ‘oEL i (FST (SND R)).recCls = SOME c’
       (strip_assume_tac o REWRITE_RULE [oEL_EQ_EL]) >> simp [EL_MEM]) >>
  drule CL_classRead_recCls_motive >> disch_then (qspec_then ‘c’ mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
  drule CL_Model_motiveSlot_lt_classes >>
  simp [CL_ClassRead_classes_def]
QED

Theorem consBlockRecsBareF_ok_local:
  !rs p m fe. CL_FEnv_ok fe ==> CL_FEnv_ok (CL_consBlockRecsBareF p m rs fe)
Proof
  Induct >- simp [CL_consBlockRecsBareF_def] >>
  Cases_on ‘h’ >> simp [CL_consBlockRecsBareF_def, CL_FEnv_ok_push]
QED

Theorem out_length_le_recs:
  CL_classRecTysOk_CheckM (CL_fueledOps mode FF) (CL_mkFEnv env) g k recs cvs cls = CL_Except_ok cvGs ==>
  CL_classRecsRulesOk_CheckM (CL_fueledOps mode FF) (CL_mkFEnv env)
     (CL_classFeR p Ms cvGs cls (CL_mkFEnv env)) g recOf cvGs cls = CL_Except_ok out ==>
  LENGTH out <= LENGTH recs
Proof
  strip_tac >> strip_tac >>
  ‘CL_FEnv_ok (CL_mkFEnv env)’ by simp [CL_FEnv_ok_mkFEnv] >>
  ‘CL_FEnv_ok (CL_classFeR p Ms cvGs cls (CL_mkFEnv env))’ by
     simp [CL_classFeR_def, consBlockRecsBareF_ok_local] >>
  drule_all CL_classRecTysOk_run >> strip_tac >>
  drule_all CL_classRecsRulesOk_run >> strip_tac >>
  simp [MIN_DEF] >> decide_tac
QED

(* Lean: ConLeche.Model.genOut_cls  Model_Inductives_GenNodeList.lean:144 *)
Theorem CL_Model_genOut_cls:
  !(FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    !(i:num).
      i < LENGTH out ==>
      (?(rc:CL_RecShape) (cls:num) (cvG:CL_ConstantVal) (rhss:CL_Expr list) (M0:CL_TargetMajor) (nfs:CL_NestCtorNf list).
         oEL i p.recs = SOME rc /\
         oEL i (FST (SND R)).recCls = SOME cls /\
         cls < LENGTH (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) /\
         oEL cls (FST (SND (SND (SND (SND (SND R)))))) = SOME M0 /\
         oEL cls (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) = SOME (<| ind := M0.ind ; lvls := M0.lvls ; ds := M0.ds ; nPc := M0.nPc ; nIdx := M0.nIdx ; ctors := M0.ctors ; member := M0.member ; nfs := nfs ; pfvs := M0.pfvs |> : CL_TargetMajor) /\
         oEL i out = SOME (cvG, (<| ind := M0.ind ; lvls := M0.lvls ; ds := M0.ds ; nPc := M0.nPc ; nIdx := M0.nIdx ; ctors := M0.ctors ; member := M0.member ; nfs := nfs ; pfvs := M0.pfvs |> : CL_TargetMajor), rhss) /\
         (?(gty:CL_Expr). CL_ClassRecTyRun CL_CheckMode_verified FF (CL_mkFEnv envC) (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out R) (CL_BlockShape_k p) rc cls cvG gty /\ T) /\
         (?(x:unit). CL_ClassMajorRun CL_CheckMode_verified FF (CL_mkFEnv envC) p (FST (SND (SND R))).params (CL_List_getD (FST (SND (SND (SND (SND R))))) cls CL_instInhabitedClassKey) M0 x /\ T) /\
         CL_targetMajorNfs_CheckM (CL_fueledOps CL_CheckMode_verified FF) envC p (MAP (\(x:CL_ConstantVal). x.type) (CL_BlockShape_formers p)) M0.pfvs M0.lvls M0.ds M0.ctors (FST (SND (SND (SND (SND (SND (SND R))))))).ctorNfs = CL_Except_ok nfs)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  ‘CL_FEnv_ok (CL_mkFEnv env1)’ by simp [CL_FEnv_ok_mkFEnv] >>
  drule_all CL_GenRecRun_majors >> strip_tac >>
  drule CL_GenRecRun_keys_length >> strip_tac >>
  qpat_x_assum ‘CL_GenRecRun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _’
    (fn th => assume_tac th >>
       STRIP_ASSUME_TAC (REWRITE_RULE [CL_GenRecRun_def, CL_mkFEnv_env] th)) >>
  drule CL_classesNfs_run >> strip_tac >>
  drule out_length_le_recs >> disch_then drule >> strip_tac >>
  ‘i < LENGTH p.recs’ by decide_tac >>
  ‘?rc. oEL i p.recs = SOME rc’ by (qexists_tac ‘EL i p.recs’ >> simp [oEL_EQ_EL]) >>
  drule CL_Model_genRecRun_at >> disch_then (qspecl_then [‘i’, ‘rc’] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
  drule CL_Model_genRecCls_lt >> disch_then (qspecl_then [‘i’, ‘c’] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
  ‘oEL c (FST (SND (SND (SND (SND R))))) =
    SOME (CL_List_getD (FST (SND (SND (SND (SND R))))) c CL_instInhabitedClassKey)’ by
    (‘c < LENGTH (FST (SND (SND (SND (SND R)))))’ by decide_tac >>
     simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def]) >>
  qpat_x_assum ‘!j (key:CL_ClassKey). oEL j (FST (SND (SND (SND (SND R))))) = SOME key ==> _’ (drule_then strip_assume_tac) >>
  qpat_x_assum ‘!j (M0:CL_TargetMajor). oEL j (FST (SND (SND (SND (SND (SND R)))))) = SOME M0 ==> _’ (drule_then strip_assume_tac) >>
  qexistsl_tac [‘rc’, ‘c’, ‘cvG’, ‘rhss’, ‘M’, ‘nfs’] >>
  fs [CL_List_getD_def, CL_Option_getD_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.genTgtMajor  Model_Inductives_GenNodeList.lean:178 *)
Theorem CL_Model_genTgtMajor:
  !(FF:num) (env1:CL_Env) (envC:CL_Env) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) p nb pos block out (FST R) (FST (SND R)) (FST (SND (SND R))) (FST (SND (SND (SND R)))) (FST (SND (SND (SND (SND R))))) (FST (SND (SND (SND (SND (SND R)))))) (FST (SND (SND (SND (SND (SND (SND R))))))) (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND R))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))) (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
    !(i:num).
      i < LENGTH (CL_tgtRs out) ==>
      (?(cls:num) (M0:CL_TargetMajor) (nfs:CL_NestCtorNf list).
         oEL i (FST (SND R)).recCls = SOME cls /\
         cls < LENGTH (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) /\
         oEL cls (FST (SND (SND (SND (SND (SND R)))))) = SOME M0 /\
         oEL cls (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) = SOME (<| ind := M0.ind ; lvls := M0.lvls ; ds := M0.ds ; nPc := M0.nPc ; nIdx := M0.nIdx ; ctors := M0.ctors ; member := M0.member ; nfs := nfs ; pfvs := M0.pfvs |> : CL_TargetMajor) /\
         CL_Model_tgtMajor out i = (<| ind := M0.ind ; lvls := M0.lvls ; ds := M0.ds ; nPc := M0.nPc ; nIdx := M0.nIdx ; ctors := M0.ctors ; member := M0.member ; nfs := nfs ; pfvs := M0.pfvs |> : CL_TargetMajor) /\
         (?(x:unit). CL_ClassMajorRun CL_CheckMode_verified FF (CL_mkFEnv envC) p (FST (SND (SND R))).params (CL_List_getD (FST (SND (SND (SND (SND R))))) cls CL_instInhabitedClassKey) M0 x /\ T) /\
         CL_targetMajorNfs_CheckM (CL_fueledOps CL_CheckMode_verified FF) envC p (MAP (\(x:CL_ConstantVal). x.type) (CL_BlockShape_formers p)) M0.pfvs M0.lvls M0.ds M0.ctors (FST (SND (SND (SND (SND (SND (SND R))))))).ctorNfs = CL_Except_ok nfs)
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  fs [CL_tgtRs_def] >>
  drule CL_Model_genOut_cls >> disch_then (qspec_then ‘i’ mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
  qexistsl_tac [‘cls’, ‘M0’, ‘nfs’] >>
  fs [CL_Model_tgtMajor_def, CL_List_getD_def, CL_Option_getD_def] >>
  metis_tac []
QED
