Theory CL3_Verify_Inductives_RecStage_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Expr CLT3_Kernel_Env CLT_Kernel_ExprOps CLT_Kernel_Env
  CLT_Kernel_Name CLT_Kernel_CoreDefs CLT_Kernel_Level CLT3_Kernel_CoreDefs CLT_Verify_Inductives_NestedRead
  CLT_Verify_EnvWF CL3_Verify_Inductives_BlockRecRun_1 CL3_Verify_Inductives_BlockRecRun_2
  CL3_Kernel_Inductives_BlockInstall_1 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Verify_Inductives_DirectInv_1 CL3_Verify_Inductives_DirectInv_2 CL3_Verify_Inductives_DirectInv_3
  CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2 CL3_Verify_Inductives_BlockWF_3
  CL3_Verify_Inductives_BlockWF_4 CL3_Verify_Inductives_RecStage_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.RecStage  Verify_Inductives_RecStage.lean:118 *)
Definition CL_RecStage_def:
  CL_RecStage (mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape)
    (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list)
    (cvRus:(CL_ConstantVal # (num # CL_Level)) list) <=>
    CL_RecPinsF p /\
    CL_RecFamFacts mode FF env p cvRus /\
    LENGTH cvRus = LENGTH p.recs /\
    LENGTH rs = LENGTH p.recs /\
    MAP
      (\(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
         (FST r, FST (SND (SND r))))
      rs =
      MAP (\(q:CL_ConstantVal # (num # CL_Level)). (FST q, FST (SND q))) cvRus /\
    (!(i:num).
       i < LENGTH p.recs ==>
       (?(rc:CL_RecShape) (cvRi:CL_ConstantVal) (nIdx:num) (u:CL_Level).
          oEL i p.recs = SOME rc /\
          oEL i cvRus = SOME (cvRi, (nIdx, u)) /\
          (?(x:CL_Expr list # CL_Expr # CL_Expr # CL_Expr # CL_ConstantVal).
             CL_RecTyGen mode FF env p F i rc cvRi nIdx u (FST x) (FST (SND x)) (FST (SND (SND x)))
               (FST (SND (SND (SND x))))
               (SND (SND (SND (SND x)))) /\
             T))) /\
    (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       oEL i rs = SOME r ==> LENGTH (FST (SND r)) = LENGTH (SND (SND (SND r)))) /\
    (!(c:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) (i:num) (rhs:CL_Expr).
       oEL c rs = SOME r ==>
       oEL i (FST (SND r)) = SOME rhs ==>
       (?(rc:CL_RecShape).
          oEL c p.recs = SOME rc /\
          CL_RuleOutOk mode FF
            (CL_consBlockRecsBare p 0
               (MAP
                  (\(r1:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                     (FST r1, FST (SND (SND r1))))
                  rs)
               env)
            rc.cvR
            rhs)) /\
    (!(c:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) (i:num) (rhs:CL_Expr) (ctor:CL_ConstantVal # num).
       oEL c rs = SOME r ==>
       oEL i (FST (SND r)) = SOME rhs ==>
       oEL i (SND (SND (SND r))) = SOME ctor ==>
       CL_BlockShape_rulePrefixAt p c <= CL_BlockShape_majorIdxAt p c /\
       IS_SOME (CL_Expr_stripLams (CL_BlockShape_rulePrefixAt p c + SND ctor) rhs))
End

(* Lean: ConLeche.RecStageG  Verify_Inductives_RecStage.lean:155 *)
Definition CL_RecStageG_def:
  (CL_RecStageG : CL_CheckMode -> num -> CL_Env -> CL_BlockShape -> (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> bool)
    (mode:CL_CheckMode)
    (FF:num)
    (env:CL_Env)
    (p:CL_BlockShape)
    (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) <=>
    ?(x:(CL_ConstantVal # (num # CL_Level)) list). CL_RecStage mode FF env p rs x /\ T
End

Theorem recstage_oEL_map[local]:
  oEL i (MAP f xs) = OPTION_MAP f (oEL i xs)
Proof
  rw [oEL_THM, EL_MAP]
QED

Theorem recstage_mem_oEL[local]:
  MEM a xs <=> ?i. oEL i xs = SOME a
Proof
  simp [MEM_EL,oEL_EQ_EL]
QED

(* Lean: ConLeche.RecStage.stored_at  Verify_Inductives_RecStage.lean:165 *)
Theorem CL_RecStage_stored_at:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (R:(CL_ConstantVal # (num # CL_Level)) list).
    CL_RecStage mode FF env p rs R ==>
    (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       oEL i rs = SOME r ==> (?(u:CL_Level). oEL i R = SOME (FST r, (FST (SND (SND r)), u))))
Proof
  rpt gen_tac >> simp [CL_RecStage_def] >> strip_tac >>
  rpt gen_tac >> disch_tac >>
  qpat_x_assum `MAP _ _ = MAP _ _`
    (mp_tac o AP_TERM ``oEL (i:num) : (CL_ConstantVal # num) list -> (CL_ConstantVal # num) option``) >>
  simp [recstage_oEL_map] >>
  Cases_on `oEL i R` >> simp [] >>
  PairCases_on `x` >> simp []
QED

(* Lean: ConLeche.RecStage.rulesLen  Verify_Inductives_RecStage.lean:178 *)
Theorem CL_RecStage_rulesLen:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (R:(CL_ConstantVal # (num # CL_Level)) list).
    CL_RecStage mode FF env p rs R ==>
    (!(c:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       oEL c rs = SOME r ==> LENGTH (FST (SND r)) = LENGTH (SND (SND (SND r))))
Proof
  simp [CL_RecStage_def] >> metis_tac []
QED

(* Lean: ConLeche.RecStage.tyGenAt  Verify_Inductives_RecStage.lean:184 *)
Theorem CL_RecStage_tyGenAt:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (R:(CL_ConstantVal # (num # CL_Level)) list).
    CL_RecStage mode FF env p rs R ==>
    (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       oEL i rs = SOME r ==>
       (?(rc:CL_RecShape) (u:CL_Level).
          oEL i p.recs = SOME rc /\
          oEL i R = SOME (FST r, (FST (SND (SND r)), u)) /\
          (?(x:CL_Expr list # CL_Expr # CL_Expr # CL_Expr # CL_ConstantVal).
             CL_RecTyGen mode FF env p F i rc (FST r) (FST (SND (SND r))) u (FST x) (FST (SND x))
               (FST (SND (SND x)))
               (FST (SND (SND (SND x))))
               (SND (SND (SND (SND x)))) /\
             T)))
Proof
  rpt strip_tac >>
  drule_then (drule_then strip_assume_tac) CL_RecStage_stored_at >>
  gvs [CL_RecStage_def] >>
  `i < LENGTH p.recs` by fs [oEL_EQ_EL] >>
  qpat_x_assum `!k. k < LENGTH p.recs ==> _` (qspec_then `i` mp_tac) >>
  simp [] >> strip_tac >> qexistsl_tac [`rc`, `u`] >> gvs [] >> metis_tac []
QED

(* Lean: ConLeche.RecStage.ruleOutOf  Verify_Inductives_RecStage.lean:197 *)
Theorem CL_RecStage_ruleOutOf:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (R:(CL_ConstantVal # (num # CL_Level)) list).
    CL_RecStage mode FF env p rs R ==>
    (!(c:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       oEL c rs = SOME r ==>
       (!(rhs:CL_Expr).
          MEM rhs (FST (SND r)) ==>
          (?(i:num) (rc:CL_RecShape).
             oEL i (FST (SND r)) = SOME rhs /\
             oEL c p.recs = SOME rc /\
             CL_RuleOutOk mode FF
               (CL_consBlockRecsBare p 0
                  (MAP
                     (\(r1:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                        (FST r1, FST (SND (SND r1))))
                     rs)
                  env)
               rc.cvR
               rhs)))
Proof
  rw [CL_RecStage_def,recstage_mem_oEL] >>
  qpat_x_assum `!c r i rhs. _ ==> _ ==> ?rc. _` (drule_all_then strip_assume_tac) >>
  metis_tac []
QED

(* Lean: ConLeche.recStageG_tyGen  Verify_Inductives_RecStage.lean:218 *)
Theorem CL_recStageG_tyGen:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list).
    CL_RecStageG mode FF env p rs ==>
    (!(i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       oEL i rs = SOME r ==>
       (?(rc:CL_RecShape) (u:CL_Level).
          oEL i p.recs = SOME rc /\
          (?(x:CL_Expr list # CL_Expr # CL_Expr # CL_Expr # CL_ConstantVal).
             CL_RecTyGen mode FF env p F i rc (FST r) (FST (SND (SND r))) u (FST x) (FST (SND x))
               (FST (SND (SND x)))
               (FST (SND (SND (SND x))))
               (SND (SND (SND (SND x)))) /\
             T)))
Proof
  rw [CL_RecStageG_def] >>
  drule_all_then strip_assume_tac CL_RecStage_tyGenAt >>
  metis_tac []
QED

(* Lean: ConLeche.recStage_facts  Verify_Inductives_RecStage.lean:228 *)
Theorem CL_recStage_facts:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list).
    CL_RecStageG mode FF env p rs ==>
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==>
       ~CL_Expr_hasFvar (FST r).type /\
       CL_Expr_allLevelParamsDefined (FST r).levelParams (FST r).type /\
       CL_Expr_constsResolve env (FST r).type /\
       CL_Expr_looseBVarsBounded 0 (FST r).type /\
       (!(rhs:CL_Expr).
          MEM rhs (FST (SND r)) ==>
          ~CL_Expr_hasFvar rhs /\
          CL_Expr_allLevelParamsDefined (FST r).levelParams rhs /\
          CL_Expr_constsResolve
            (CL_consBlockRecsBare p 0
               (MAP
                  (\(r1:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                     (FST r1, FST (SND (SND r1))))
                  rs)
               env)
            rhs /\
          CL_Expr_looseBVarsBounded 0 rhs))
Proof
  rpt gen_tac >> simp [CL_RecStageG_def] >> strip_tac >>
  gen_tac >> disch_tac >>
  `?c. oEL c rs = SOME r` by metis_tac [recstage_mem_oEL] >>
  pop_assum strip_assume_tac >>
  drule_all_then strip_assume_tac CL_RecStage_tyGenAt >>
  qpat_x_assum `CL_RecTyGen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp [CL_RecTyGen_def,CL_ConstChecked_def] >>
  strip_tac >> simp [] >>
  rpt gen_tac >> disch_tac >>
  drule_all_then strip_assume_tac CL_RecStage_ruleOutOf >>
  gvs [CL_RuleOutOk_def]
QED

(* Lean: ConLeche.recStage_reserved  Verify_Inductives_RecStage.lean:251 *)
Theorem CL_recStage_reserved:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list).
    CL_RecStageG mode FF env p rs ==>
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==> ~CL_reservedRecName (FST r).name)
Proof
  rw [CL_RecStageG_def,recstage_mem_oEL] >>
  drule_all_then strip_assume_tac CL_RecStage_tyGenAt >>
  qpat_x_assum `CL_RecTyGen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_RecTyGen_def]) >>
  `(FST r).name = rc.cvR.name` by fs [CL_ConstChecked_def] >>
  `CL_RecPinsF p` by fs [CL_RecStage_def] >>
  `MEM rc p.recs` by metis_tac [recstage_mem_oEL] >>
  fs [CL_RecPinsF_def,CL_blockRecNamesUnreserved_def,EVERY_MEM] >>
  metis_tac []
QED

(* Lean: ConLeche.recStageG_recNames  Verify_Inductives_RecStage.lean:262 *)
Theorem CL_recStageG_recNames:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list).
    CL_RecStageG mode FF env p rs ==>
    CL_RecPinsF p /\
    LENGTH rs = LENGTH p.recs /\
    (!(i:num).
       i < LENGTH p.recs ==>
       (?(rc:CL_RecShape) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL i p.recs = SOME rc /\
          oEL i rs = SOME r /\
          (FST r).name = rc.cvR.name /\
          (?(cv0:CL_ConstantVal).
             cv0.name = rc.cvR.name /\
             cv0.levelParams = rc.cvR.levelParams /\
             CL_ConstChecked mode FF env cv0 (FST r)) /\
          p.nP <= CL_BlockShape_rulePrefixAt p i /\
          (?(nIdx:num). CL_BlockShape_majorIdxAt p i = CL_BlockShape_rulePrefixAt p i + nIdx)))
Proof
  rpt gen_tac >> simp [CL_RecStageG_def] >> strip_tac >>
  `CL_RecPinsF p /\ LENGTH rs = LENGTH p.recs` by fs [CL_RecStage_def] >>
  simp [] >> rpt strip_tac >>
  `oEL i rs = SOME (EL i rs)` by fs [oEL_EQ_EL] >>
  drule_all_then strip_assume_tac CL_RecStage_tyGenAt >>
  qpat_x_assum `CL_RecTyGen _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_RecTyGen_def]) >>
  qexistsl_tac [`rc`, `EL i rs`] >> simp [] >>
  rpt conj_tac >> simp [] >>
  TRY (FIRST [qexists_tac `SND (SND (SND (SND x')))`,
              qexists_tac `FST (SND (SND (EL i rs)))`]) >>
  simp [] >> fs [CL_ConstChecked_def]
QED

(* Lean: ConLeche.recStage_names  Verify_Inductives_RecStage.lean:279 *)
Theorem CL_recStage_names:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list).
    CL_RecStageG mode FF env p rs ==>
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==> (?(rc:CL_RecShape). MEM rc p.recs /\ (FST r).name = rc.cvR.name))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  simp [Once recstage_mem_oEL] >> strip_tac >>
  drule_then strip_assume_tac CL_recStageG_recNames >>
  `i < LENGTH p.recs` by fs [oEL_EQ_EL] >>
  first_x_assum (drule_then strip_assume_tac) >>
  metis_tac [recstage_mem_oEL,optionTheory.SOME_11]
QED

(* Lean: ConLeche.recStage_bareCons_envWF  Verify_Inductives_RecStage.lean:292 *)
Theorem CL_recStage_bareCons_envWF:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list).
    CL_RecStageG mode FF env p rs ==>
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==>
       (!(m:num) (env':CL_Env).
          CL_EnvWF env' ==>
          CL_Expr_constsResolve env' (FST r).type ==>
          CL_EnvWF
            <| consts := (CL_ConstantInfo_recInfo (FST r) (CL_BlockShape_majorIdxAt p m)
                          (CL_BlockShape_rulePrefixAt p m)
                          F
                          [] ::
                          env'.consts) ;
               tables := env'.tables |>))
Proof
  rpt strip_tac >>
  drule_all_then strip_assume_tac CL_recStage_facts >>
  drule_all_then assume_tac CL_recStage_reserved >>
  `CL_LitShapeAt (FST r)` by metis_tac [CL_litShapeAt_of_reservedRec] >>
  irule CL_EnvWF_cons >>
  simp [CL_IndWF_def,CL_CtorWF_def,CL_RuleWF_def,CL_ConstWF_def,
        CL_ConstantInfo_toConstantVal_def] >>
  rpt conj_tac
  >~ [`CL_litShapeOk _`]
  >- (qpat_x_assum `CL_LitShapeAt _` mp_tac >>
      simp [CL_LitShapeAt_def] >>
      disch_then irule >> simp [CL_ConstantInfo_toConstantVal_def]) >>
  irule CL_Expr_constsResolve_mono >> simp []
QED

(* Lean: ConLeche.recStage_envWF_consR  Verify_Inductives_RecStage.lean:310 *)
Theorem CL_recStage_envWF_consR:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list).
    CL_EnvWF env ==>
    CL_RecStageG mode FF env p rs ==>
    (!(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (fireOf:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> CL_RecRuleFire).
       CL_RecRulesShape R rs fireOf ==>
       (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL j rs = SOME r ==>
          (!(lvls:CL_Level list) (pins:CL_Expr list).
             fireOf j r = CL_RecRuleFire_nested lvls pins ==>
             CL_NestedRead (\(x:CL_Expr). CL_Expr_constsResolve env x) (FST r).levelParams (FST r).type
               (CL_BlockShape_majorIdxAt p j)
               (CL_BlockShape_rulePrefixAt p j)
               (LENGTH pins)
               lvls
               pins)) ==>
       CL_EnvWF (CL_consBlockRecsR R p 0 rs env))
Proof
  rpt strip_tac >> irule CL_envWF_consBlockRecsR >>
  rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC)
  >- (rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
      qpat_x_assum `CL_RecRulesShape _ _ _`
        (drule_all_then strip_assume_tac o REWRITE_RULE [CL_RecRulesShape_def]) >>
      gvs [CL_RecStageG_def,CL_RecStage_def] >>
      qpat_x_assum `!c r i rhs ctor. _ ==> _ ==> _ ==> _`
        (drule_all_then ACCEPT_TAC))
  >- (rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
      qpat_x_assum `CL_RecRulesShape _ _ _`
        (drule_all_then strip_assume_tac o REWRITE_RULE [CL_RecRulesShape_def]) >>
      gvs [] >> metis_tac [recstage_mem_oEL])
  >- (rpt strip_tac >> irule CL_litShapeAt_of_reservedRec >>
      drule_all_then ACCEPT_TAC CL_recStage_reserved) >>
  drule_then ACCEPT_TAC CL_recStage_facts
QED

(* Lean: ConLeche.recStage_cvFacts  Verify_Inductives_RecStage.lean:330 *)
Theorem CL_recStage_cvFacts:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list).
    CL_RecStageG mode FF env p rs ==>
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==> CL_Env_findQ env (FST r).name = NONE)
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  simp [Once recstage_mem_oEL] >> strip_tac >>
  drule_then strip_assume_tac CL_recStageG_recNames >>
  `i < LENGTH p.recs` by fs [oEL_EQ_EL] >>
  first_x_assum (drule_then strip_assume_tac) >>
  gvs [CL_ConstChecked_def]
QED

(* Lean: ConLeche.recStage_opName  Verify_Inductives_RecStage.lean:345 *)
Theorem CL_recStage_opName:
  !(mode:CL_CheckMode) (FF:num) (env:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list).
    CL_RecStageG mode FF env p rs ==>
    (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
       MEM r rs ==> ~CL_natOpName (FST r).name)
Proof
  rpt strip_tac >> drule_all_then mp_tac CL_recStage_reserved >>
  fs [CL_reservedRecName_def,CL_natOpName_def] >> metis_tac []
QED
