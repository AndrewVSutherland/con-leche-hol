Theory CL3_Verify_Inductives_GenRecRun_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_ClassRead
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Env
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_FEnv CLT_Kernel_ExprOps CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_CheckerBase_1 CL3_Verify_Inductives_GenRecRun_1
  CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4
  CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem stage_oEL_map[local]:
  !f n l. oEL n (MAP f l) = OPTION_MAP f (oEL n l)
Proof
  simp [oEL_THM, EL_MAP, COND_RAND]
QED

Theorem stage_consBlockRecsBareF_ok[local]:
  !l p n fe. CL_FEnv_ok fe ==> CL_FEnv_ok (CL_consBlockRecsBareF p n l fe)
Proof
  Induct >> simp [CL_consBlockRecsBareF_def] >>
  Cases_on `h` >> rw [CL_consBlockRecsBareF_def] >>
  first_x_assum irule >> simp [CL_FEnv_ok_push]
QED

Theorem stage_classFeR_ok[local]:
  !p Ms cvGs cs fe. CL_FEnv_ok fe ==> CL_FEnv_ok (CL_classFeR p Ms cvGs cs fe)
Proof
  simp [CL_classFeR_def, stage_consBlockRecsBareF_ok]
QED

Theorem stage_ctor_fields[local]:
  CL_ClassCtorRun mode FF env p formerTys rd Ms c ctor x E e0 s ihs fvs out ==>
  x.nF = SND ctor /\ x.cv = FST ctor
Proof
  simp [CL_ClassCtorRun_def] >> strip_tac >>
  qpat_x_assum `x = _` (fn h =>
    mp_tac (AP_TERM ``\z:CL_ClassCtor. (z.nF,z.cv)`` h)) >> simp []
QED

(* Lean: ConLeche.genStageRuleAt  Verify_Inductives_GenRecRun.lean:920 *)
Theorem CL_genStageRuleAt:
  !(mode:CL_CheckMode) (FF:num) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (nb:bool) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (params:CL_Expr list) (tbl:CL_NestCtorNf list) (rd:CL_ClassRead) (Ms0:CL_TargetMajor list) (R:CL_ConstantVal list # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
       CL_GenStageRun mode FF fe p nb params tbl rd Ms0 block out (FST R) (FST (SND R)) (FST (SND (SND R)))
         (FST (SND (SND (SND R))))
         (FST (SND (SND (SND (SND R)))))
         (SND (SND (SND (SND (SND R))))) ==>
       (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL j (CL_tgtRs out) = SOME r ==>
          (!(i:num) (ctor:CL_ConstantVal # num).
             oEL i (SND (SND (SND r))) = SOME ctor ==>
             (!(rhs:CL_Expr).
                oEL i (FST (SND r)) = SOME rhs ==>
                (?(rc:CL_RecShape) (c:num) (x:CL_ClassCtor) (gen:CL_Expr).
                   oEL j p.recs = SOME rc /\
                   oEL j rd.recCls = SOME c /\
                   oEL j (SND (SND (SND (SND (SND R))))) = SOME (FST r) /\
                   oEL j out =
                     SOME
                       (FST r,
                        (CL_List_getD (CL_GenStageRun_g mode FF fe p nb params tbl rd Ms0 block out R).cls c
                           CL_instInhabitedTargetMajor,
                         FST (SND r))) /\
                   SND (SND (SND r)) =
                     (CL_List_getD (CL_GenStageRun_g mode FF fe p nb params tbl rd Ms0 block out R).cls c CL_instInhabitedTargetMajor).ctors /\
                   c < LENGTH (FST (SND R)) /\
                   oEL i
                     (CL_List_getD (CL_GenStageRun_g mode FF fe p nb params tbl rd Ms0 block out R).ctors c
                        []) =
                     SOME x /\
                   (?(x1:CL_NestCtorNf list # CL_NestCtorNf # num # (num # num) list # CL_Expr list # CL_Expr).
                      CL_ClassCtorRun mode FF fe.env p
                        (MAP (\(x2:CL_ConstantVal). x2.type) (CL_BlockShape_formers p))
                        rd
                        (FST (SND R))
                        c
                        ctor
                        x
                        (FST x1)
                        (FST (SND x1))
                        (FST (SND (SND x1)))
                        (FST (SND (SND (SND x1))))
                        (FST (SND (SND (SND (SND x1)))))
                        (SND (SND (SND (SND (SND x1))))) /\
                      T) /\
                   (?(x1:CL_Expr).
                      CL_ClassRecTyRun mode FF fe
                        (CL_GenStageRun_g mode FF fe p nb params tbl rd Ms0 block out R)
                        (CL_BlockShape_k p)
                        rc
                        c
                        (FST r)
                        x1 /\
                      T) /\
                   x.nF = SND ctor /\
                   x.cv = FST ctor /\
                   CL_classGenRule (CL_GenStageRun_g mode FF fe p nb params tbl rd Ms0 block out R)
                     (CL_classRecOf rd.recCls (SND (SND (SND (SND (SND R))))))
                     (MAP CL_Level_param (FST r).levelParams)
                     c
                     x =
                     SOME gen /\
                   (?(x1:CL_Expr list # CL_Expr # CL_Expr).
                      CL_ClassRuleRun mode FF fe
                        (CL_classFeR p (FST (SND R)) (SND (SND (SND (SND (SND R))))) rd.recCls fe)
                        (FST r)
                        ((CL_GenStageRun_g mode FF fe p nb params tbl rd Ms0 block out R).nP +
                           LENGTH (CL_GenStageRun_g mode FF fe p nb params tbl rd Ms0 block out R).slots +
                           x.nF)
                        gen
                        rhs
                        (FST x1)
                        (FST (SND x1))
                        (SND (SND x1)) /\
                      T))))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> PairCases_on `R` >>
  simp [CL_GenStageRun_def, CL_GenStageRun_g_def] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >> rpt strip_tac >>
  `CL_FEnv_ok (CL_classFeR p R1 R5 rd.recCls fe)` by simp [stage_classFeR_ok] >>
  drule_all_then strip_assume_tac CL_classRecsRulesOk_run >>
  drule_all_then strip_assume_tac CL_classRecTysOk_run >>
  `j < LENGTH out` by
    (qpat_x_assum `oEL j (CL_tgtRs out) = _` mp_tac >>
     simp [oEL_EQ_EL, CL_tgtRs_def]) >>
  `j < LENGTH p.recs` by metis_tac [MIN_LT] >>
  `oEL j p.recs = SOME (EL j p.recs)` by simp [oEL_THM] >>
  qpat_x_assum `!i rc. oEL i p.recs = _ ==> _`
    (qspecl_then [`j`, `EL j p.recs`] mp_tac) >> simp [] >> strip_tac >>
  qpat_x_assum `!i cvG c. oEL i R5 = _ ==> _`
    (qspecl_then [`j`, `cvG`, `c`] mp_tac) >> simp [] >> strip_tac >>
  `oEL j (CL_tgtRs out) =
    SOME (cvG, rhss,
      (CL_List_getD (CL_genRecGen p params R1 R3 rd R2 R4).cls c CL_instInhabitedTargetMajor).nIdx,
      (CL_List_getD (CL_genRecGen p params R1 R3 rd R2 R4).cls c CL_instInhabitedTargetMajor).ctors)` by
    (qpat_x_assum `oEL j (CL_tgtRs out) = _` (K ALL_TAC) >>
     simp [CL_tgtRs_def, stage_oEL_map]) >>
  gvs [] >>
  `c < LENGTH R1` by
    (CCONTR_TAC >>
     qpat_x_assum `oEL i _ = SOME ctor`
       mp_tac >>
     simp [CL_genRecGen_def, CL_List_getD_def, oEL_THM,
           CL_Option_getD_def, CL_instInhabitedTargetMajor_def, oEL_def]) >>
  drule_then strip_assume_tac CL_classesCtors_run >>
  `oEL c R1 = SOME (EL c R1)` by simp [oEL_THM] >>
  qpat_x_assum `!i M. oEL i R1 = _ ==> _`
    (qspecl_then [`c`, `EL c R1`] mp_tac) >> simp [] >> strip_tac >>
  drule_then strip_assume_tac CL_classCtorsOf_run >>
  `(CL_genRecGen p params R1 R3 rd R2 R4).cls = R1 /\
   (CL_genRecGen p params R1 R3 rd R2 R4).ctors = R2` by simp [CL_genRecGen_def] >>
  gvs [CL_List_getD_def, CL_Option_getD_def] >>
  qpat_x_assum `!j ctor. oEL j (EL c R1).ctors = _ ==> _`
    (qspecl_then [`i`, `ctor`] mp_tac) >> simp [] >> strip_tac >>
  rename1 `oEL i xs = SOME xx` >>
  drule_all_then strip_assume_tac CL_classRulesOk_run >>
  qpat_x_assum `!j x. oEL j xs = _ ==> _` (qspecl_then [`i`, `xx`] mp_tac) >>
  simp [] >> strip_tac >> gvs [] >>
  `xx.nF = SND ctor /\ xx.cv = FST ctor` by
    (drule_then irule stage_ctor_fields) >>
  simp [] >> metis_tac []
QED

(* Lean: ConLeche.genStageRuleBinds  Verify_Inductives_GenRecRun.lean:991 *)
Theorem CL_genStageRuleBinds:
  !(mode:CL_CheckMode) (FF:num) (fe:CL_FEnv).
    CL_FEnv_ok fe ==>
    (!(p:CL_BlockShape) (nb:bool) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (params:CL_Expr list) (tbl:CL_NestCtorNf list) (rd:CL_ClassRead) (Ms0:CL_TargetMajor list) (R:CL_ConstantVal list # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
       CL_GenStageRun mode FF fe p nb params tbl rd Ms0 block out (FST R) (FST (SND R)) (FST (SND (SND R)))
         (FST (SND (SND (SND R))))
         (FST (SND (SND (SND (SND R)))))
         (SND (SND (SND (SND (SND R))))) ==>
       (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL j (CL_tgtRs out) = SOME r ==>
          (!(i:num) (ctor:CL_ConstantVal # num).
             oEL i (SND (SND (SND r))) = SOME ctor ==>
             (!(rhs:CL_Expr).
                oEL i (FST (SND r)) = SOME rhs ==>
                CL_BlockShape_rulePrefixAt p j <= CL_BlockShape_majorIdxAt p j /\
                IS_SOME (CL_Expr_stripLams (CL_BlockShape_rulePrefixAt p j + SND ctor) rhs)))))
Proof
  rpt strip_tac >> drule_all_then strip_assume_tac CL_genStageRuleAt >>
  gvs [CL_BlockShape_rulePrefixAt_def, CL_BlockShape_majorIdxAt_def,
      CL_List_getD_def, CL_Option_getD_def, CL_ClassRecTyRun_def,
      CL_ClassRuleRun_def] >> metis_tac [IS_SOME_DEF]
QED

(* Lean: ConLeche.GenRecRun.toStage  Verify_Inductives_GenRecRun.lean:1009 *)
Definition CL_GenRecRun_toStage_def:
  (CL_GenRecRun_toStage : CL_CheckMode -> num -> CL_FEnv -> CL_Env -> CL_FEnv -> CL_BlockShape -> bool -> CL_NestState -> CL_ConstantInfo list -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list -> CL_ConstantVal list # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list)
    (mode:CL_CheckMode)
    (FF:num)
    (fe1:CL_FEnv)
    (env1:CL_Env)
    (fe:CL_FEnv)
    (p:CL_BlockShape)
    (nb:bool)
    (pos:CL_NestState)
    (block:CL_ConstantInfo list)
    (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)
    (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list) =
    (FST R,
     FST (SND (SND (SND (SND (SND (SND (SND R))))))),
     FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))),
     FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))),
     FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))),
     SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
End

fun lift_stage_rule th =
  rpt gen_tac >> strip_tac >> strip_tac >>
  (fn (asl, w) =>
    let
      val rr = valOf (List.find (fn v => fst (dest_var v) = "R")
                       (free_varsl (w :: asl)))
    in
      qpat_x_assum `CL_FEnv_ok fe` (fn h =>
        mp_tac (Q.SPECL
          [`p`, `nb`, `block`, `out`, `(FST (SND (SND ^rr))).params`,
           `(FST (SND (SND (SND (SND (SND (SND ^rr))))))).ctorNfs`,
           `FST (SND ^rr)`, `FST (SND (SND (SND (SND (SND ^rr)))))`,
           `CL_GenRecRun_toStage mode FF fe1 env1 fe p nb pos block out ^rr`]
          (MATCH_MP (Q.SPECL [`mode`, `FF`, `fe`] th) h))) (asl, w)
    end) >>
  simp [CL_GenStageRun_g_def, CL_GenRecRun_toStage_def, CL_GenRecRun_g_def] >>
  impl_tac >> fs [CL_GenStageRun_def, CL_GenRecRun_def];

(* Lean: ConLeche.genRuleAt  Verify_Inductives_GenRecRun.lean:1030 *)
Theorem CL_genRuleAt:
  !(mode:CL_CheckMode) (FF:num) (fe1:CL_FEnv) (env1:CL_Env) (fe:CL_FEnv) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_FEnv_ok fe ==>
    CL_GenRecRun mode FF fe1 env1 fe p nb pos block out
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
    (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL j (CL_tgtRs out) = SOME r ==>
          (!(i:num) (ctor:CL_ConstantVal # num).
             oEL i (SND (SND (SND r))) = SOME ctor ==>
             (!(rhs:CL_Expr).
                oEL i (FST (SND r)) = SOME rhs ==>
                (?(rc:CL_RecShape) (c:num) (x:CL_ClassCtor) (gen:CL_Expr).
                   oEL j p.recs = SOME rc /\
                   oEL j (FST (SND R)).recCls = SOME c /\
                   oEL j (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) = SOME (FST r) /\
                   oEL j out =
                     SOME
                       (FST r,
                        (CL_List_getD (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R).cls c
                           CL_instInhabitedTargetMajor,
                         FST (SND r))) /\
                   SND (SND (SND r)) =
                     (CL_List_getD (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R).cls c CL_instInhabitedTargetMajor).ctors /\
                   c < LENGTH (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) /\
                   oEL i
                     (CL_List_getD (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R).ctors c
                        []) =
                     SOME x /\
                   (?(x1:CL_NestCtorNf list # CL_NestCtorNf # num # (num # num) list # CL_Expr list # CL_Expr).
                      CL_ClassCtorRun mode FF fe.env p
                        (MAP (\(x2:CL_ConstantVal). x2.type) (CL_BlockShape_formers p))
                        (FST (SND R))
                        (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
                        c
                        ctor
                        x
                        (FST x1)
                        (FST (SND x1))
                        (FST (SND (SND x1)))
                        (FST (SND (SND (SND x1))))
                        (FST (SND (SND (SND (SND x1)))))
                        (SND (SND (SND (SND (SND x1))))) /\
                      T) /\
                   (?(x1:CL_Expr).
                      CL_ClassRecTyRun mode FF fe
                        (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R)
                        (CL_BlockShape_k p)
                        rc
                        c
                        (FST r)
                        x1 /\
                      T) /\
                   x.nF = SND ctor /\
                   x.cv = FST ctor /\
                   CL_classGenRule (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R)
                     (CL_classRecOf (FST (SND R)).recCls (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))))
                     (MAP CL_Level_param (FST r).levelParams)
                     c
                     x =
                     SOME gen /\
                   (?(x1:CL_Expr list # CL_Expr # CL_Expr).
                      CL_ClassRuleRun mode FF fe
                        (CL_classFeR p (FST (SND (SND (SND (SND (SND (SND (SND R)))))))) (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) (FST (SND R)).recCls fe)
                        (FST r)
                        ((CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R).nP +
                           LENGTH (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R).slots +
                           x.nF)
                        gen
                        rhs
                        (FST x1)
                        (FST (SND x1))
                        (SND (SND x1)) /\
                      T)))))
Proof
  lift_stage_rule CL_genStageRuleAt
QED

(* Lean: ConLeche.genRuleBinds  Verify_Inductives_GenRecRun.lean:1055 *)
Theorem CL_genRuleBinds:
  !(mode:CL_CheckMode) (FF:num) (fe1:CL_FEnv) (env1:CL_Env) (fe:CL_FEnv) (p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_FEnv_ok fe ==>
    CL_GenRecRun mode FF fe1 env1 fe p nb pos block out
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
    (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
          oEL j (CL_tgtRs out) = SOME r ==>
          (!(i:num) (ctor:CL_ConstantVal # num).
             oEL i (SND (SND (SND r))) = SOME ctor ==>
             (!(rhs:CL_Expr).
                oEL i (FST (SND r)) = SOME rhs ==>
                CL_BlockShape_rulePrefixAt p j <= CL_BlockShape_majorIdxAt p j /\
                IS_SOME (CL_Expr_stripLams (CL_BlockShape_rulePrefixAt p j + SND ctor) rhs))))
Proof
  lift_stage_rule CL_genStageRuleBinds
QED
