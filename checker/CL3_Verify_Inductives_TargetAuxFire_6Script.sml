Theory CL3_Verify_Inductives_TargetAuxFire_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Kernel_Level CLT_Kernel_Name CLT_Verify_Inductives_NestedRead CLT_Verify_Shift CL_Verify_Subst_1
  CLT3_Kernel_Env CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_Positivity CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Basis_Names CLT3_Kernel_Inductives_BlockInstall CL3_Kernel_ExprOps_1
  CL3_Kernel_ExprOps_2 CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2
  CL3_Verify_Inductives_GenRecRun_3 CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5
  CL3_Verify_Inductives_GenRecRun_6 CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Verify_Denote_OpenVars_1 CL3_Verify_Inductives_RecCheckRun_1 CL3_Verify_Inductives_RecCheckRun_2
  CL3_Verify_Inductives_PositivityInv_1 CL3_Verify_Inductives_PositivityInv_2
  CL3_Verify_Inductives_PositivityInv_3 CL3_Verify_Denote_TeleOpen_1 CL3_Kernel_CheckerBase_1
  CL3_Verify_Inductives_TargetAuxFire_1 CL3_Verify_Inductives_TargetAuxFire_2
  CL3_Verify_Inductives_TargetAuxFire_3 CL3_Verify_Inductives_TargetAuxFire_4
  CL3_Verify_Inductives_TargetAuxFire_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.GenRecRun.stage  Verify_Inductives_TargetAuxFire.lean:668 *)
Definition CL_GenRecRun_stage_def:
  (CL_GenRecRun_stage : CL_CheckMode -> num -> CL_FEnv -> CL_Env -> CL_FEnv -> CL_BlockShape -> bool -> CL_NestState -> CL_ConstantInfo list -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list -> CL_ConstantVal list # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list)
    (mode:CL_CheckMode)
    (FF:num)
    (fe1:CL_FEnv)
    (env1:CL_Env)
    (fe:CL_FEnv)
    (p:CL_BlockShape)
    (nestedBit:bool)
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

Theorem CL_targetAuxFire6_params_length:
  CL_blockNestCtx_CheckM p findQ = CL_Except_ok (ctx, holes) ==>
  LENGTH ctx.params = p.nP
Proof
  strip_tac >> drule_then strip_assume_tac CL_blockNestCtx_inv >>
  drule_then strip_assume_tac CL_Verify_openPisAtFvars_stripPis >>
  simp [CL_BlockShape_nestCtx_def]
QED

Theorem CL_targetAuxFire6_out_params:
  CL_targetMajorOf_CheckM ops fe p pfvs fvs mty = CL_Except_ok M ==>
  CL_ClassOutParams p.nP M
Proof
  rw [CL_ClassOutParams_def] >>
  drule_then strip_assume_tac CL_targetMajorOf_run >>
  drule_then (fn th => drule_then strip_assume_tac th) CL_TargetMajorRun_outside_facts >>
  simp []
QED

Theorem CL_targetAuxFire6_mem_oEL:
  !M xs ys. LENGTH xs = LENGTH ys /\ MEM M xs ==>
    ?i. oEL i xs = SOME M /\ oEL i ys = SOME (EL i ys)
Proof
  rw [MEM_EL, oEL_THM] >> qexists_tac `n` >> simp []
QED

(* Lean: ConLeche.GenRecRun.nestedRead  Verify_Inductives_TargetAuxFire.lean:693 *)
(* CL_FEnv_ok fe1: R.majors needs it (as in CL_GenRecRun_majors); fe = mkFEnv env is ok by CL_FEnv_ok_mkFEnv *)
Theorem CL_GenRecRun_nestedRead:
  !(mode:CL_CheckMode) (FF:num) (fe1:CL_FEnv) (env1:CL_Env) (env:CL_Env) (p:CL_BlockShape) (nestedBit:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_FEnv_ok fe1 ==>
    CL_GenRecRun mode FF fe1 env1 (CL_mkFEnv env) p nestedBit pos block out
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
    (!(j:num) (t:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)).
       oEL j out = SOME t ==>
       (FST (SND t)).member = NONE ==>
       CL_NestedRead (\(x:CL_Expr). CL_Expr_constsResolve env x) (FST t).levelParams (FST t).type
         (CL_BlockShape_majorIdxAt p j)
         (CL_BlockShape_rulePrefixAt p j)
         (FST (SND t)).nPc
         (FST (SND t)).lvls
         (MAP (CL_Expr_abstractPrefix (CL_BlockShape_rulePrefixAt p j) 0) (FST (SND t)).ds))
Proof
  rpt gen_tac >> PairCases_on `R` >> simp [CL_GenRecRun_def] >>
  strip_tac >> strip_tac >>
  `LENGTH R2.params = p.nP` by
    (drule CL_targetAuxFire6_params_length >> simp []) >>
  `LENGTH R5 = LENGTH R4` by
    (drule CL_classMajors_run >> disch_then drule >> simp []) >>
  `!M. MEM M R5 ==> CL_ClassOutParams p.nP M` by
    (rpt strip_tac >>
     drule_all_then strip_assume_tac CL_targetAuxFire6_mem_oEL >>
     qpat_x_assum `!i key. oEL i R4 = SOME key ==> _`
       (qspecl_then [`i`, `EL i R4`] mp_tac) >>
     simp [CL_ClassMajorRun_def] >> strip_tac >> gvs [] >>
     drule CL_targetAuxFire6_out_params >> simp []) >>
  qspecl_then [`mode`, `env`, `p`, `nestedBit`, `R2.params`, `R6.ctorNfs`,
    `R1`, `R5`, `block`, `out`, `FF`, `(R0,R7,R8,R9,R10,R11)`]
    mp_tac CL_genStage_nestedRead >>
  simp [CL_GenStageRun_def]
QED

(* Lean: ConLeche.GenRecRun.fire_nestedRead  Verify_Inductives_TargetAuxFire.lean:720 *)
(* CL_FEnv_ok fe1: as for CL_GenRecRun_nestedRead *)
Theorem CL_GenRecRun_fire_nestedRead:
  !(mode:CL_CheckMode) (FF:num) (fe1:CL_FEnv) (env1:CL_Env) (env:CL_Env) (p:CL_BlockShape) (nestedBit:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
    CL_FEnv_ok fe1 ==>
    CL_GenRecRun mode FF fe1 env1 (CL_mkFEnv env) p nestedBit pos block out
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
    (!(j:num) (r:CL_ConstantVal # CL_Expr list # num # (CL_ConstantVal # num) list).
       oEL j (CL_tgtRs out) = SOME r ==>
       !(lvls:CL_Level list) (pins:CL_Expr list).
         CL_tgtFireOf p (CL_tgtMajorsOf out) j r = CL_RecRuleFire_nested lvls pins ==>
         CL_NestedRead (\(x:CL_Expr). CL_Expr_constsResolve env x) (FST r).levelParams (FST r).type
           (CL_BlockShape_majorIdxAt p j)
           (CL_BlockShape_rulePrefixAt p j)
           (CL_tgtMajorsOf out j).nPc lvls pins)
Proof
  rpt strip_tac >>
  `?t. oEL j out = SOME t /\
       r = (FST t, SND (SND t), (FST (SND t)).nIdx, (FST (SND t)).ctors)` by
    (qpat_x_assum `oEL j (CL_tgtRs out) = SOME r` mp_tac >>
     simp [CL_tgtRs_def, oEL_THM, EL_MAP] >> rw []) >>
  `(CL_tgtMajorsOf out j) = FST (SND t)` by
    simp [CL_tgtMajorsOf_def, CL_List_getD_def, CL_Option_getD_def] >>
  drule_then strip_assume_tac CL_tgtFireOf_nested_eq >> gvs [] >>
  qspecl_then [`mode`, `FF`, `fe1`, `env1`, `env`, `p`, `nestedBit`, `pos`,
    `block`, `out`, `R`] mp_tac CL_GenRecRun_nestedRead >>
  simp [] >> disch_then (qspecl_then [`j`, `t`] mp_tac) >> simp []
QED
