Theory CL3_Model_Inductives_TargetNodeCalls_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Name
  CLT_SetTheory_Core CLT_SetTheory_Derive_LfpTuple CLT_Term_Syntax CLT_SetTheory_Derive_Pt CLT_Semantics_Interp
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env CLT_Model_Env_EnvModel CLT_Verify_Denote CLT_Kernel_Expr
  CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Inductives_BlockShape CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_SetModel_NestRec_1
  CL3_SetModel_NestRec_2 CL3_SetModel_NestRec_3 CL3_SetModel_NestRec_4 CL3_Model_Inductives_TargetNestKit_1
  CL3_Model_Inductives_TargetNodeAdm_1 CL3_Model_Inductives_TargetNodeAdm_2
  CL3_Model_Inductives_TargetNodeAdm_3 CL3_Model_Inductives_TargetNodeAdm_4 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_TargetNodeTie_1 CL3_Model_Inductives_TargetNodeTie_2
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_TargetNodeRb_1 CL3_Semantics_NoBVar_1 CL3_Model_Inductives_NestPosMono_1
  CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_TargetClasses_1 CL3_Model_Inductives_TargetClasses_2
  CL3_Model_Inductives_TargetClasses_3 CL3_Model_Inductives_TargetClasses_4
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
  CL3_Model_Inductives_TargetClasses_7 CL3_Model_Inductives_TargetClasses_8
  CL3_Model_Inductives_TargetNodeCalls_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.lfpSClause_carrier_of  Model_Inductives_TargetNodeCalls.lean:77 *)
Theorem CL_Model_lfpSClause_carrier_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(D:'V CL_Model_LfpDatum) (psi:CL_Name -> num) (rhop:num -> 'V) (Is:num -> 'V).
       (!(c:num). c < D.N ==> CL_Model_LfpDatum_idx L D psi rhop c = Is c) ==>
       (!(m:num). m < D.N ==>
          CL_SetTheory_SClause_carrier L (CL_Model_lfpSClause L D psi Is) rhop m = CL_Model_LfpDatum_carrier L D psi rhop m))
Proof
  rw [CL_SetTheory_SClause_carrier_def, CL_Model_lfpSClause_def,
      CL_Model_LfpDatum_carrier_def] >>
  CONV_TAC SYM_CONV >>
  irule CL_Model_lfpTuple_congr_Is >> simp []
QED

Theorem nodeHv_length[local]:
  LENGTH (CL_Model_nodeHv acval envC ctx psi prog d) =
    LENGTH ctx.names + LENGTH prog
Proof
  simp [CL_Model_nodeHv_def, LENGTH_COUNT_LIST, CL_NestCtx_hiAt_def]
QED

(* Lean: ConLeche.Model.trueVal_param  Model_Inductives_TargetNodeCalls.lean:93 *)
Theorem CL_Model_trueVal_param:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(ctx:CL_NestCtx) (psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list).
          ctx.nP <= LENGTH xs ==>
          (!(prog:CL_NestHole list) (v:num).
             v < ctx.nP ==>
             CL_Model_trueVal L envC mpC ctx psi rho xs prog (CL_NestCtx_hiAt ctx (LENGTH prog) - 1 - v) =
               CL_List_getD xs v (CL_SetTheory_pt L))))
Proof
  rpt strip_tac >>
  PURE_REWRITE_TAC
    [CL_Model_trueVal_def, CL_Model_nodeTrueVal_def, CL_Semantics_consList_append] >>
  qabbrev_tac `ys = MAP (CL_Semantics_interp L (CL_Semantics_consList xs rho))
    (CL_Model_nodeHv (FST mpC) envC ctx psi prog (LENGTH xs))` >>
  `LENGTH ys = LENGTH ctx.names + LENGTH prog` by
    simp [Abbr`ys`, nodeHv_length] >>
  `CL_NestCtx_hiAt ctx (LENGTH prog) - 1 - v = (ctx.nP - 1 - v) + LENGTH ys` by
    (simp [CL_NestCtx_hiAt_def] >> decide_tac) >>
  pop_assum (fn th => REWRITE_TAC [th]) >>
  REWRITE_TAC [CL_Semantics_consList_apply_add] >>
  `ctx.nP - 1 - v < LENGTH (TAKE ctx.nP xs)` by
    (simp [LENGTH_TAKE] >> decide_tac) >>
  `LENGTH (TAKE ctx.nP xs) - 1 - (ctx.nP - 1 - v) = v` by
    (simp [LENGTH_TAKE] >> decide_tac) >>
  `CL_Semantics_consList (TAKE ctx.nP xs) rho (ctx.nP - 1 - v) =
     CL_List_getD (TAKE ctx.nP xs) v (CL_SetTheory_pt L)` by
    metis_tac [CL_Semantics_consList_getD_of_lt] >>
  `v < LENGTH xs` by decide_tac >>
  simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM, LENGTH_TAKE, EL_TAKE]
QED

(* Lean: ConLeche.Model.trueVal_tail  Model_Inductives_TargetNodeCalls.lean:112 *)
Theorem CL_Model_trueVal_tail:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(ctx:CL_NestCtx) (psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list).
          ctx.nP <= LENGTH xs ==>
          (!(prog:CL_NestHole list) (q:num).
             CL_Model_trueVal L envC mpC ctx psi rho xs prog (q + CL_NestCtx_hiAt ctx (LENGTH prog)) = rho q)))
Proof
  rpt strip_tac >>
  PURE_REWRITE_TAC [CL_Model_trueVal_def, CL_Model_nodeTrueVal_def] >>
  `LENGTH (TAKE ctx.nP xs ++ MAP (CL_Semantics_interp L (CL_Semantics_consList xs rho))
      (CL_Model_nodeHv (FST mpC) envC ctx psi prog (LENGTH xs))) =
   CL_NestCtx_hiAt ctx (LENGTH prog)` by
    (simp [LENGTH_TAKE, nodeHv_length, CL_NestCtx_hiAt_def] >> decide_tac) >>
  pop_assum (fn th => PURE_REWRITE_TAC [GSYM th, CL_Semantics_consList_apply_add]) >>
  REFL_TAC
QED

(* Lean: ConLeche.Model.parTail_of_agree  Model_Inductives_TargetNodeCalls.lean:122 *)
Theorem CL_Model_parTail_of_agree:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(ctx:CL_NestCtx) (psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list).
          ctx.nP <= LENGTH xs ==>
          (!(prog:CL_NestHole list) (sigma:num -> 'V).
             CL_Semantics_AgreeOff
               (CL_Model_holeP (CL_NestCtx_hiAt ctx (LENGTH prog)) ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)))
               sigma
               (CL_Model_trueVal L envC mpC ctx psi rho xs prog) ==>
             (!(v:num).
                v < ctx.nP ==>
                sigma (CL_NestCtx_hiAt ctx (LENGTH prog) - 1 - v) = CL_List_getD xs v (CL_SetTheory_pt L)) /\
             (!(q:num). sigma (q + CL_NestCtx_hiAt ctx (LENGTH prog)) = rho q))))
Proof
  PURE_REWRITE_TAC [CL_Semantics_AgreeOff_def] >>
  rpt strip_tac
  >- (`~CL_Model_holeP (CL_NestCtx_hiAt ctx (LENGTH prog)) ctx.nP
         (CL_NestCtx_hiAt ctx (LENGTH prog)) (CL_NestCtx_hiAt ctx (LENGTH prog) - 1 - v)` by
        (simp [CL_Model_holeP_def, CL_NestCtx_hiAt_def] >> decide_tac) >>
      qpat_x_assum `!i. _ ==> sigma i = _`
        (qspec_then `CL_NestCtx_hiAt ctx (LENGTH prog) - 1 - v` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> disch_then SUBST1_TAC >>
      irule CL_Model_trueVal_param >> simp [])
  >- (`~CL_Model_holeP (CL_NestCtx_hiAt ctx (LENGTH prog)) ctx.nP
         (CL_NestCtx_hiAt ctx (LENGTH prog)) (q + CL_NestCtx_hiAt ctx (LENGTH prog))` by
        (simp [CL_Model_holeP_def] >> decide_tac) >>
      qpat_x_assum `!i. _ ==> sigma i = _`
        (qspec_then `q + CL_NestCtx_hiAt ctx (LENGTH prog)` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> disch_then SUBST1_TAC >>
      irule CL_Model_trueVal_tail >> simp [])
QED

(* Lean: ConLeche.Model.tgtClsG_of_mem  Model_Inductives_TargetNodeCalls.lean:137 *)
Theorem CL_Model_tgtClsG_of_mem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (envC:CL_Env) (p:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list) (c:num) (t:'V).
       L.Mem t (CL_Model_tgtClsIs L d Dc mc cvc acval envC p out psi rho xs c) ==>
       CL_Model_tgtClsG L d acval envC p out psi rho xs c)
Proof
  metis_tac [CL_Model_tgtClsIs_guard]
QED
