Theory CL3_Model_Inductives_TargetCallFrame_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Level CLT3_Kernel_Error CLT3_Kernel_Name CLT_Kernel_Expr CLT3_Kernel_Inductives_Positivity
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_Basis_Names CLT_Kernel_Level CLT_Kernel_Env CLT3_Kernel_ExprOps
  CLT3_Kernel_CheckerBase CLT_Verify_Shift CLT_Kernel_CoreDefs CL_Verify_Denote_IndFrame_1 CLT3_Kernel_Env
  CL_Kernel_ExprOps_1 CLT_Verify_EnvWF CL_Verify_Subst_1 CL_Semantics_Tower_TowerKit_1 CLT_Model_Rules_Inputs
  CLT_Term_Syntax CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_Model_Rules_Motive CL_Model_OpenedCtx_1
  CL_Verify_Denote_ErasedEq_1 CLT_Semantics_Tower_TowerKit CLT_Semantics_Sat CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CLT_Verify_Denote CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Verify_InferLemmas_1
  CL3_Verify_InferLemmas_2 CL3_Verify_InferLemmas_3 CL3_Verify_InferLemmas_4 CL3_Verify_InferLemmas_5
  CL3_Verify_InferLemmas_6 CL3_Verify_InferLemmas_7 CL3_Verify_InferLemmas_8 CL3_Verify_InferLemmas_9
  CL3_Verify_InferLemmas_10 CL3_Verify_InferLemmas_11 CL3_Verify_InferLemmas_12 CL3_Verify_InferLemmas_13
  CL3_Verify_InferLemmas_14 CL3_Verify_InferLemmas_15 CL3_Verify_InferLemmas_16 CL3_Verify_InferLemmas_17
  CL3_Verify_InferLemmas_18 CL3_Verify_InferLemmas_19 CL3_Verify_InferLemmas_20
  CL3_Model_Inductives_TargetRecRead_1 CL3_Model_Inductives_TargetRecRead_2
  CL3_Model_Inductives_TargetRecRead_3 CL3_Model_Inductives_PosFieldLeaf_1 CL3_Model_Inductives_PosFieldLeaf_2
  CL3_Model_Inductives_PosFieldLeaf_3 CL3_Kernel_Inductives_FieldTele_1 CL3_Kernel_Inductives_FieldTele_2
  CL3_Kernel_Inductives_FieldTele_3 CL3_Kernel_CheckerBase_1 CL3_Verify_InferLeaves_1 CL3_Verify_InferLeaves_2
  CL3_Verify_InferLeaves_3 CL3_Verify_InferLeaves_4 CL3_Verify_InferLeaves_5 CL3_Verify_InferLeaves_6
  CL3_Verify_InferLeaves_7 CL3_Verify_Inductives_PosNodes_1 CL3_Model_CtxOkP_1
  CL3_Model_Inductives_NestPosOut_1 CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Model_Inductives_NestPosRed_1
  CL3_Model_Inductives_NestPosRed_2 CL3_Model_Inductives_NestPosRed_3 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.posD_ctors_typed  Model_Inductives_TargetCallFrame.lean:51 *)
Theorem CL_Model_posD_ctors_typed:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (J:CL_PosJ) (ts:CL_PosTree list).
    CL_PosD ops env ctx J ts ==>
    (case J of
       CL_PosJ_ctors prog hi us ds names holes cs =>
           (!(x:CL_ConstantVal # num).
              MEM x cs ==>
              (?(crest:CL_Expr) (ks:CL_NestFieldKind list) (nds:CL_Expr list) (cur:CL_Expr) (ts':CL_PosTree list) (ty:CL_Expr) (u:CL_Level).
                 CL_nestCrest names us ds holes
                   (CL_Expr_instantiateLevelParams (FST x).levelParams us (FST x).type) =
                   SOME crest /\
                 ops.inferType env hi crest = CL_Except_ok ty /\
                 ops.ensureSort env hi ty = CL_Except_ok u /\
                 CL_PosD ops env ctx (CL_PosJ_tele prog hi (SND x) 0 crest ks nds cur) ts' /\
                 (!(t:CL_PosTree). MEM t ts' ==> MEM t ts)))
     | CL_PosJ_frame prog us ds grp =>
           (?(ctors:(CL_ConstantVal # num) list).
              CL_groupCtors ctx (LENGTH ds) (MAP (\(x:CL_Name # CL_Expr). FST x) grp) = SOME ctors /\
              (!(x:CL_ConstantVal # num).
                 MEM x ctors ==>
                 (?(crest:CL_Expr) (ks:CL_NestFieldKind list) (nds:CL_Expr list) (cur:CL_Expr) (ts':CL_PosTree list) (ty:CL_Expr) (u:CL_Level).
                    CL_nestCrest (MAP (\(x1:CL_Name # CL_Expr). FST x1) grp) us ds
                      (CL_grpHoles (CL_NestCtx_hiAt ctx (LENGTH prog)) grp)
                      (CL_Expr_instantiateLevelParams (FST x).levelParams us (FST x).type) =
                      SOME crest /\
                    ops.inferType env (CL_NestCtx_hiAt ctx (LENGTH prog) + LENGTH grp) crest =
                      CL_Except_ok ty /\
                    ops.ensureSort env (CL_NestCtx_hiAt ctx (LENGTH prog) + LENGTH grp) ty = CL_Except_ok u /\
                    CL_PosD ops env ctx
                      (CL_PosJ_tele
                         (REVERSE (CL_grpNews us ds (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ++ prog)
                         (CL_NestCtx_hiAt ctx (LENGTH prog) + LENGTH grp)
                         (SND x)
                         0
                         crest
                         ks
                         nds
                         cur)
                      ts' /\
                    (!(t:CL_PosTree). MEM t ts' ==> MEM t ts))))
     | _ => T)
Proof
  ntac 3 gen_tac >> ho_match_mp_tac CL_PosD_strongind >> simp [] >>
  rpt conj_tac >> rpt gen_tac >> strip_tac >- metis_tac [] >>
  rpt gen_tac >> strip_tac >> gvs [MEM_APPEND] >> metis_tac []
QED

(* Lean: ConLeche.Model.posD_tele_closed  Model_Inductives_TargetCallFrame.lean:87 *)
Theorem CL_Model_posD_tele_closed:
  !(env:CL_Env).
    CL_EnvWF env ==>
    (!(ctx:CL_NestCtx) (FF:num) (prog:CL_NestHole list) (hi:num) (nF:num) (cur:CL_Expr) (ks:CL_NestFieldKind list) (nds:CL_Expr list) (res:CL_Expr) (ts:CL_PosTree list).
       CL_PosD (CL_fueledOps CL_CheckMode_verified FF) env ctx (CL_PosJ_tele prog hi nF 0 cur ks nds res) ts ==>
       CL_NestCtx_hiAt ctx (LENGTH prog) <= hi ==>
       CL_Expr_looseBVarsBounded 0 cur ==>
       CL_Expr_WScoped hi cur ==>
       CL_Expr_looseBVarsBounded 0 res /\
       CL_Expr_WScoped (hi + nF) res /\
       (!(i:num) (p:CL_Expr).
          oEL i nds = SOME p ==> CL_Expr_looseBVarsBounded 0 p /\ CL_Expr_WScoped (hi + i) p))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  drule CL_posD_tele_open >> simp [] >> strip_tac >>
  drule_all CL_Verify_openPisAtFvars_bounded >> strip_tac >>
  drule_all CL_openPisAtFvars_WScoped >> strip_tac >>
  drule CL_Verify_openPisAtFvars_length >> strip_tac >>
  asm_rewrite_tac [] >> rpt gen_tac >> disch_tac >>
  `i < LENGTH xs` by fs [oEL_EQ_EL] >>
  `oEL i xs = SOME (EL i xs)` by simp [oEL_EQ_EL] >>
  qpat_x_assum `!i x. oEL i xs = SOME x ==> _` (drule_then strip_assume_tac) >>
  fs [] >>
  `MEM (EL i xs) xs` by simp [EL_MEM] >>
  `?ty. EL i xs = CL_Expr_fvar (hi + i) ty`
    by metis_tac [CL_openPisAtFvars_index] >>
  `CL_Expr_looseBVarsBounded 0 (CL_Expr_fvarTypeD (EL i xs))`
    by metis_tac [] >>
  `CL_Expr_WScoped (hi + i) (CL_Expr_fvarTypeD (EL i xs))`
    by (qpat_x_assum `!x. MEM x xs ==> CL_Expr_WScoped _ x`
          (drule_then mp_tac) >> simp [CL_Expr_WScoped_def,CL_Expr_fvarTypeD_def]) >>
  `CL_NestCtx_hiAt ctx (LENGTH prog) <= hi + i` by decide_tac >>
  `!d e w. (CL_fueledOps CL_CheckMode_verified FF).whnf env d e = CL_Except_ok w ==>
       CL_Expr_looseBVarsBounded 0 e ==> CL_Expr_looseBVarsBounded 0 w` by
    (simp [CL_fueledOps_def] >> metis_tac [CL_whnf_looseBVars]) >>
  `!d e w. (CL_fueledOps CL_CheckMode_verified FF).whnf env d e = CL_Except_ok w ==>
       CL_Expr_WScoped d e ==> CL_Expr_WScoped d w` by
    (simp [CL_fueledOps_def] >> metis_tac [CL_whnf_WScoped]) >>
  conj_tac >-
    (drule_all (Q.SPECL [`CL_fueledOps CL_CheckMode_verified FF`, `env`, `ctx`]
       CL_Model_posD_field_leaf) >> simp []) >>
  drule_all (Q.SPECL [`CL_fueledOps CL_CheckMode_verified FF`, `env`, `ctx`]
       CL_Model_posD_field_scoped) >> simp []
QED

(* Lean: ConLeche.Model.posD_tele_fieldMem  Model_Inductives_TargetCallFrame.lean:126 *)
Theorem CL_Model_posD_tele_fieldMem:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num).
          CL_Model_Rules_RulesInputs L env m phi ==>
          (!(ctx:CL_NestCtx) (FF:num) (prog:CL_NestHole list) (hi:num) (nF:num) (cur:CL_Expr) (ks:CL_NestFieldKind list) (nds:CL_Expr list) (res:CL_Expr) (ts:CL_PosTree list).
             CL_PosD (CL_fueledOps CL_CheckMode_verified FF) env ctx
               (CL_PosJ_tele prog hi nF 0 cur ks nds res)
               ts ==>
             (!(i:num) (p:CL_Expr). oEL i nds = SOME p ==> CL_Expr_looseBVarsBounded 0 p) ==>
             CL_Expr_looseBVarsBounded 0 res ==>
             CL_Model_Rules_Frame hi cur ==>
             (!(Deltaa:CL_Term_Term list) (ca:CL_Term_Term).
                CL_Model_CtxOkP L env m phi hi Deltaa cur ==>
                CL_Verify_denote m env phi hi cur = SOME ca ==>
                CL_Model_Rules_GradedTy L Deltaa ca ==>
                (!(abD:CL_Term_Term list) (B:CL_Term_Term).
                   ca = CL_Semantics_mkPisAV abD B ==>
                   LENGTH abD = nF ==>
                   (!(sigma:num -> 'V).
                      CL_Semantics_Sat L Deltaa sigma ==>
                      (!(fs:'V list).
                         CL_Semantics_SpineFit L sigma abD fs ==>
                         LENGTH fs = nF /\
                         LENGTH nds = nF /\
                         (!(i:num) (nd:CL_Expr).
                            oEL i nds = SOME nd ==>
                            (?(nda:CL_Term_Term).
                               CL_Verify_denote m env phi (hi + i) nd = SOME nda /\
                               L.Mem (CL_List_getD fs i (CL_SetTheory_pt L))
                                 (CL_Semantics_interp L (CL_Semantics_consList (TAKE i fs) sigma) nda))))))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  drule_all_then (mp_tac o REWRITE_RULE [CL_Model_RedJ_def,ADD_CLAUSES])
    CL_Model_posD_red >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`Deltaa`, `ca`] mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `abD = abD' /\ B = B'` by metis_tac [CL_Model_mkPisAV_inj] >>
  qpat_x_assum `abD = abD'` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `B = B'` (SUBST_ALL_TAC o SYM) >>
  `CL_Semantics_SpineFit L sigma abN fs`
    by metis_tac [CL_Semantics_FieldsEqOn_spineFit_iff] >>
  `LENGTH fs = nF` by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  `LENGTH nds = nF` by
    (drule CL_posD_tele_open >> simp []) >>
  asm_rewrite_tac [] >> rpt gen_tac >> disch_tac >>
  `i < LENGTH nds` by fs [oEL_EQ_EL] >>
  `!p. MEM p nds ==> CL_Expr_looseBVarsBounded 0 p` by
    (rpt strip_tac >> fs [MEM_EL] >> metis_tac [oEL_EQ_EL]) >>
  qspecl_then [`nds`, `hi`, `res`, `CL_closeTelescope nds hi res`] mp_tac
    CL_Model_open_of_erasedEq_closeTelescope >>
  simp [CL_Expr_ErasedEq_rfl] >> strip_tac >>
  drule_all CL_Model_denote_openPis >> strip_tac >>
  `pps = abN` by metis_tac [CL_Model_stripPisAV_mkPisAV, optionTheory.SOME_11,pairTheory.PAIR_EQ] >>
  `LENGTH xs = LENGTH nds` by metis_tac [CL_Verify_openPisAtFvars_length] >>
  `oEL i xs = SOME (EL i xs)` by simp [oEL_EQ_EL] >>
  qpat_x_assum `!i x. oEL i xs = SOME x ==> ?p. _` (drule_then strip_assume_tac) >>
  `CL_Expr_ErasedEq (CL_Expr_fvarTypeD (EL i xs)) nd` by metis_tac [] >>
  qexists_tac `p` >> conj_tac >- metis_tac [CL_Verify_denote_erasedEq] >>
  `CL_List_getD abN i CL_Term_instInhabitedTerm = p` by
    (`oEL i abN = SOME p` by metis_tac [] >>
     qpat_x_assum `oEL i abN = SOME p` (fn h =>
       simp [CL_List_getD_def,CL_Option_getD_def,h])) >>
  `i < LENGTH abN` by metis_tac [] >>
  `L.Mem (CL_List_getD fs i (CL_SetTheory_pt L))
     (CL_Semantics_interp L (CL_Semantics_consList (TAKE i fs) sigma)
        (CL_List_getD abN i CL_Term_instInhabitedTerm))`
    by (irule CL_Semantics_FixKI_spineFit_getD_mem' >> metis_tac []) >>
  metis_tac []
QED
