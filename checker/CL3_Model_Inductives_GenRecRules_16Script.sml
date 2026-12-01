Theory CL3_Model_Inductives_GenRecRules_16
Ancestors
  CLT_Prelude list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env CLT3_Kernel_Inductives_BlockShape CLT_Term_Syntax
  CLT_Kernel_Expr CLT_SetTheory_Derive_Pt CL_Semantics_Kit_1 CLT_Kernel_CoreDefs
  CLT3_Kernel_Inductives_ClassRead CLT_Kernel_Name CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_Inductives_RecCheck CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs CLT3_Kernel_Env
  CL_Verify_Denote_1 CL_Semantics_Interp_1 CLT_Kernel_ExprOps CLT3_Kernel_FEnv CL_Verify_InferLemmas_1 CLT_SetTheory_Core
  CL_Kernel_ExprOps_1 CLT_Model_Env_EnvModel CL_Verify_Denote_Lemmas_1 CL_Verify_Subst_1
  CLT_Verify_Denote_Lemmas CLT_Verify_Denote CLT_Semantics_Tower_TowerKit CL3_Kernel_Inductives_GenRec_1
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Model_Inductives_ClassRecKit_1
  CL3_Model_Inductives_ClassRecKit_2 CL3_Model_Inductives_ClassRecKit_3 CL3_Model_Inductives_ClassRecKit_4
  CL3_Model_Inductives_ClassRecKit_5 CL3_Model_Inductives_GenRecAssembly_1
  CL3_Model_Inductives_GenRecAssembly_2 CL3_Model_Inductives_TargetRuleData_1 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Inductives_GenRuleSyn_1
  CL3_Model_Inductives_GenRuleSyn_2 CL3_Model_Inductives_GenRuleSyn_3 CL3_Model_Inductives_GenRuleSyn_4
  CL3_Model_Inductives_GenRuleSyn_5 CL3_Model_Inductives_GenRuleSyn_6 CL3_Model_Inductives_GenRuleFree_1
  CL3_Model_Inductives_GenRuleFree_2 CL3_Model_Inductives_GenRuleFree_3 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2
  CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5
  CL3_Semantics_Tower_BlockRecTower_6 CL3_Model_Inductives_ClassGenStep_1
  CL3_Verify_Inductives_ClassGenMinorSyn_1 CL3_Model_Inductives_BlockRuleFit_1
  CL3_Model_Inductives_BlockRuleFit_2 CL3_Model_Inductives_BlockRuleFit_3 CL3_Model_Inductives_BlockRuleFit_4
  CL3_Model_Inductives_BlockRuleFit_5 CL3_Model_Inductives_BlockRuleFit_6 CL3_Model_Inductives_BlockRuleFit_7
  CL3_Model_Inductives_GenRecRules_1 CL3_Model_Inductives_GenRecRules_2 CL3_Model_Inductives_GenRecRules_3
  CL3_Model_Inductives_GenRecRules_4 CL3_Model_Inductives_GenRecRules_5 CL3_Model_Inductives_GenRecRules_6
  CL3_Model_Inductives_GenRecRules_7 CL3_Model_Inductives_GenRecRules_8 CL3_Model_Inductives_GenRecRules_9
  CL3_Model_Inductives_GenRecRules_10 CL3_Model_Inductives_GenRecRules_11 CL3_Model_Inductives_GenRecRules_12
  CL3_Model_Inductives_GenRecRules_13 CL3_Model_Inductives_GenRecRules_14 CL3_Model_Inductives_GenRecRules_15
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

fun fronts th =
  if boolSyntax.is_forall (concl th) then
    let val (v,_) = boolSyntax.dest_forall (concl th)
        val w = variant (free_varsl (concl th :: hyp th)) v
    in GEN w (fronts (SPEC w th)) end
  else if boolSyntax.is_imp (concl th) then
    let val (p,_) = boolSyntax.dest_imp (concl th)
        val th' = fronts (UNDISCH th)
        val (vs,_) = boolSyntax.strip_forall (concl th')
    in GENL vs (DISCH p (SPECL vs th')) end
  else th;

fun frame_arith (g as (asl,_)) =
  let fun numeric t =
        if boolSyntax.is_neg t then numeric (boolSyntax.dest_neg t)
        else numSyntax.is_less t orelse numSyntax.is_leq t orelse
             (is_eq t andalso type_of (lhs t) = numSyntax.num)
  in (EVERY (map (TRY o UNDISCH_TAC) (List.filter numeric asl)) >> decide_tac) g end;

Theorem residue_frame_lookup[local]:
  !(L:'V CL_SetTheory_ops) (xs:'V list) rho n.
    CL_SetTheory L ==> n < LENGTH xs ==>
    CL_Semantics_consList xs rho (LENGTH xs - 1 - n) = EL n xs
Proof
  rpt strip_tac >>
  `LENGTH xs - 1 - n < LENGTH xs` by frame_arith >>
  `LENGTH xs - 1 - (LENGTH xs - 1 - n) = n` by frame_arith >>
  Q.SPECL_THEN [`L`,`xs`,`rho`,`LENGTH xs - 1 - n`] mp_tac (fronts CL_Semantics_consList_getD_of_lt) >>
  asm_rewrite_tac [CL_List_getD_def, oEL_THM, CL_Option_getD_def] >> simp []
QED

val residue_interp_app = prove (
  ``!L (rho:num -> 'V) f es. CL_SetTheory L ==>
    CL_Semantics_interp L rho (CL_Term_Term_mkAppN f es) =
    FOLDL (CL_SetTheory_app L) (CL_Semantics_interp L rho f) (MAP (CL_Semantics_interp L rho) es)``,
  simp [CL_Semantics_interp_mkAppN, FOLDL_MAP]);

fun with_prems ttac th =
  if boolSyntax.is_imp (concl th) then
    FIRST_ASSUM (fn asm => with_prems ttac (MP th asm))
  else ttac th;

(* Lean: ConLeche.Model.genRule_residue  Model_Inductives_GenRecRules.lean:887 *)
Theorem CL_Model_genRule_residue:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(mode:CL_CheckMode) (FF:num) (fe1:CL_FEnv).
       CL_FEnv_ok fe1 ==>
       (!(env1:CL_Env) (fe:CL_FEnv).
          CL_FEnv_ok fe ==>
          (!(p:CL_BlockShape) (nb:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (envC:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L envC m ==>
             (!(R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
                CL_GenRecRun mode FF fe1 env1 fe p nb pos block out (FST R) (FST (SND R))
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
                CL_ClassGenScoped (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R) ==>
                (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                   oEL j (CL_tgtRs out) = SOME r ==>
                   (!(i:num) (ctor:CL_ConstantVal # num).
                      oEL i (SND (SND (SND r))) = SOME ctor ==>
                      (!(rhs:CL_Expr).
                         oEL i (FST (SND r)) = SOME rhs ==>
                         (!(acv:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env3:CL_Env) (psi:CL_Name -> num).
                            (!(d:num) (e:CL_Expr).
                               CL_Model_CBNF envC e ==>
                               CL_Verify_denote m envC psi d e = CL_Verify_denote acv env3 psi d e) ==>
                            CL_Model_GenIhFree envC out
                              (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R)
                              (FST (SND R))
                              j
                              i ==>
                            (!(KK:num) (a:num -> 'V).
                               (!(t:num) (rn:CL_Name).
                                  CL_classRecOf (FST (SND R)).recCls
                                    (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
                                    t =
                                    SOME rn ==>
                                  CL_Model_genRecIdx (FST (SND R)) t < KK /\
                                  (?(L0:CL_Term_Term).
                                     CL_Verify_denote acv env3 psi 0
                                       (CL_Expr_const rn (MAP CL_Level_param (FST r).levelParams)) =
                                       SOME L0 /\
                                     (!(rho':num -> 'V).
                                        CL_Semantics_interp L rho' L0 =
                                          a (CL_Model_genRecIdx (FST (SND R)) t)))) ==>
                               (!(Ra:CL_Term_Term).
                                  CL_Verify_denote acv env3 psi 0 rhs = SOME Ra ==>
                                  (!(lds:CL_Term_Term list) (A:CL_Term_Term).
                                     Ra = CL_Semantics_mkLamsAV lds A ==>
                                     LENGTH lds = CL_BlockShape_rulePrefixAt p j + SND ctor ==>
                                     (!(rho:num -> 'V) (pref:'V list) (fields:'V list).
                                        LENGTH pref = CL_BlockShape_rulePrefixAt p j ==>
                                        LENGTH fields = SND ctor ==>
                                        CL_Semantics_interp L (CL_Semantics_consList (pref ++ fields) rho) A =
                                          CL_Semantics_interp L
                                            (CL_Semantics_consList
                                               (MAP
                                                  (CL_Semantics_interp L
                                                     (CL_Semantics_consList (pref ++ fields)
                                                        (CL_Semantics_chainFrame KK a rho)))
                                                  (CL_Model_genIhsR m envC KK out
                                                     (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R)
                                                     (FST (SND R))
                                                     psi
                                                     j
                                                     i))
                                               (CL_Semantics_consList (pref ++ fields) rho))
                                            (CL_Model_genRbAV
                                               (CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R)
                                               (FST (SND R))
                                               j
                                               i)))))))))))))
Proof
  rpt strip_tac >>
  (* Recover the class, constructor, and stored rule shape. *)
  Q.SPECL_THEN [`mode`,`FF`,`fe1`,`env1`,`fe`,`p`,`nb`,`pos`,`block`,`out`,`R`,`j`,`r`,`i`,`ctor`,`rhs`] mp_tac (fronts CL_Model_genFrameAt) >>
  asm_rewrite_tac [] >> disch_then strip_assume_tac >>
  Q.SPECL_THEN [`mode`,`FF`,`fe1`,`env1`,`fe`,`p`,`nb`,`pos`,`block`,`out`,`R`] mp_tac CL_genRuleAt >>
  asm_rewrite_tac [] >> disch_then (qspecl_then [`j`,`r`] mp_tac) >>
  asm_rewrite_tac [] >> disch_then (qspecl_then [`i`,`ctor`] mp_tac) >>
  asm_rewrite_tac [] >> disch_then (qspec_then `rhs` mp_tac) >>
  asm_rewrite_tac [] >> disch_then strip_assume_tac >>
  qabbrev_tac `gg = CL_GenRecRun_g mode FF fe1 env1 fe p nb pos block out R` >>
  qabbrev_tac `rd = FST (SND R)` >>
  qabbrev_tac `recOf = CL_classRecOf rd.recCls (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))` >>
  qpat_x_assum `SOME cls = SOME c` (SUBST_ALL_TAC o SYM o SIMP_RULE bool_ss [optionTheory.SOME_11]) >>
  `CL_Model_genClsOf rd j = cls` by
    (qpat_x_assum `oEL j rd.recCls = SOME cls` (fn th =>
       simp_tac (srw_ss()) [CL_Model_genClsOf_def, CL_List_getD_def, CL_Option_getD_def, th])) >>
  `CL_List_getD (CL_List_getD gg.ctors cls []) i CL_instInhabitedClassCtor = x'` by
    (qpat_x_assum `oEL i (CL_List_getD gg.ctors cls []) = SOME x'` (fn th =>
       ONCE_REWRITE_TAC [CL_List_getD_def] >> simp_tac (srw_ss()) [th, CL_Option_getD_def])) >>
  `x' = x` by
    (qpat_x_assum `CL_Model_genCtorAt gg rd j i = x` mp_tac >>
     asm_rewrite_tac [CL_Model_genCtorAt_def]) >>
  qpat_x_assum `x' = x` SUBST_ALL_TAC >>
  `rhs = gen` by
    (qpat_x_assum `CL_ClassRuleRun _ _ _ _ _ _ gen rhs _ _ _`
      (fn th => ACCEPT_TAC (List.nth (CONJUNCTS (REWRITE_RULE [CL_ClassRuleRun_def] th),2)))) >>
  `LENGTH gg.pre = gg.nP + LENGTH gg.slots` by
    (qpat_x_assum `CL_ClassGenScoped gg` (fn th =>
       assume_tac th >> assume_tac (List.last (CONJUNCTS (REWRITE_RULE [CL_ClassGenScoped_def] th)))) >>
     Q.SPECL_THEN [`gg`,`gg.pre`] mp_tac (fronts CL_ClassGen_prefixBinders_scoped) >>
     asm_rewrite_tac [] >> strip_tac) >>
  Q.SPECL_THEN [`gg`,`recOf`,`MAP CL_Level_param (FST r).levelParams`,`cls`,`x`,`gen`,`rhs`]
    (with_prems strip_assume_tac) (fronts CL_Model_genRule_shapeD) >>
  `CL_Model_genMinorSlot gg rd j i = s` by
    (qpat_x_assum `CL_Model_genSlotOf gg cls x.cv.name = SOME s` (fn slot =>
     qpat_x_assum `CL_Model_genCtorAt gg rd j i = x` (fn ct =>
     qpat_x_assum `CL_Model_genClsOf rd j = cls` (fn cls_th =>
       simp_tac (srw_ss()) [CL_Model_genMinorSlot_def, ct, cls_th,
          REWRITE_RULE [CL_Model_genSlotOf_def] slot, CL_Option_getD_def])))) >>
  (* Read the opened body and expose its application spine. *)
  `CL_Verify_denote acv env3 psi 0 rhs = SOME (CL_Semantics_mkLamsAV lds A)` by metis_tac [] >>
  Q.SPECL_THEN [`acv`,`env3`,`psi`,`LENGTH gg.pre + x.nF`,`rhs`,`0`,`bs`,`body`,`CL_Semantics_mkLamsAV lds A`]
    (with_prems (strip_assume_tac o REWRITE_RULE [ADD_CLAUSES])) CL_Model_denote_openLamsM >>
  `LENGTH (CL_Model_readLamBs acv env3 psi 0 bs) = LENGTH lds` by
    (rewrite_tac [CL_Model_readLamBs_length] >>
     qpat_x_assum `CL_Model_openLamsM _ rhs 0 = SOME (bs,body)`
       (assume_tac o MATCH_MP CL_Model_openLamsM_length) >> asm_rewrite_tac [] >> frame_arith) >>
  `A = CC` by
    (Q.SPECL_THEN [`CL_Model_readLamBs acv env3 psi 0 bs`,`lds`,`CC`,`A`] mp_tac CL_Model_mkLamsAV_length_inj >>
     rw [] >> metis_tac []) >>
  `CL_ScB (LENGTH gg.pre + x.nF) body` by
    (Q.SPECL_THEN [`LENGTH gg.pre + x.nF`,`rhs`,`0`,`bs`,`body`]
       (with_prems (ACCEPT_TAC o CONJUNCT2 o REWRITE_RULE [ADD_CLAUSES])) CL_Model_openLamsM_scoped) >>
  qabbrev_tac `D = LENGTH gg.pre + x.nF` >>
  qabbrev_tac `args = CL_Expr_getAppArgs body` >>
  `CL_Expr_mkAppN (CL_Expr_fvar (gg.nP + s) TT) args = body` by
    metis_tac [CL_Expr_mkAppN_getApp] >>
  `CL_Verify_denote acv env3 psi D (CL_Expr_mkAppN (CL_Expr_fvar (gg.nP + s) TT) args) = SOME CC` by metis_tac [] >>
  drule CL_Verify_denote_mkAppN_inv >>
  rewrite_tac [CL_Verify_denote_fvar, optionTheory.SOME_11] >> strip_tac >>
  qpat_x_assum `CL_Term_Term_bvar _ = fa` (SUBST_ALL_TAC o SYM) >>
  `CL_Model_genRuleArgs out D j i = args` by
    (qpat_x_assum `CL_Model_tgtRhsOf out j i = rhs` (fn rhs_th =>
     qpat_x_assum `CL_Model_openLamsM D rhs 0 = SOME (bs,body)` (fn op_th =>
     qpat_x_assum `Abbrev (args = _)` (fn arg_th =>
       simp_tac (srw_ss()) [CL_Model_genRuleArgs_def, CL_Option_getD_def, rhs_th, op_th,
         REWRITE_RULE [markerTheory.Abbrev_def] arg_th])))) >>
  `LENGTH (pref ++ fields) = D` by (simp [Abbr`D`] >> frame_arith) >>
  `gg.nP + s < LENGTH pref` by (asm_rewrite_tac [] >> frame_arith) >>
  (* The ordinary and chain frames agree on the stored argument slots. *)
  qabbrev_tac `sigma = CL_Semantics_consList (pref ++ fields) rho` >>
  qabbrev_tac `sigmac = CL_Semantics_consList (pref ++ fields) (CL_Semantics_chainFrame KK a rho)` >>
  `!k. k < D ==> sigma k = sigmac k` by
    (rpt strip_tac >>
     `k < LENGTH (pref ++ fields)` by asm_rewrite_tac [] >>
     Q.SPECL_THEN [`L`,`pref ++ fields`,`rho`,`k`] (with_prems assume_tac) (fronts CL_Semantics_consList_getD_of_lt) >>
     Q.SPECL_THEN [`L`,`pref ++ fields`,`CL_Semantics_chainFrame KK a rho`,`k`] (with_prems assume_tac) (fronts CL_Semantics_consList_getD_of_lt) >>
     qunabbrev_tac `sigma` >> qunabbrev_tac `sigmac` >> asm_rewrite_tac []) >>
  qabbrev_tac `ihs = MAP (CL_Semantics_interp L sigmac) (CL_Model_genIhsR m envC KK out gg rd psi j i)` >>
  `LENGTH ihs = LENGTH (CL_ClassCtor_recs x)` by
    simp [Abbr`ihs`, CL_Model_genIhsR_def, CL_Model_genIhdAV_length] >>
  `CL_Model_genRbAV gg rd j i = CL_Model_genRb0 (LENGTH pref) (gg.nP + s) (LENGTH fields) (LENGTH ihs)` by
    simp [CL_Model_genRbAV_def] >>
  `sigma (D - 1 - (gg.nP + s)) = CL_List_getD pref (gg.nP + s) (CL_SetTheory_pt L)` by
    (`gg.nP + s < LENGTH (pref ++ fields)` by (rewrite_tac [LENGTH_APPEND] >> frame_arith) >>
     Q.SPECL_THEN [`L`,`pref ++ fields`,`rho`,`gg.nP + s`] (with_prems assume_tac) residue_frame_lookup >>
     qunabbrev_tac `sigma` >>
     qpat_x_assum `LENGTH (pref ++ fields) = D` (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
     qpat_x_assum `CL_Semantics_consList (pref ++ fields) rho _ = EL _ _` SUBST1_TAC >>
     qpat_x_assum `gg.nP + s < LENGTH pref` (fn th =>
        simp_tac (srw_ss()) [EL_APPEND_EQN, CL_List_getD_def, CL_Option_getD_def, oEL_THM, th])) >>
  qpat_x_assum `CL_Model_genRbAV gg rd j i = _` (fn th => ONCE_REWRITE_TAC [th]) >>
  Q.SPECL_THEN [`L`,`rho`,`pref`,`fields`,`ihs`,`gg.nP + s`]
    (with_prems (fn th => qpat_x_assum `Abbrev (sigma = _)` (fn ab =>
       ONCE_REWRITE_TAC [REWRITE_RULE [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] ab)] th] >> assume_tac ab)))
    (fronts CL_Model_interp_genRb0) >>
  qpat_x_assum `CL_SetTheory L` (fn set_th =>
    asm_rewrite_tac [MATCH_MP residue_interp_app set_th, MATCH_MP CL_Semantics_interp_bvar set_th] >>
    assume_tac set_th) >>
  AP_TERM_TAC >>
  drule CL_Model_denoteSpine_map >> disch_then SUBST1_TAC >>
  simp [MAP_MAP_o, LIST_EQ_REWRITE] >>
  rpt strip_tac >>
  rename1 `EL k _ = EL k _` >>
  `k < LENGTH args` by frame_arith >>
  (* The application arguments are fields followed by recursive calls. *)
  Cases_on `k < x.nF` >-
   (qpat_x_assum `!k. k < x.nF ==> _` (qspec_then `k` mp_tac) >>
    asm_rewrite_tac [] >> strip_tac >>
    `EL k args = CL_Expr_fvar (LENGTH gg.pre + k) TT'` by fs [oEL_EQ_EL] >>
    `LENGTH gg.pre + k < LENGTH (pref ++ fields)` by (rewrite_tac [LENGTH_APPEND] >> frame_arith) >>
    Q.SPECL_THEN [`L`,`pref ++ fields`,`rho`,`LENGTH gg.pre + k`] (with_prems assume_tac) residue_frame_lookup >>
    `LENGTH gg.pre + k - LENGTH pref = k` by frame_arith >>
    `~(LENGTH gg.pre + k < LENGTH pref)` by frame_arith >>
    `k < LENGTH fields` by frame_arith >>
    qunabbrev_tac `sigma` >>
    asm_simp_tac (srw_ss()) [EL_MAP, EL_APPEND_EQN, CL_Verify_denote_fvar, CL_Option_getD_def, CL_Semantics_interp_bvar, combinTheory.o_THM] >>
    `D - 1 - (gg.nP + LENGTH gg.slots + k) = LENGTH (pref ++ fields) - 1 - (LENGTH gg.pre + k)` by
       (rewrite_tac [LENGTH_APPEND] >> qpat_x_assum `LENGTH (pref ++ fields) = D`
          (fn th => assume_tac (REWRITE_RULE [LENGTH_APPEND] th)) >> frame_arith) >>
    qpat_x_assum `D - 1 - (gg.nP + LENGTH gg.slots + k) = _`
      (fn th => ONCE_REWRITE_TAC [th]) >>
    qpat_x_assum `CL_Semantics_consList (pref ++ fields) rho _ = EL _ _` SUBST1_TAC >>
    simp [EL_APPEND_EQN]) >>
  `?l. k = x.nF + l` by (qexists_tac `k - x.nF` >> frame_arith) >>
  `l < LENGTH (CL_ClassCtor_recs x)` by frame_arith >>
  qabbrev_tac `q = EL l (CL_ClassCtor_recs x)` >>
  `oEL l (CL_ClassCtor_recs x) = SOME q` by simp [oEL_THM, Abbr`q`] >>
  `CL_List_getD (CL_ClassCtor_recs x) l (0,(0,0)) = q` by simp [CL_List_getD_def, CL_Option_getD_def] >>
  qpat_x_assum `!l q. oEL l (CL_ClassCtor_recs x) = SOME q ==> _`
    (qspecl_then [`l`,`q`] (with_prems strip_assume_tac)) >>
  qabbrev_tac `arg = EL k args` >>
  `CL_List_getD args (x.nF + l) CL_instInhabitedExpr = arg` by
    (qpat_x_assum `k = x.nF + l` (fn eq => ONCE_REWRITE_TAC [GSYM eq] >>
        simp [Abbr`arg`, CL_List_getD_def, CL_Option_getD_def, oEL_THM])) >>
  `CL_Model_openLamsM (SND (SND q)) arg D = SOME (bl,call)` by metis_tac [] >>
  `MEM arg args` by (qunabbrev_tac `arg` >> irule EL_MEM >> asm_rewrite_tac []) >>
  `MEM arg (CL_Expr_getAppArgs body)` by (qunabbrev_tac `args` >> asm_rewrite_tac []) >>
  `CL_ScB D arg` by metis_tac [CL_ScB_getAppArgs] >>
  `?L1. CL_Verify_denote acv env3 psi D arg = SOME L1` by metis_tac [CL_Model_denoteSpine_some] >>
  qpat_x_assum `!t rn. recOf t = SOME rn ==> _`
    (qspecl_then [`FST (SND q)`,`r'`] (with_prems strip_assume_tac)) >>
  `(!(b:CL_Expr). MEM b bl ==> CL_Model_CBNF envC b) /\
   (!(e:CL_Expr). MEM e (DROP (LENGTH gg.pre) (CL_Expr_getAppArgs call)) ==> CL_Model_CBNF envC e)` by
    (qpat_x_assum `CL_Model_GenIhFree _ _ _ _ _ _` (fn hf =>
     qpat_x_assum `CL_Model_genCtorAt gg rd j i = x` (fn ct =>
     qpat_x_assum `Abbrev (D = _)` (fn dth =>
     qpat_x_assum `CL_Model_genRuleArgs out D j i = args` (fn args_th =>
     qpat_x_assum `CL_List_getD (CL_ClassCtor_recs x) l (0,(0,0)) = q` (fn qth =>
     qpat_x_assum `CL_List_getD args (x.nF + l) CL_instInhabitedExpr = arg` (fn ath =>
       Q.SPECL_THEN [`l`,`bl`,`call`]
         (fn th => with_prems ACCEPT_TAC (REWRITE_RULE
           [ct, GSYM (REWRITE_RULE [markerTheory.Abbrev_def] dth), args_th, qth, ath] th))
         (fronts (REWRITE_RULE [CL_Model_GenIhFree_def] hf))))))))) >>
  `sigmac (D + (KK - 1 - CL_Model_genRecIdx rd (FST (SND q)))) = a (CL_Model_genRecIdx rd (FST (SND q)))` by
    (qunabbrev_tac `sigmac` >>
     `D + (KK - 1 - CL_Model_genRecIdx rd (FST (SND q))) =
        (KK - 1 - CL_Model_genRecIdx rd (FST (SND q))) + LENGTH (pref ++ fields)` by frame_arith >>
     qpat_x_assum `D + _ = _` (fn th => ONCE_REWRITE_TAC [th]) >>
     rewrite_tac [CL_Semantics_consList_apply_add] >>
     Q.SPECL_THEN [`L`,`KK`,`CL_Model_genRecIdx rd (FST (SND q))`,`a`,`rho`]
        (with_prems ACCEPT_TAC) (fronts CL_Semantics_chainFrame_apply)) >>
  `LENGTH gg.pre <= D /\ 0 < D` by (simp [Abbr`D`] >> frame_arith) >>
  Q.SPECL_THEN [`L`,`envC`,`m`,`acv`,`env3`,`psi`,
    `D`,`LENGTH gg.pre`,`SND (SND q)`,`KK`,`CL_Model_genRecIdx rd (FST (SND q))`,`a`,`arg`,`bl`,`call`,
    `r'`,`MAP CL_Level_param (FST r).levelParams`,`L0`,`L1`,`sigma`,`sigmac`]
    (with_prems assume_tac) (REWRITE_RULE [GSYM AND_IMP_INTRO] (fronts CL_Model_genIh_value)) >>
  `k - LENGTH fields = l` by frame_arith >>
  `~(k < LENGTH fields)` by frame_arith >>
  simp [EL_MAP, EL_APPEND_EQN, combinTheory.o_THM] >>
  qpat_x_assum `Abbrev (arg = _)` (fn th => ONCE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  simp [CL_Option_getD_def] >>
  qpat_x_assum `CL_Semantics_interp L sigma L1 = _` (fn th => ONCE_REWRITE_TAC [th]) >>
  qunabbrev_tac `ihs` >>
  qpat_x_assum `CL_Model_genCtorAt gg rd j i = x` (fn ct =>
  qpat_x_assum `l < LENGTH (CL_ClassCtor_recs x)` (fn lb =>
  qpat_x_assum `Abbrev (D = _)` (fn dth =>
  qpat_x_assum `CL_Model_genRuleArgs out D j i = args` (fn args_th =>
  qpat_x_assum `CL_List_getD (CL_ClassCtor_recs x) l (0,(0,0)) = q` (fn qth =>
  qpat_x_assum `CL_List_getD args (x.nF + l) CL_instInhabitedExpr = arg` (fn ath =>
  qpat_x_assum `CL_Model_openLamsM (SND (SND q)) arg D = SOME (bl,call)` (fn hop =>
    simp_tac (srw_ss()) [CL_Model_genIhsR_def, EL_MAP, CL_Model_genIhdAV_length, ct, lb,
      GSYM (REWRITE_RULE [markerTheory.Abbrev_def] dth)] >>
    simp_tac (srw_ss()) [CL_Model_genIhdR_def, LET_THM, EL_MAP, EL_COUNT_LIST, LENGTH_COUNT_LIST,
      CL_Option_getD_def, ct, lb, GSYM (REWRITE_RULE [markerTheory.Abbrev_def] dth), args_th, qth, ath, hop]))))))) >>
  simp []
QED
