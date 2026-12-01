Theory CL3_Verify_Inductives_PosDerivInv_1
Ancestors
  list rich_list indexedLists option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Env CLT3_Kernel_ExprOps
  CLT3_Kernel_CheckerBase CLT_Kernel_Name CLT_Verify_Shift CLT3_Kernel_Inductives_FieldTele CL_Verify_Shift_1
  CL_Verify_InstLevels_1 CLT_Kernel_Level CLT_Kernel_ExprOps CL3_Verify_Inductives_PosDerivFun_1
  CL3_Verify_Inductives_PosDerivFun_2 CL3_Verify_Inductives_PosDerivFun_3 CL3_Verify_Inductives_PosDeriv_1
  CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3 CL3_Verify_Inductives_NestScope_1
  CL3_Verify_Inductives_NestScope_2 CL3_Verify_Inductives_NestContInv_1 CL3_Verify_Inductives_NestContInv_2
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_ReplaceApps_1 CL3_Verify_Inductives_ReplaceApps_2
  CL3_Verify_Inductives_ReplaceApps_3 CL3_Verify_Inductives_ReplaceApps_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.DerivCache  Verify_Inductives_PosDerivInv.lean:45 *)
Definition CL_DerivCache_def:
  (CL_DerivCache : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> CL_NestState -> bool)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (st:CL_NestState) <=>
    !(ki:CL_NestKey).
      MEM ki st.keys ==>
      (!(x:CL_Expr). MEM x ki.ds ==> CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx 0) ==>
      CL_KeyDR ops env ctx st.ctorNfs ki
End

(* Lean: ConLeche.derivCache_empty  Verify_Inductives_PosDerivInv.lean:52 *)
Theorem CL_derivCache_empty:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx).
    CL_DerivCache ops env ctx <| keys := [] ; active := [] ; ctorNfs := [] |>
Proof
  simp [CL_DerivCache_def]
QED

(* Lean: ConLeche.DerivCache.grow  Verify_Inductives_PosDerivInv.lean:55 *)
Theorem CL_DerivCache_grow:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (st:CL_NestState) (st':CL_NestState).
    CL_DerivCache ops env ctx st ==>
    st'.keys = st.keys ==>
    (!(e:CL_NestCtorNf). MEM e st.ctorNfs ==> MEM e st'.ctorNfs) ==>
    CL_DerivCache ops env ctx st'
Proof
  rw [CL_DerivCache_def] >> metis_tac [CL_KeyDR_mono]
QED

(* Lean: ConLeche.NodesIn  Verify_Inductives_PosDerivInv.lean:61 *)
Definition CL_NodesIn_def:
  (CL_NodesIn : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> CL_NestState -> CL_NestState -> CL_PosTree list -> bool)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (st:CL_NestState)
    (st':CL_NestState)
    (ts:CL_PosTree list) <=>
    (?(newC:CL_NestCtorNf list). st'.ctorNfs = st.ctorNfs ++ newC) /\ CL_TreeRec ops env ctx st'.ctorNfs ts
End

(* Lean: ConLeche.NodesIn.nil  Verify_Inductives_PosDerivInv.lean:68 *)
Theorem CL_NodesIn_nil:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (st:CL_NestState) (st':CL_NestState).
    st'.ctorNfs = st.ctorNfs ==> CL_NodesIn ops env ctx st st' []
Proof
  simp [CL_NodesIn_def, CL_TreeRec_nil] >>
  rpt strip_tac >> qexists_tac `[]` >> simp []
QED

(* Lean: ConLeche.NodesIn.of_eq_left  Verify_Inductives_PosDerivInv.lean:72 *)
Theorem CL_NodesIn_of_eq_left:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (st:CL_NestState) (st1:CL_NestState) (st':CL_NestState) (ts:CL_PosTree list).
    st1.ctorNfs = st.ctorNfs ==> CL_NodesIn ops env ctx st1 st' ts ==> CL_NodesIn ops env ctx st st' ts
Proof
  rw [CL_NodesIn_def] >> metis_tac []
QED

(* Lean: ConLeche.NodesIn.grow  Verify_Inductives_PosDerivInv.lean:78 *)
Theorem CL_NodesIn_grow:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (st:CL_NestState) (st1:CL_NestState) (st':CL_NestState) (ts:CL_PosTree list).
    CL_NodesIn ops env ctx st st1 ts ==>
    (?(l:CL_NestCtorNf list). st'.ctorNfs = st1.ctorNfs ++ l) ==>
    CL_NodesIn ops env ctx st st' ts
Proof
  simp [CL_NodesIn_def] >> rpt gen_tac >> rpt disch_tac >>
  rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
  rpt (qpat_x_assum `?_. _` strip_assume_tac) >>
  conj_tac >- (qexists_tac `newC ++ l` >> simp [APPEND_ASSOC]) >>
  irule CL_TreeRec_mono >> qexists_tac `st1.ctorNfs` >>
  simp [MEM_APPEND]
QED

(* Lean: ConLeche.NodesIn.of_eq_right  Verify_Inductives_PosDerivInv.lean:87 *)
Theorem CL_NodesIn_of_eq_right:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (st:CL_NestState) (st1:CL_NestState) (st':CL_NestState) (ts:CL_PosTree list).
    CL_NodesIn ops env ctx st st1 ts ==> st'.ctorNfs = st1.ctorNfs ==> CL_NodesIn ops env ctx st st' ts
Proof
  rw [CL_NodesIn_def] >> metis_tac []
QED

(* Lean: ConLeche.NodesIn.trans  Verify_Inductives_PosDerivInv.lean:92 *)
Theorem CL_NodesIn_trans:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (st:CL_NestState) (st1:CL_NestState) (st2:CL_NestState) (ts1:CL_PosTree list) (ts2:CL_PosTree list).
    CL_NodesIn ops env ctx st st1 ts1 ==>
    CL_NodesIn ops env ctx st1 st2 ts2 ==>
    CL_NodesIn ops env ctx st st2 (ts1 ++ ts2)
Proof
  simp [CL_NodesIn_def] >> rpt gen_tac >> rpt disch_tac >>
  rpt (qpat_x_assum `_ /\ _` (fn th => MAP_EVERY assume_tac (CONJUNCTS th))) >>
  qpat_x_assum `?nc. st1.ctorNfs = _ ++ nc` (qx_choose_then `l1` assume_tac) >>
  qpat_x_assum `?nc. st2.ctorNfs = _ ++ nc` (qx_choose_then `l2` assume_tac) >>
  conj_tac >- (qexists_tac `l1 ++ l2` >> simp [APPEND_ASSOC]) >>
  irule CL_TreeRec_append >> simp [] >>
  irule CL_TreeRec_mono >> qexists_tac `st1.ctorNfs` >> simp [MEM_APPEND]
QED

(* Lean: ConLeche.NodesIn.walked  Verify_Inductives_PosDerivInv.lean:100 *)
Theorem CL_NodesIn_walked:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (st:CL_NestState) (st1:CL_NestState) (occ:CL_NestHole list) (anc:CL_NestHole list) (key:CL_NestKey) (grp:(CL_Name # CL_Expr) list) (ts:CL_PosTree list).
    CL_NodesIn ops env ctx st st1 ts ==>
    CL_FrameRec ops env ctx st1.ctorNfs anc key.lvls key.ds grp ==>
    CL_NodesIn ops env ctx st st1 [CL_PosTree_node occ anc key grp ts]
Proof
  rw [CL_NodesIn_def] >> metis_tac [CL_TreeRec_node]
QED

(* Lean: ConLeche.NodesIn.hit  Verify_Inductives_PosDerivInv.lean:108 *)
Theorem CL_NodesIn_hit:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (st:CL_NestState) (occ:CL_NestHole list) (anc:CL_NestHole list) (key:CL_NestKey) (grp:(CL_Name # CL_Expr) list) (ts:CL_PosTree list).
    CL_FrameRec ops env ctx st.ctorNfs anc key.lvls key.ds grp ==>
    CL_TreeRec ops env ctx st.ctorNfs ts ==>
    CL_NodesIn ops env ctx st st [CL_PosTree_node occ anc key grp ts]
Proof
  rw [CL_NodesIn_def] >> metis_tac [CL_TreeRec_node, APPEND_NIL]
QED

(* Lean: ConLeche.RunDeriv  Verify_Inductives_PosDerivInv.lean:116 *)
Definition CL_RunDeriv_def:
  (CL_RunDeriv : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> (CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) -> bool)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except) <=>
    !(prog:CL_NestHole list) (dep:num) (kb:num) (e:CL_Expr) (st:CL_NestState) (k:CL_NestFieldKind) (nff:CL_Expr) (st':CL_NestState).
      rec prog dep kb e st = CL_Except_ok (k, (nff, st')) ==>
      CL_NestCtx_hiAt ctx (LENGTH prog) <= dep ==>
      CL_Expr_WScoped dep e ==>
      CL_ProgScoped ctx prog ==>
      CL_DerivCache ops env ctx st ==>
      CL_DerivCache ops env ctx st' /\
      (?(ts:CL_PosTree list).
         CL_PosD ops env ctx (CL_PosJ_field prog dep kb e k nff) ts /\ CL_NodesIn ops env ctx st st' ts)
End

(* Lean: ConLeche.ProgScoped.push  Verify_Inductives_PosDerivInv.lean:131 *)
Theorem CL_ProgScoped_push:
  !(ctx:CL_NestCtx) (prog:CL_NestHole list).
    CL_ProgScoped ctx prog ==>
    (!(us:CL_Level list) (ds:CL_Expr list).
       (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH prog)) x) ==>
       (!(grp:(CL_Name # CL_Expr) list).
          CL_ProgScoped ctx (REVERSE (CL_grpNews us ds (CL_NestCtx_hiAt ctx (LENGTH prog)) grp) ++ prog)))
Proof
  rw [CL_ProgScoped_def, REVERSE_APPEND, REVERSE_REVERSE] >>
  irule CL_Expr_WScoped_mono >>
  qexists_tac `CL_NestCtx_hiAt ctx (LENGTH prog)` >>
  conj_tac >- simp [CL_NestCtx_hiAt_def] >>
  Cases_on `i < LENGTH prog`
  >- (qpat_x_assum `!i hk. _` (qspecl_then [`i`, `hk`] mp_tac) >>
      gvs [oEL_EQ_EL, EL_APPEND_EQN]) >>
  `MEM hk (CL_grpNews us ds (CL_NestCtx_hiAt ctx (LENGTH prog)) grp)` by
    (fs [oEL_EQ_EL, EL_APPEND_EQN] >>
     simp [MEM_EL] >> qexists_tac `i - LENGTH prog` >> simp [] >> decide_tac) >>
  qpat_x_assum `MEM hk (CL_grpNews _ _ _ _)` mp_tac >>
  simp [CL_grpNews_def, MEM_MAP] >> strip_tac >> gvs []
QED

(* Lean: ConLeche.grpNews_mapIdx  Verify_Inductives_PosDerivInv.lean:153 *)
Theorem CL_grpNews_mapIdx:
  !(us:CL_Level list) (ds:CL_Expr list) (hi:num) (grp:(CL_Name # CL_Expr) list).
    MAPi
      (\(x:num) (x1:CL_Name # CL_Expr).
         let ((c:CL_Name), (ty:CL_Expr)) = x1 in
         (<| key := (<| cname := c ; lvls := us ; ds := ds |> : CL_NestKey) ; base := hi ; nIdx := LENGTH (FST (CL_Expr_piBinders ty)) |> : CL_NestHole))
      grp =
      CL_grpNews us ds hi grp
Proof
  simp [CL_grpNews_def, pairTheory.UNCURRY, indexedListsTheory.MAPi_EQ_MAP]
QED

(* Lean: ConLeche.grpHoles_hole  Verify_Inductives_PosDerivInv.lean:160 *)
Theorem CL_grpHoles_hole:
  !(hi:num) (grp:(CL_Name # CL_Expr) list) (x:CL_Expr).
    MEM x (CL_grpHoles hi grp) ==> (?(i:num) hi'. x = CL_Expr_fvar (hi + i) (SND (EL i grp)))
Proof
  rw [CL_grpHoles_def, MEM_EL] >>
  qexists_tac `n` >> simp [indexedListsTheory.EL_MAPi, pairTheory.UNCURRY]
QED

(* Lean: ConLeche.nestInstType_wscoped  Verify_Inductives_PosDerivInv.lean:170 *)
Theorem CL_nestInstType_wscoped:
  !(ctx:CL_NestCtx).
    CL_NestCtxOk ctx ==>
    (!(ops:CL_CheckerOps_CheckM) (env:CL_Env).
       (!(dep:num) (e:CL_Expr) (w:CL_Expr).
          ops.whnf env dep e = CL_Except_ok w ==> CL_Expr_WScoped dep e ==> CL_Expr_WScoped dep w) ==>
       (!(hi:num) (d:num) (key:CL_NestKey) (nI:num) (cty:CL_Expr).
          CL_nestInstType_CheckM ctx ops env hi key = CL_Except_ok (nI, cty) ==>
          (!(x:CL_Expr). MEM x key.ds ==> CL_Expr_WScoped d x) ==>
          CL_Expr_WScoped d cty))
Proof
  rpt strip_tac >> drule CL_nestInstType_inv >>
  disch_then (strip_assume_tac o SIMP_RULE bool_ss [CL_NestInstFacts_def]) >>
  `~CL_Expr_hasFvar cvC.type` by
    (fs [CL_NestCtxOk_def] >>
     first_x_assum (qspecl_then [`key.cname`, `CL_ConstantInfo_indInfo cvC caps`] mp_tac) >>
     simp [CL_ConstantInfo_toConstantVal_def]) >>
  `~CL_Expr_hasFvar tyC` by metis_tac [CL_familyTelescope_hasFvar] >>
  `CL_Expr_WScoped d (CL_Expr_instantiateLevelParams cvC.levelParams key.lvls tyC)` by
    (irule CL_Expr_WScoped_of_not_hasFvar >> simp [CL_Expr_hasFvar_instantiateLevelParams]) >>
  metis_tac [CL_wscoped_instPisWith]
QED

(* Lean: ConLeche.groupCtors_mem  Verify_Inductives_PosDerivInv.lean:182 *)
Theorem CL_groupCtors_mem:
  !(ctx:CL_NestCtx) (nPc:num) (cs:CL_Name list) (ctors:(CL_ConstantVal # num) list).
    CL_groupCtors ctx nPc cs = SOME ctors ==>
    (!(x:CL_ConstantVal # num).
       MEM x ctors ==>
       (?(c:CL_Name).
          MEM c cs /\
          (?(nP':num) (L:(CL_ConstantVal # num) list). CL_nestContainer ctx c = SOME (nP', L) /\ MEM x L)))
Proof
  gen_tac >> gen_tac >> Induct_on `cs` >> simp [CL_groupCtors_def] >>
  gen_tac >> Cases_on `CL_nestContainer ctx h` >> simp [] >>
  PairCases_on `x` >> rw [] >> fs [MEM_APPEND] >> metis_tac []
QED
