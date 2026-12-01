Theory CL3_Model_Inductives_PosFieldLeaf_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_ExprOps
  CLT_Kernel_Env CLT3_Kernel_ExprOps CLT3_Kernel_CheckerBase CLT3_Kernel_Level CLT3_Kernel_Name
  CL_Verify_Abstract_1 CL_Kernel_ExprOps_1 CLT_Kernel_Basis_Names CLT_Kernel_Level CL_Verify_Subst_1
  CLT_Verify_Shift CLT_Kernel_CoreDefs CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_PosNodes_1
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Verify_Subst_1 CL3_Verify_Subst_2 CL3_Verify_Subst_3 CL3_Verify_Subst_4 CL3_Verify_Subst_5
  CL3_Verify_Subst_6 CL3_Model_Inductives_TargetRecRead_1 CL3_Model_Inductives_TargetRecRead_2
  CL3_Model_Inductives_TargetRecRead_3 CL3_Model_Inductives_TargetNodeRead_1 CL3_Kernel_Inductives_FieldTele_1
  CL3_Kernel_Inductives_FieldTele_2 CL3_Kernel_Inductives_FieldTele_3 CL3_Model_Inductives_NestPosOut_1
  CL3_Model_Inductives_PosFieldLeaf_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.FieldLeaf  Model_Inductives_PosFieldLeaf.lean:82 *)
Definition CL_Model_FieldLeaf_def:
  (CL_Model_FieldLeaf : CL_CheckerOps_CheckM -> CL_Env -> CL_NestCtx -> CL_NestHole list -> CL_Expr -> CL_PosTree list -> bool)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (ctx:CL_NestCtx)
    (prog:CL_NestHole list)
    (w:CL_Expr)
    (ts:CL_PosTree list) <=>
    (?(i:num) (ty:CL_Expr).
       CL_Expr_getAppFn w = CL_Expr_fvar i ty /\
       ctx.nP <= i /\
       i < CL_NestCtx_hiAt ctx 0 /\
       LENGTH (CL_Expr_getAppArgs w) = CL_List_getD ctx.nIdxs (i - ctx.nP) 0 /\
       (!(x:CL_Expr).
          MEM x (CL_Expr_getAppArgs w) ==>
          ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) x)) \/
    (?(i:num) (ty:CL_Expr) (h:CL_NestHole).
       CL_Expr_getAppFn w = CL_Expr_fvar i ty /\
       CL_NestCtx_hiAt ctx 0 <= i /\
       i < CL_NestCtx_hiAt ctx (LENGTH prog) /\
       oEL (i - CL_NestCtx_hiAt ctx 0) (REVERSE prog) = SOME h /\
       (!(x:CL_Expr).
          MEM x (CL_Expr_getAppArgs w) ==>
          ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) x) /\
       LENGTH (CL_Expr_getAppArgs w) = h.nIdx) \/
    (?(n:CL_Name) (us:CL_Level list) (nPc:num) (L:(CL_ConstantVal # num) list) (u:CL_PosTree).
       CL_Expr_getAppFn w = CL_Expr_const n us /\
       ~MEM n ctx.names /\
       CL_nestContainer ctx n = SOME (nPc, L) /\
       nPc <= LENGTH (CL_Expr_getAppArgs w) /\
       (!(x:CL_Expr).
          MEM x (DROP nPc (CL_Expr_getAppArgs w)) ==>
          ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) x) /\
       (!(x:CL_Expr).
          MEM x (TAKE nPc (CL_Expr_getAppArgs w)) ==>
          CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx (LENGTH prog)) /\
       MEM u ts /\
       CL_PosTree_occ u = prog /\
       CL_PosTree_key u =
         (<| cname := n ; lvls := us ; ds := TAKE nPc (CL_Expr_getAppArgs w) |> : CL_NestKey) /\
       (?(nI:num) (cty:CL_Expr).
          LENGTH (CL_Expr_getAppArgs w) = nPc + nI /\
          CL_nestInstType_CheckM ctx ops env (CL_NestCtx_hiAt ctx (LENGTH prog))
            (<| cname := n ; lvls := us ; ds := TAKE nPc (CL_Expr_getAppArgs w) |> : CL_NestKey) =
            CL_Except_ok (nI, cty))) \/
    ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) w
End

Triviality field_leaf_empty_tele:
  !ops env ctx prog dep w ts.
    CL_Expr_looseBVarsBounded 0 w /\ CL_Model_FieldLeaf ops env ctx prog w ts ==>
    CL_Expr_looseBVarsBounded 0 w /\
    ?tele leafC v. w = CL_Expr_mkPisOf tele leafC /\
      (!x. MEM x tele ==> ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) x) /\
      (!os. CL_Model_LocList dep (LENGTH tele) os ==>
        CL_Expr_ErasedEq (CL_Expr_instantiateList leafC os 0) v) /\
      CL_Model_FieldLeaf ops env ctx prog v ts
Proof
  rpt gen_tac >> strip_tac >> conj_tac >- (first_assum ACCEPT_TAC) >> qexistsl_tac [`[]`,`w`,`w`] >>
  simp [CL_Expr_mkPisOf_def, CL_Model_LocList_def, CL_Expr_instantiateList_nil,
        CL_Expr_ErasedEq_rfl]
QED

Triviality absTele_nestOcc_free:
  !names lo hi d tele k.
    hi <= d /\ (!x. MEM x tele ==> ~CL_Expr_nestOcc names lo hi x) ==>
    !x. MEM x (CL_Model_absTele d k tele) ==> ~CL_Expr_nestOcc names lo hi x
Proof
  rpt gen_tac >> qid_spec_tac `k` >> qid_spec_tac `tele` >> Induct >>
  simp [CL_Model_absTele_def] >>
  metis_tac [CL_Model_nestOcc_abstract1, NOT_LESS]
QED

Triviality field_leaf_loc_split:
  !dep n os. CL_Model_LocList dep (SUC n) os ==>
    ?ty. os = TAKE n os ++ [CL_Expr_fvar dep ty] /\
      CL_Model_LocList (dep + 1) n (TAKE n os) /\ LENGTH (TAKE n os) = n
Proof
  rpt gen_tac >> strip_tac >>
  `CL_Model_LocList (dep + (SUC n - n)) n (TAKE n os)` by
    (irule CL_Model_LocList_take >> simp []) >>
  `CL_Model_LocList (dep + 1) n (TAKE n os)` by
    (`SUC n - n = 1` by decide_tac >> fs []) >>
  `LENGTH (TAKE n os) = n` by metis_tac [CL_Model_LocList_def] >>
  qpat_x_assum `CL_Model_LocList dep (SUC n) os`
    (strip_assume_tac o REWRITE_RULE [CL_Model_LocList_def]) >>
  `dep + SUC n - 1 - n = dep` by decide_tac >>
  qpat_x_assum `!j. j < SUC n ==> _` (qspec_then `n` mp_tac) >>
  simp [oEL_EQ_EL] >> strip_tac >>
  qexists_tac `ty` >> simp [] >>
  `n < LENGTH os` by simp [] >>
  drule TAKE_SUC_BY_TAKE >> simp [SNOC_APPEND, TAKE_LENGTH_ID_rwt]
QED

(* Lean: ConLeche.Model.posD_field_leaf  Model_Inductives_PosFieldLeaf.lean:108 *)
Theorem CL_Model_posD_field_leaf:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx).
    (!(d:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env d e = CL_Except_ok w ==> CL_Expr_looseBVarsBounded 0 e ==> CL_Expr_looseBVarsBounded 0 w) ==>
    (!(J:CL_PosJ) (ts:CL_PosTree list).
       CL_PosD ops env ctx J ts ==>
       (case J of
          CL_PosJ_field prog dep _ e _ nd =>
              CL_NestCtx_hiAt ctx (LENGTH prog) <= dep ==>
              CL_Expr_looseBVarsBounded 0 e ==>
              CL_Expr_looseBVarsBounded 0 nd /\
              (?(tele:CL_Expr list) (leafC:CL_Expr) (w:CL_Expr).
                 nd = CL_Expr_mkPisOf tele leafC /\
                 (!(x:CL_Expr).
                    MEM x tele ==> ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) x) /\
                 (!(os:CL_Expr list).
                    CL_Model_LocList dep (LENGTH tele) os ==>
                    CL_Expr_ErasedEq (CL_Expr_instantiateList leafC os 0) w) /\
                 CL_Model_FieldLeaf ops env ctx prog w ts)
        | _ => T))
Proof
  rpt gen_tac >> disch_tac >>
  ho_match_mp_tac CL_PosD_ind >>
  simp [] >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (strip_tac >> strip_tac >> IF_CASES_TAC >>
      irule field_leaf_empty_tele >> simp [CL_Model_FieldLeaf_def] >> metis_tac [])
  >- (strip_tac >> strip_tac >>
      `CL_Expr_looseBVarsBounded 0 (CL_Expr_forallE a b)` by metis_tac [] >>
      fs [CL_Expr_looseBVarsBounded_def] >>
      `CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiate1 b (CL_Expr_fvar dep a) 0)` by
        (irule CL_looseBVarsBounded_instantiate1 >> simp []) >>
      qpat_x_assum `CL_Expr_looseBVarsBounded 0 (CL_Expr_instantiate1 _ _ 0) ==> _` mp_tac >>
      impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
      conj_tac >- (mp_tac (Q.SPECL [`dep`,`nb`,`0`] CL_looseBVarsBounded_abstract1) >> simp []) >>
      qexistsl_tac [`a :: CL_Model_absTele dep 0 tele`,
                    `CL_Expr_abstract1 leafC dep (LENGTH tele)`,`w`] >>
      simp [CL_Expr_mkPisOf_def, CL_Model_mkPisOf_abstract1, CL_Model_absTele_length] >>
      conj_tac >- (
        `!x. MEM x (CL_Model_absTele dep 0 tele) ==>
         ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) x` by
          (mp_tac (Q.SPECL [`(ctx:CL_NestCtx).names`,`(ctx:CL_NestCtx).nP`,
            `CL_NestCtx_hiAt ctx (LENGTH (prog:CL_NestHole list))`,`dep`,`tele`,`0`] absTele_nestOcc_free) >> simp []) >>
        simp [DISJ_IMP_THM]) >>
      gen_tac >> disch_tac >> drule field_leaf_loc_split >> strip_tac >>
      `CL_Expr_looseBVarsBounded (LENGTH tele) leafC` by
        (metis_tac [SIMP_RULE (srw_ss()) []
          (Q.SPECL [`tele`,`leafC`,`0`] CL_Model_looseBVarsBounded_mkPisOf_body)]) >>
      `CL_Expr_ErasedEq (CL_Expr_instantiateList leafC (TAKE (LENGTH tele) os) 0) w` by
        (first_x_assum irule >> simp []) >>
      irule CL_Expr_ErasedEq_trans >>
      qexists_tac `CL_Expr_instantiateList leafC (TAKE (LENGTH tele) os) 0` >> simp [] >>
      qpat_x_assum `os = TAKE _ os ++ [_]`
        (fn th => CONV_TAC (LAND_CONV (ONCE_DEPTH_CONV (REWR_CONV th)))) >>
      irule CL_Model_abstract1_instantiateList_erasedEq >> simp [])
  >- (strip_tac >> strip_tac >>
      `CL_Expr_looseBVarsBounded 0 w` by
        (qpat_x_assum `!d e w. _` (qspecl_then [`dep`,`e`,`w`] mp_tac) >> simp []) >>
      irule field_leaf_empty_tele >> simp [] >>
      ONCE_REWRITE_TAC [CL_Model_FieldLeaf_def] >> DISJ1_TAC >>
      qexistsl_tac [`i`,`ty`] >> simp [])
  >- (strip_tac >> strip_tac >>
      `CL_Expr_looseBVarsBounded 0 w` by
        (qpat_x_assum `!d e w. _` (qspecl_then [`dep`,`e`,`w`] mp_tac) >> simp []) >>
      irule field_leaf_empty_tele >> simp [] >>
      ONCE_REWRITE_TAC [CL_Model_FieldLeaf_def] >> DISJ2_TAC >> DISJ1_TAC >>
      qexistsl_tac [`i`,`ty`,`h`] >> simp [])
  >- (strip_tac >> strip_tac >>
      `CL_Expr_looseBVarsBounded 0 w` by
        (qpat_x_assum `!d e w. _` (qspecl_then [`dep`,`e`,`w`] mp_tac) >> simp []) >>
      irule field_leaf_empty_tele >> simp [] >>
      ONCE_REWRITE_TAC [CL_Model_FieldLeaf_def] >> DISJ2_TAC >> DISJ2_TAC >> DISJ1_TAC >>
      qexistsl_tac [`n`,`us`,`nPc`,`L`,
        `CL_PosTree_node prog prog
          <|cname := n; lvls := us; ds := TAKE nPc (CL_Expr_getAppArgs w)|> grp ts`] >>
      simp [CL_PosTree_key_def, CL_PosTree_occ_def] >>
      `nPc <= LENGTH (CL_Expr_getAppArgs w)` by decide_tac >> simp [] >>
      qexistsl_tac [`nI`,`cty`] >> simp [ADD_COMM])
  >- (strip_tac >> strip_tac >>
      `CL_Expr_looseBVarsBounded 0 w` by
        (qpat_x_assum `!d e w. _` (qspecl_then [`dep`,`e`,`w`] mp_tac) >> simp []) >>
      irule field_leaf_empty_tele >> simp [] >>
      ONCE_REWRITE_TAC [CL_Model_FieldLeaf_def] >> DISJ2_TAC >> DISJ2_TAC >> DISJ1_TAC >>
      qexistsl_tac [`n`,`us`,`nPc`,`L`,
        `CL_PosTree_node prog []
          <|cname := n; lvls := us; ds := TAKE nPc (CL_Expr_getAppArgs w)|> grp ts`] >>
      `nPc <= LENGTH (CL_Expr_getAppArgs w)` by decide_tac >>
      `CL_NestCtx_hiAt ctx 0 <= CL_NestCtx_hiAt ctx (LENGTH prog)` by
        simp [CL_NestCtx_hiAt_def] >>
      `!x. MEM x (TAKE nPc (CL_Expr_getAppArgs w)) ==>
        CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx (LENGTH prog)` by
        (gen_tac >> disch_tac >> metis_tac [LESS_EQ_TRANS]) >>
      simp [CL_PosTree_key_def, CL_PosTree_occ_def, ADD_COMM])
QED
