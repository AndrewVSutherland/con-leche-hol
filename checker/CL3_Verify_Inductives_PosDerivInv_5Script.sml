Theory CL3_Verify_Inductives_PosDerivInv_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Prelude CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env
  CLT3_Kernel_ExprOps CLT3_Kernel_CheckerBase CLT_Kernel_Basis_Names CLT_Verify_Shift
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2
  CL3_Verify_Inductives_PosDerivFun_1 CL3_Verify_Inductives_PosDerivFun_2 CL3_Verify_Inductives_PosDerivFun_3
  CL3_Verify_Inductives_PosDerivInv_1 CL3_Verify_Inductives_PosDerivInv_2 CL3_Verify_Inductives_PosDerivInv_3
  CL3_Verify_Inductives_PosDerivInv_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.contNew_split  Verify_Inductives_PosDerivInv.lean:673 *)
Theorem CL_contNew_split:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (prog:CL_NestHole list) (n:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (st:CL_NestState) (st':CL_NestState).
    (?(nI:num) (cty:CL_Expr) (grp:(CL_Name # CL_Expr) list).
       CL_nestInstType_CheckM ctx ops env (CL_NestCtx_hiAt ctx (LENGTH (CL_nestWalkStack ctx prog ds)))
         (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey) =
         CL_Except_ok (nI, cty) /\
       CL_List_headQ grp = SOME (n, cty) /\
       (?(ts:CL_PosTree list).
          CL_PosD ops env ctx (CL_PosJ_frame (CL_nestWalkStack ctx prog ds) us ds grp) ts /\
          CL_NodesIn ops env ctx st st'
            [CL_PosTree_node prog (CL_nestWalkStack ctx prog ds)
               (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey)
               grp
               ts])) ==>
    (?(nI:num) (cty:CL_Expr) (grp:(CL_Name # CL_Expr) list).
       CL_nestInstType_CheckM ctx ops env (CL_NestCtx_hiAt ctx (LENGTH prog))
         (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey) =
         CL_Except_ok (nI, cty) /\
       CL_List_headQ grp = SOME (n, cty) /\
       (?(ts:CL_PosTree list).
          CL_PosD ops env ctx (CL_PosJ_frame prog us ds grp) ts /\
          CL_NodesIn ops env ctx st st'
            [CL_PosTree_node prog prog (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey) grp ts])) \/
    (!(x:CL_Expr). MEM x ds ==> CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx 0) /\
    (?(grp:(CL_Name # CL_Expr) list) (ts:CL_PosTree list).
       CL_PosD ops env ctx (CL_PosJ_frame [] us ds grp) ts /\
       MEM n (MAP (\(x:CL_Name # CL_Expr). FST x) grp) /\
       CL_NodesIn ops env ctx st st'
         [CL_PosTree_node prog [] (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey) grp ts])
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `EVERY (\x. CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx 0) ds`
  >- (DISJ2_TAC >> conj_tac
      >- fs [EVERY_MEM] >>
      qexistsl_tac [`grp`, `ts`] >> simp [CL_nestWalkStack_def] >>
      Cases_on `grp` >> fs [CL_List_headQ_def, CL_nestWalkStack_def]) >>
  DISJ1_TAC >> qexistsl_tac [`nI`, `cty`, `grp`] >>
  conj_tac
  >- (qpat_x_assum `CL_nestInstType_CheckM _ _ _ _ _ = _` mp_tac >>
      simp [CL_nestWalkStack_def]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexists_tac `ts` >>
  qpat_x_assum `CL_PosD _ _ _ _ _` mp_tac >>
  qpat_x_assum `CL_NodesIn _ _ _ _ _ _` mp_tac >>
  simp [CL_nestWalkStack_def]
QED

(* Lean: ConLeche.nestContKey_deriv  Verify_Inductives_PosDerivInv.lean:706 *)
Theorem CL_nestContKey_deriv:
  !(ops:CL_CheckerOps_CheckM) (env:CL_Env) (ctx:CL_NestCtx) (rec:CL_NestHole list -> num -> num -> CL_Expr -> CL_NestState -> (CL_CheckError, CL_NestFieldKind # (CL_Expr # CL_NestState)) CL_Except).
    CL_NestCtxOk ctx ==>
    (!(dep:num) (e:CL_Expr) (w:CL_Expr).
       ops.whnf env dep e = CL_Except_ok w ==> CL_Expr_WScoped dep e ==> CL_Expr_WScoped dep w) ==>
    CL_RunDeriv ops env ctx rec ==>
    (!(prog:CL_NestHole list).
       CL_ProgScoped ctx prog ==>
       (!(kb:num) (n:CL_Name) (us:CL_Level list).
          ~MEM n ctx.names ==>
          n <> CL_quotName ==>
          (!(ds:CL_Expr list).
             (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH prog)) x) ==>
             (!(nPc:num).
                LENGTH ds = nPc ==>
                (?(L:(CL_ConstantVal # num) list). CL_nestContainer ctx n = SOME (nPc, L)) ==>
                (!(nI:num) (cty:CL_Expr).
                   CL_nestInstType_CheckM ctx ops env (CL_NestCtx_hiAt ctx (LENGTH prog))
                     (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey) =
                     CL_Except_ok (nI, cty) ==>
                   (!(st:CL_NestState) (k:CL_NestFieldKind) (st':CL_NestState).
                      CL_nestContKey_CheckM ctx ops env rec prog kb n us ds nPc cty st =
                        CL_Except_ok (k, st') ==>
                      CL_DerivCache ops env ctx st ==>
                      CL_DerivCache ops env ctx st' /\
                      k = CL_NestFieldKind_nested (kb <> 0) /\
                      ((?(nI1:num) (cty1:CL_Expr) (grp:(CL_Name # CL_Expr) list).
                          CL_nestInstType_CheckM ctx ops env (CL_NestCtx_hiAt ctx (LENGTH prog))
                            (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey) =
                            CL_Except_ok (nI1, cty1) /\
                          CL_List_headQ grp = SOME (n, cty1) /\
                          (?(ts:CL_PosTree list).
                             CL_PosD ops env ctx (CL_PosJ_frame prog us ds grp) ts /\
                             CL_NodesIn ops env ctx st st'
                               [CL_PosTree_node prog prog
                                  (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey)
                                  grp
                                  ts])) \/
                       (!(x:CL_Expr). MEM x ds ==> CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx 0) /\
                       (?(grp:(CL_Name # CL_Expr) list) (ts:CL_PosTree list).
                          CL_PosD ops env ctx (CL_PosJ_frame [] us ds grp) ts /\
                          MEM n (MAP (\(x:CL_Name # CL_Expr). FST x) grp) /\
                          CL_NodesIn ops env ctx st st'
                            [CL_PosTree_node prog [] (<| cname := n ; lvls := us ; ds := ds |> : CL_NestKey)
                               grp
                               ts]))))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `CL_nestContKey_CheckM _ _ _ _ _ _ _ _ _ _ _ _ = _`
    (assume_tac o REWRITE_RULE [CL_nestContKey_CheckM_def]) >>
  Cases_on `MEM (<|cname := n; lvls := us; ds := ds|> : CL_NestKey) st.active`
  >- fs [] >>
  Cases_on `EVERY (\x. CL_Expr_fvarB x <= CL_NestCtx_hiAt ctx 0) ds /\
            MEM (<|cname := n; lvls := us; ds := ds|> : CL_NestKey) st.keys`
  >- (gvs [] >>
      `CL_KeyDR ops env ctx st.ctorNfs
         (<|cname := n; lvls := us; ds := ds|> : CL_NestKey)` by
        (qpat_assum `CL_DerivCache _ _ _ _`
           (mp_tac o REWRITE_RULE [CL_DerivCache_def]) >>
         disch_then (qspec_then `<|cname := n; lvls := us; ds := ds|> : CL_NestKey`
                                 mp_tac) >>
         fs [EVERY_MEM]) >>
      qpat_x_assum `CL_KeyDR _ _ _ _ _` mp_tac >>
      simp [CL_KeyDR_def] >> strip_tac >>
      DISJ2_TAC >> conj_tac >- fs [EVERY_MEM] >>
      qexistsl_tac [`grp`, `ts`] >> simp [] >>
      irule CL_NodesIn_hit >> simp []) >>
  qpat_x_assum `(if _ then _ else _) = _` mp_tac >>
  simp [] >> disch_tac >>
  (fn (g as (asl,_)) =>
    let
      fun use_h th =
        let val p = boolSyntax.lhand (concl th)
        in case List.find (aconv p) asl of
             SOME a => MP th (ASSUME a)
           | NONE => raise Fail ("Missing new-key premise: " ^ term_to_string p)
        end
      val derived = Q.SPECL [`ops`, `env`, `ctx`, `rec`] CL_nestContNew_deriv
        |> use_h |> use_h |> use_h |> Q.SPEC `prog` |> use_h
        |> Q.SPECL [`kb`, `n`, `us`] |> use_h |> use_h |> Q.SPEC `ds` |> use_h
        |> Q.SPEC `nPc` |> use_h |> use_h |> Q.SPECL [`nI`, `cty`] |> use_h
        |> Q.SPECL [`st`, `k`, `st'`] |> use_h |> use_h
      val post = CONJUNCT2 derived
      val split = MATCH_MP CL_contNew_split (CONJUNCT2 post)
    in (mp_tac (CONJ (CONJUNCT1 derived) (CONJ (CONJUNCT1 post) split)) >> simp []) g
    end)
QED
