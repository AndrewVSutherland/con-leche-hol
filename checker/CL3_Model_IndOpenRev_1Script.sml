Theory CL3_Model_IndOpenRev_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Kernel_Name CLT_Model_Env_Laws CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote CLT_Verify_Denote_Lemmas
  CLT_Verify_Denote_OpenVars CLT_Verify_Denote_VClosed CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM
  CL_T3PairM CL_T3TeleS CL_T3Triple CL_Verify_Denote_VClosed_1 CL_Verify_Denote_Inst_1 CL_Verify_Leaves_1
  CL_Verify_Denote_OpenRevDenote_1 CL_Model_Rules_IotaSoundKit_2 CL_Verify_Denote_1 CL_Verify_InstSpine_1
  CL_Verify_Subst_1 CL3_Verify_Denote_TeleOpen_1 CL3_Model_IndSubst_1 CL3_Model_IndSubst_2
  CL3_Verify_Denote_IndFrame_1 CL3_Verify_Denote_IndFrame_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.instSeqAV_eq_self_of_bvarsBelow  Model_IndOpenRev.lean:53 *)
Theorem CL_Model_instSeqAV_eq_self_of_bvarsBelow:
  !(vs:CL_Term_Term list) (t:num) (X:CL_Term_Term) (m:num).
    CL_Term_Term_bvarsBelow m X ==> m + LENGTH vs <= t + 1 ==> CL_Term_Term_instSeq vs t X = X
Proof
  Induct_on `vs` >> simp [CL_Term_Term_instSeq_def] >>
  rpt strip_tac >>
  `m <= t` by decide_tac >>
  `CL_Term_Term_bvarsBelow t X` by metis_tac [CL_Term_Term_bvarsBelow_mono] >>
  asm_simp_tac (srw_ss()) [CL_Term_Term_inst_eq_self] >>
  Cases_on `t` >> fs []
  >- (`LENGTH vs = 0` by decide_tac >> fs [CL_Term_Term_instSeq_def]) >>
  first_x_assum irule >> qexists_tac `m` >> simp [] >> decide_tac
QED

(* Lean: ConLeche.Model.instSeqAV_instRevChain  Model_IndOpenRev.lean:76 *)
Theorem CL_Model_instSeqAV_instRevChain:
  !(bs:CL_Term_Term list) (X:CL_Term_Term) (vs:CL_Term_Term list) (t:num).
    LENGTH vs <= t + 1 ==>
    CL_Term_Term_instSeq vs t (CL_Term_Term_instRevChain bs X) =
      CL_Term_Term_instRevChain (MAP (CL_Term_Term_instSeq vs t) bs)
        (CL_Term_Term_instSeq vs (t + LENGTH bs) X)
Proof
  Induct_on `bs`
  >- simp [CL_Term_Term_instRevChain_def] >>
  rpt gen_tac >> disch_tac >>
  PURE_REWRITE_TAC [CL_Term_Term_instRevChain_def, MAP, LENGTH, LENGTH_MAP] >>
  qpat_x_assum `!X vs t. _` (qspecl_then [
    `CL_Term_Term_inst X (CL_Term_Term_liftN (LENGTH bs) h 0) 0`, `vs`, `t`] mp_tac) >>
  impl_tac >- (first_assum ACCEPT_TAC) >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  qspecl_then [`vs`, `t + LENGTH bs`, `X`, `CL_Term_Term_liftN (LENGTH bs) h 0`] mp_tac
    CL_Model_instSeqAV_inst0 >>
  impl_tac >- decide_tac >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  qspecl_then [`vs`, `t`, `LENGTH bs`, `h`] mp_tac CL_Model_instSeqAV_liftN0 >>
  impl_tac >- (first_assum ACCEPT_TAC) >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  `t + LENGTH bs + 1 = t + SUC (LENGTH bs)` by decide_tac >> simp []
QED

(* Lean: ConLeche.Model.padHit  Model_IndOpenRev.lean:106 *)
Theorem CL_Model_padHit:
  !(KK:num) (q:CL_Term_Term) (n:num) (p:num) (vals:CL_Term_Term list).
    p < n ==>
    LENGTH vals = n ==>
    n <= KK ==>
    CL_Term_Term_instSeq (vals ++ REPLICATE (KK - n) q) (KK - 1) (CL_Term_Term_bvar (KK - 1 - p)) =
      CL_List_getD vals p CL_Term_instInhabitedTerm
Proof
  rpt strip_tac >>
  `LENGTH (vals ++ REPLICATE (KK - n) q) = KK` by
    (simp [] >> decide_tac) >>
  `KK - 1 - (KK - 1 - p) = p /\ KK - 1 - p < KK /\ p < LENGTH vals` by decide_tac >>
  qspecl_then [`vals ++ REPLICATE (KK - n) q`, `0`, `KK - 1 - p`,
    `CL_List_getD vals p CL_Term_instInhabitedTerm`] mp_tac CL_Model_instSeqAV_bvar_hit >>
  simp [oEL_THM, EL_APPEND_EQN, CL_List_getD_def, CL_Option_getD_def, CL_Term_Term_liftN_zero]
QED

(* Lean: ConLeche.Model.nestedChain  Model_IndOpenRev.lean:137 *)
Theorem CL_Model_nestedChain:
  !(rP:num) (cnF:num) (xs:CL_Term_Term list) (q:CL_Term_Term).
    LENGTH (TAKE rP xs) = rP ==>
    (!(vals:CL_Term_Term list) (n:num) (wp:CL_Term_Term).
       LENGTH vals = n ==>
       n <= rP + cnF ==>
       rP <= n ==>
       TAKE rP vals = TAKE rP xs ==>
       CL_Term_Term_bvarsBelow rP wp ==>
       CL_Term_Term_instSeq (vals ++ REPLICATE (rP + cnF - n) q) (rP + cnF - 1)
         (CL_Term_Term_instRevChain (MAP (\(j:num). CL_Term_Term_bvar (rP + cnF - 1 - j)) (COUNT_LIST rP)) wp) =
         CL_Term_Term_instRevChain (TAKE rP xs) wp)
Proof
  rpt strip_tac >>
  qabbrev_tac `pad = vals ++ REPLICATE (rP + cnF - n) q` >>
  `LENGTH pad = rP + cnF` by (simp [Abbr `pad`] >> decide_tac) >>
  `LENGTH pad <= rP + cnF - 1 + 1 /\
   rP + LENGTH pad <= (rP + cnF - 1 + rP) + 1` by decide_tac >>
  qspecl_then [`MAP (\j. CL_Term_Term_bvar (rP + cnF - 1 - j)) (COUNT_LIST rP)`,
    `wp`, `pad`, `rP + cnF - 1`] mp_tac CL_Model_instSeqAV_instRevChain >>
  impl_tac >- decide_tac >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  PURE_REWRITE_TAC [LENGTH_MAP, LENGTH_COUNT_LIST, MAP_MAP_o, o_DEF] >>
  qspecl_then [`pad`, `rP + cnF - 1 + rP`, `wp`, `rP`] mp_tac
    CL_Model_instSeqAV_eq_self_of_bvarsBelow >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  impl_tac >- decide_tac >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  AP_THM_TAC >> AP_TERM_TAC >>
  simp [LIST_EQ_REWRITE, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST] >>
  rpt strip_tac >>
  `x < n /\ x < LENGTH vals` by decide_tac >>
  qspecl_then [`rP + cnF`, `q`, `n`, `x`, `vals`] mp_tac CL_Model_padHit >>
  simp [GSYM (ASSUME ``pad = vals ++ REPLICATE (rP + cnF - n) q``),
        CL_List_getD_def, oEL_THM, CL_Option_getD_def] >>
  `EL x (TAKE rP vals) = EL x vals` by simp [EL_TAKE] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.DenoteSpine.of_getD  Model_IndOpenRev.lean:177 *)
Theorem CL_Model_DenoteSpine_of_getD:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (d:num) (ass:CL_Expr list) (vs:CL_Term_Term list).
    LENGTH ass = LENGTH vs ==>
    (!(q:num).
       q < LENGTH ass ==>
       CL_Verify_denote acval env phi d (CL_List_getD ass q CL_instInhabitedExpr) =
         SOME (CL_List_getD vs q CL_Term_instInhabitedTerm)) ==>
    CL_Verify_DenoteSpine acval env phi d ass vs
Proof
  ntac 4 gen_tac >> Induct_on `ass`
  >- (Cases_on `vs` >> simp [CL_Verify_DenoteSpine_nil]) >>
  Cases_on `vs` >> simp [] >> rpt strip_tac >>
  irule CL_Verify_DenoteSpine_cons >> conj_tac
  >- (qpat_x_assum `!q. _ ==> CL_Verify_denote _ _ _ _ (CL_List_getD (_::ass) q _) = _` (qspec_then `0` mp_tac) >>
      simp [CL_List_getD_def, CL_Option_getD_def, oEL_def]) >>
  qpat_x_assum `!vs. _` irule >> simp [] >>
  rpt strip_tac >>
  qpat_x_assum `!q. _ ==> CL_Verify_denote _ _ _ _ (CL_List_getD (_::ass) q _) = _` (qspec_then `SUC q` mp_tac) >>
  simp [CL_List_getD_def, oEL_def]
QED

(* Lean: ConLeche.Model.pinOpenRevReads  Model_IndOpenRev.lean:204 *)
Theorem CL_Model_pinOpenRevReads:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num).
    (!(n:CL_Name) (psi:CL_Name -> num) (k:num). CL_Term_Term_liftN 1 (acval n psi) k = acval n psi) ==>
    (!(n:CL_Name) (psi:CL_Name -> num) (y:CL_Term_Term) (k:num).
       CL_Term_Term_inst (acval n psi) y k = acval n psi) ==>
    (!(n:CL_Name) (psi:CL_Name -> num). CL_Term_Term_Closed (acval n psi)) ==>
    (!(rP:num) (cnF:num) (os:CL_Expr list).
       LENGTH os = rP ==>
       (!(i:num) (x:CL_Expr). oEL i os = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar i ty)) ==>
       (!(x:CL_Expr). MEM x os ==> CL_Expr_WScoped (rP + cnF) x) ==>
       (!(x:CL_Expr). MEM x os ==> CL_Expr_looseBVarsBounded 0 x) ==>
       (!(p:CL_Expr).
          ~CL_Expr_hasFvar p ==>
          CL_Expr_looseBVarsBounded rP p ==>
          (!(w0:CL_Term_Term).
             CL_Verify_denote acval env phi (rP + cnF) (CL_Expr_instSpine os (rP - 1) p) = SOME w0 ==>
             (?(vpa:CL_Term_Term). CL_Verify_denote acval env phi rP (CL_Verify_openRev 0 rP p) = SOME vpa))))
Proof
  rpt strip_tac >>
  qabbrev_tac `vs = MAP (\j. CL_Term_Term_bvar (rP + cnF - 1 - j)) (COUNT_LIST rP)` >>
  `CL_Verify_DenoteSpine acval env phi (rP + cnF) os vs` by
    (qspecl_then [`acval`, `env`, `phi`, `rP + cnF`, `os`, `vs`] mp_tac CL_Model_DenoteSpine_of_getD >>
     impl_tac >- simp [Abbr `vs`, LENGTH_COUNT_LIST] >>
     impl_tac >-
       (rpt strip_tac >>
        `q < rP` by decide_tac >>
        `oEL q os = SOME (EL q os)` by simp [oEL_THM] >>
        qpat_x_assum `!i x. oEL i os = SOME x ==> _` (qspecl_then [`q`, `EL q os`] mp_tac) >>
        impl_tac >- (first_assum ACCEPT_TAC) >> strip_tac >>
        simp [Abbr `vs`, CL_List_getD_def, CL_Option_getD_def, oEL_THM,
              LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST, CL_Verify_denote_fvar]) >>
     simp []) >>
  `CL_Expr_fvarsBelow (rP + cnF) p` by
    (irule CL_Verify_Expr_fvarsBelow_of_fvarLeaves >>
     simp [CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar]) >>
  `CL_Verify_denote acval env phi (rP + cnF) (CL_Expr_instSeq os (LENGTH os - 1) p) =
    OPTION_MAP (CL_Term_Term_instRevChain vs)
       (CL_Verify_denote acval env phi (rP + cnF + LENGTH os)
          (CL_Verify_openRev (rP + cnF) (LENGTH os) p))` by
    (irule CL_Model_Rules_denote_openRev >> simp []) >>
  `CL_Verify_denote acval env phi (rP + cnF + rP) (CL_Verify_openRev (rP + cnF) rP p) =
   CL_Verify_denote acval env phi rP (CL_Verify_openRev 0 rP p)` by
    (irule CL_Model_Rules_denote_openRev_base >> simp []) >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Expr_instSeq _ _ _) = OPTION_MAP _ _` mp_tac >>
  qpat_x_assum `LENGTH os = rP` (fn th => PURE_REWRITE_TAC [th, GSYM CL_Expr_instSpine_eq_instSeq]) >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Verify_openRev (rP + cnF) rP p) = _`
    (fn th => PURE_REWRITE_TAC [th]) >>
  qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Expr_instSpine _ _ _) = SOME w0`
    (fn th => PURE_REWRITE_TAC [th]) >>
  Cases_on `CL_Verify_denote acval env phi rP (CL_Verify_openRev 0 rP p)` >> simp []
QED
