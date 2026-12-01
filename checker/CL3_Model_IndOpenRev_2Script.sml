Theory CL3_Model_IndOpenRev_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Shift_1 CL_Verify_Leaves_1 CLT_Term_Syntax CL_Verify_Denote_OpenRevDenote_1
  CLT_Verify_Denote_OpenVars CLT_Kernel_Expr CLT_Verify_Denote_VClosed CL_Model_Rules_IotaSoundKit_2
  CLT_Kernel_Name CL_Verify_Denote_1 CLT_Kernel_ExprOps CL_Verify_InstSpine_1 CL_Verify_Denote_Shift_2
  CL_Verify_Subst_1 CLT_Term_Subst CLT_Model_Env_Laws CLT_Kernel_Env CLT_Verify_Shift CLT_Verify_Denote_Lemmas
  CLT_Verify_Denote CL3_Verify_Denote_TeleOpen_1 CL3_Model_IndOpenRev_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.pinCross  Model_IndOpenRev.lean:273 *)
Theorem CL_Model_pinCross:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num).
    (!(n:CL_Name) (psi:CL_Name -> num) (k:num). CL_Term_Term_liftN 1 (acval n psi) k = acval n psi) ==>
    (!(n:CL_Name) (psi:CL_Name -> num) (y:CL_Term_Term) (k:num).
       CL_Term_Term_inst (acval n psi) y k = acval n psi) ==>
    (!(n:CL_Name) (psi:CL_Name -> num). CL_Term_Term_Closed (acval n psi)) ==>
    (!(rP:num) (cnF:num) (q:CL_Term_Term) (os:CL_Expr list).
       LENGTH os = rP ==>
       (!(i:num) (x:CL_Expr). oEL i os = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar i ty)) ==>
       (!(x:CL_Expr). MEM x os ==> CL_Expr_WScoped (rP + cnF) x) ==>
       (!(x:CL_Expr). MEM x os ==> CL_Expr_looseBVarsBounded 0 x) ==>
       (!(p:CL_Expr).
          ~CL_Expr_hasFvar p ==>
          CL_Expr_looseBVarsBounded rP p ==>
          (!(vpa:CL_Term_Term).
             CL_Verify_denote acval env phi rP (CL_Verify_openRev 0 rP p) = SOME vpa ==>
             (!(zs:CL_Term_Term list).
                LENGTH zs = rP ==>
                (!(vals:CL_Term_Term list) (n:num).
                   LENGTH vals = n ==>
                   rP <= n ==>
                   n <= rP + cnF ==>
                   TAKE rP vals = zs ==>
                   (?(w0:CL_Term_Term).
                      CL_Verify_denote acval env phi (rP + cnF) (CL_Expr_instSpine os (rP - 1) p) = SOME w0 /\
                      CL_Term_Term_instSeq (vals ++ REPLICATE (rP + cnF - n) q) (rP + cnF - 1) w0 =
                        CL_Term_Term_instRevChain zs vpa))))))
Proof
  rpt strip_tac >>
  qabbrev_tac `vs = MAP (\j. CL_Term_Term_bvar (rP + cnF - 1 - j)) (COUNT_LIST rP)` >>
  `CL_Verify_DenoteSpine acval env phi (rP + cnF) os vs` by
    (match_mp_tac (SIMP_RULE bool_ss [AND_IMP_INTRO] (Q.SPECL
       [`acval`, `env`, `phi`, `rP + cnF`, `os`, `vs`] CL_Model_DenoteSpine_of_getD)) >>
     conj_tac >- simp [Abbr `vs`, LENGTH_COUNT_LIST] >>
     qx_gen_tac `i` >> strip_tac >>
     `i < rP` by fs [] >>
     `?ty. EL i os = CL_Expr_fvar i ty` by
       (qpat_x_assum `!i x. oEL i os = SOME x ==> _`
         (qspecl_then [`i`, `EL i os`] mp_tac) >> simp [oEL_THM]) >>
     simp [Abbr `vs`, CL_List_getD_def, CL_Option_getD_def,
           oEL_THM, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST,
           CL_Verify_denote_fvar]) >>
  `CL_Expr_fvarsBelow (rP + cnF) p` by
    (irule CL_Verify_Expr_fvarsBelow_of_fvarLeaves >>
     drule CL_Expr_fvarLeaves_eq_nil_of_not_hasFvar >> simp []) >>
  `!a. MEM a os ==> CL_Expr_WScoped (rP + cnF) a /\ CL_Expr_looseBVarsBounded 0 a` by
    simp [] >>
  `CL_Verify_denote acval env phi (rP + cnF + rP)
     (CL_Verify_openRev (rP + cnF) rP p) = SOME vpa` by
    (qspecl_then [`env`, `phi`, `acval`] mp_tac CL_Model_Rules_denote_openRev_base >>
     simp [] >> disch_then (qspec_then `p` mp_tac) >> simp []) >>
  `CL_Verify_denote acval env phi (rP + cnF)
     (CL_Expr_instSpine os (rP - 1) p) = SOME (CL_Term_Term_instRevChain vs vpa)` by
    (qspecl_then [`env`, `phi`, `acval`] mp_tac CL_Model_Rules_denote_openRev >>
     simp [] >> disch_then (qspecl_then [`os`, `p`, `rP + cnF`] mp_tac) >>
     simp [CL_Expr_instSpine_eq_instSeq] >> disch_then (qspec_then `vs` mp_tac) >> fs []) >>
  `CL_Expr_WScoped rP (CL_Verify_openRev 0 rP p)` by
    (qspecl_then [`p`, `0`] mp_tac CL_Verify_openRev_WScoped >>
     simp [CL_Expr_WScoped_of_not_hasFvar]) >>
  `CL_Expr_looseBVarsBounded 0 (CL_Verify_openRev 0 rP p)` by
    (qspecl_then [`p`, `0`, `rP`, `0`] mp_tac CL_Verify_openRev_bounded >> simp []) >>
  `CL_Term_Term_bvarsBelow rP vpa` by
    (irule CL_Verify_denote_bvarsBelow >> metis_tac []) >>
  qexists_tac `CL_Term_Term_instRevChain vs vpa` >> simp [] >>
  qspecl_then [`rP`, `cnF`, `zs`, `q`] mp_tac CL_Model_nestedChain >>
  impl_tac >- simp [TAKE_LENGTH_ID_rwt] >>
  disch_then (qspecl_then [`vals`, `n`, `vpa`] mp_tac) >>
  fs [TAKE_LENGTH_ID_rwt, Abbr `vs`]
QED
