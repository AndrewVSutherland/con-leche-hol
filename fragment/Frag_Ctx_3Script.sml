Theory Frag_Ctx_3
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1
  Frag_Tele_2 Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2

(* Lean: Fragment.TeleFitV_mkPis_append  Ctx.lean:435 *)
Theorem TeleFitV_mkPis_append:
  SetLib L ==> !M phi Gamma vs ws b rho. LENGTH vs = LENGTH Gamma ==>
  (TeleFitV L M phi rho (Expr_mkPis Gamma b) (vs ++ ws) <=>
    FitsVals L M phi rho Gamma (REVERSE vs) /\ TeleFitV L M phi (consList (REVERSE vs) rho) b ws)
Proof
  strip_tac >> qx_genl_tac [`M`,`phi`] >> Induct_on `Gamma`
  >- (Cases_on `vs` >> simp[Expr_mkPis_def,FitsVals_def,consList_nil])
  >> qx_genl_tac [`A`,`vs`,`ws`,`b`,`rho`]
  >> qspec_then `vs` strip_assume_tac SNOC_CASES
  >> gvs[Expr_mkPis_def,REVERSE_SNOC] >> strip_tac
  >> first_x_assum (qspecl_then [`l`,`x::ws`,`Expr_pi A b`,`rho`] mp_tac)
  >> SIMP_TAC bool_ss [SNOC_APPEND,GSYM APPEND_ASSOC,APPEND]
  >> simp[TeleFitV_pi_cons,FitsVals_cons,consList_cons,CONJ_ASSOC]
QED

(* Lean: Fragment.TeleFitV_mkPis  Ctx.lean:454 *)
Theorem TeleFitV_mkPis:
  SetLib L ==> !M phi Gamma vs b rho. LENGTH vs = LENGTH Gamma ==>
  (TeleFitV L M phi rho (Expr_mkPis Gamma b) vs <=> FitsVals L M phi rho Gamma (REVERSE vs))
Proof
  rpt strip_tac >>
  drule_then (qspecl_then [`M`,`phi`,`Gamma`,`vs`,`[]`,`b`,`rho`] mp_tac)
    TeleFitV_mkPis_append >> simp[TeleFitV_nil]
QED

(* Lean: Fragment.piBodyV_mkPis  Ctx.lean:465 *)
Theorem piBodyV_mkPis:
  LENGTH vs = LENGTH Gamma ==>
  piBodyV rho (Expr_mkPis Gamma b) vs = SOME (b, consList (REVERSE vs) rho)
Proof
  qid_spec_tac `b` >> qid_spec_tac `vs` >> Induct_on `Gamma`
  >- (Cases_on `vs` >> simp[Expr_mkPis_def,piBodyV_nil,consList_nil])
  >> qx_genl_tac [`A`,`vs`,`b`]
  >> qspec_then `vs` strip_assume_tac SNOC_CASES
  >> gvs[Expr_mkPis_def,REVERSE_SNOC] >> strip_tac
  >> simp[SNOC_APPEND,piBodyV_append,piBodyV_def,piBodyV_nil,consList_cons]
QED

(* Lean: Fragment.interp_varsAt  Ctx.lean:496 *)
Theorem interp_varsAt:
  SetLib L ==> !M phi oo n rho.
  MAP (interp L M phi rho) (Expr_varsAt oo n) = REVERSE (readEnv n (shiftE oo 0 rho))
Proof
  rpt strip_tac >> simp[LIST_EQ_REWRITE,Expr_varsAt_def,readEnv_def,LENGTH_COUNT_LIST]
  >> rpt strip_tac
  >> `PRE (n - x) < n` by intLib.ARITH_TAC
  >> simp[EL_MAP,EL_REVERSE,EL_COUNT_LIST,interp_bvar,shiftE_def,LENGTH_COUNT_LIST]
  >> AP_TERM_TAC >> intLib.ARITH_TAC
QED

(* Lean: Fragment.interp_atCtx  Ctx.lean:509 *)
Theorem interp_atCtx:
  SetLib L ==> !M phi nF k l oo d ys ihs fs os ps rho e.
  LENGTH ys = d ==> LENGTH ihs = l ==> LENGTH fs = nF ==> LENGTH os = oo ==> k <= nF ==>
  interp L M phi (consList ys (consList ihs (consList fs (consList os (consList ps rho)))))
    (Expr_atCtx nF k l oo d e) =
  interp L M phi (consList ys (consList (DROP (nF - k) fs) (consList ps rho))) e
Proof
  rpt strip_tac >> asm_simp_tac bool_ss [Expr_atCtx_def,interp_liftN]
  >> AP_THM_TAC >> AP_TERM_TAC
  >> `LENGTH (ys ++ ihs ++ fs) = nF + l + d` by
       (simp[] >> intLib.ARITH_TAC)
  >> `shiftE oo (nF + l + d)
        (consList (ys ++ ihs ++ fs) (consList os (consList ps rho))) =
        consList (ys ++ ihs ++ fs) (consList ps rho)` by
       (irule shiftE_consList_mid >> simp[])
  >> pop_assum (fn th => REWRITE_TAC [SIMP_RULE bool_ss [consList_append] th])
  >> `LENGTH (ihs ++ TAKE (nF - k) fs) = nF - k + l` by
       (`nF - k <= LENGTH fs` by intLib.ARITH_TAC >> simp[LENGTH_TAKE,ADD_COMM])
  >> `consList ihs (consList fs (consList ps rho)) =
      consList (ihs ++ TAKE (nF - k) fs) (consList (DROP (nF - k) fs) (consList ps rho))` by
       (simp[consList_append]
        >> AP_TERM_TAC
        >> qspecl_then [`TAKE (nF - k) fs`,`DROP (nF - k) fs`,`consList ps rho`]
             mp_tac consList_append
        >> simp[TAKE_DROP])
  >> pop_assum (fn th => REWRITE_TAC [th])
  >> irule shiftE_consList_mid >> simp[]
QED

(* Lean: Fragment.FitsVals_liftCtx_atCtx  Ctx.lean:531 *)
Theorem FitsVals_liftCtx_atCtx:
  SetLib L ==> !M phi nF k l oo ihs fs os ps rho Gamma vs.
  LENGTH ihs = l ==> LENGTH fs = nF ==> LENGTH os = oo ==> k <= nF ==>
  (FitsVals L M phi (consList ihs (consList fs (consList os (consList ps rho))))
    (Expr_liftCtx (\t TT. Expr_atCtx nF k l oo t TT) Gamma) vs <=>
   FitsVals L M phi (consList (DROP (nF - k) fs) (consList ps rho)) Gamma vs)
Proof
  rpt strip_tac >> qid_spec_tac `vs` >> Induct_on `Gamma`
  >- (Cases_on `vs` >> simp[Expr_liftCtx_def,FitsVals_def])
  >> gen_tac >> Cases_on `vs` >> simp[Expr_liftCtx_def,FitsVals_def]
  >> Cases_on `LENGTH t = LENGTH Gamma`
  >- simp[interp_atCtx]
  >> metis_tac[FitsVals_length]
QED

(* Lean: Fragment.FitsVals_liftCtx_liftN  Ctx.lean:551 *)
Theorem FitsVals_liftCtx_liftN:
  SetLib L ==> !M phi oo os ps rho Gamma vs. LENGTH os = oo ==>
  (FitsVals L M phi (consList os (consList ps rho))
    (Expr_liftCtx (\k A. Expr_liftN oo A k) Gamma) vs <=>
   FitsVals L M phi (consList ps rho) Gamma vs)
Proof
  rpt strip_tac >> qid_spec_tac `vs` >> Induct_on `Gamma`
  >- (Cases_on `vs` >> simp[Expr_liftCtx_def,FitsVals_def])
  >> gen_tac >> Cases_on `vs` >> simp[Expr_liftCtx_def,FitsVals_def]
  >> Cases_on `LENGTH t = LENGTH Gamma`
  >- simp[interp_liftN,shiftE_consList_mid]
  >> metis_tac[FitsVals_length]
QED

(* Lean: Fragment.interp_liftCtx_liftN_entry  Ctx.lean:568 *)
Theorem interp_liftCtx_liftN_entry:
  SetLib L ==> !M phi oo os ps vs rho A. LENGTH os = oo ==>
  interp L M phi (consList vs (consList os (consList ps rho))) (Expr_liftN oo A (LENGTH vs)) =
  interp L M phi (consList vs (consList ps rho)) A
Proof
  rpt strip_tac >> simp[interp_liftN,shiftE_consList_mid]
QED
