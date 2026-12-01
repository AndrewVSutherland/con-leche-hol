Theory CL3_Verify_Inductives_NfMemberFree_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT3_Kernel_Error CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env CLT_Kernel_Env
  CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Level CLT3_Kernel_Name CLT_Kernel_ExprOps
  CLT_Kernel_Basis_Names CLT_Kernel_Level CLT3_Kernel_ExprOps CLT3_Kernel_CheckerBase CLT_Verify_Shift
  CLT_Kernel_CoreDefs CL_Kernel_Name_1 CL3_Kernel_TypeChecker_1 CL3_Kernel_CoreIO_1
  CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2 CL3_Verify_Inductives_PosDeriv_3
  CL3_Kernel_Inductives_Positivity_1 CL3_Kernel_CheckerBase_1 CL3_Verify_Inductives_NfMemberFree_1
  CL3_Verify_Inductives_NfMemberFree_2 CL3_Verify_Inductives_NfMemberFree_3
  CL3_Verify_Inductives_NfMemberFree_4 CL3_Verify_Inductives_NfMemberFree_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.whnf_occDeep  Verify_Inductives_NfMemberFree.lean:842 *)
Theorem CL_whnf_occDeep:
  !(mode:CL_CheckMode) (env:CL_Env) (names:CL_Name list).
    CL_WhnfNamesFree env names ==>
    (!(fuel:num) (d:num) (e:CL_Expr) (w:CL_Expr).
       CL_whnf mode F env fuel d e = CL_Except_ok w ==>
       ~CL_Expr_occDeep names e ==>
       ~CL_Expr_occDeep names w)
Proof
  metis_tac [CL_whnfPres_occDeep]
QED

(* Lean: ConLeche.PosJ.NfFree  Verify_Inductives_NfMemberFree.lean:851 *)
Definition CL_PosJ_NfFree_def:
  ((CL_PosJ_NfFree : CL_Name list -> CL_PosJ -> bool) (names:CL_Name list) (CL_PosJ_field _ _ _ e _ nff) <=>
     ~CL_Expr_occDeep names e ==> ~CL_Expr_occDeep names nff) /\
  ((CL_PosJ_NfFree : CL_Name list -> CL_PosJ -> bool) (names:CL_Name list)
     (CL_PosJ_tele _ _ _ _ cur _ nds res) <=>
     ~CL_Expr_occDeep names cur ==>
     (!(p:CL_Expr). MEM p nds ==> ~CL_Expr_occDeep names p) /\ ~CL_Expr_occDeep names res) /\
  ((CL_PosJ_NfFree : CL_Name list -> CL_PosJ -> bool) (names:CL_Name list) _ <=> T)
End

Theorem local_occDeep_open:
  !names b dep a.
    ~CL_Expr_occDeep names a /\ ~CL_Expr_occDeep names b ==>
    ~CL_Expr_occDeep names (CL_Expr_instantiate1 b (CL_Expr_fvar dep a) 0)
Proof
  rpt strip_tac >>
  mp_tac (Q.SPECL [`names`, `CL_Expr_fvar dep a`] CL_Expr_occDeep_instantiate1) >>
  simp [CL_Expr_occDeep_def] >> metis_tac []
QED

Theorem local_posD_free:
  !ops env ctx.
    (!d e w. ops.whnf env d e = CL_Except_ok w ==>
             ~CL_Expr_occDeep ctx.names e ==> ~CL_Expr_occDeep ctx.names w) ==>
    !j ts. CL_PosD ops env ctx j ts ==> CL_PosJ_NfFree ctx.names j
Proof
  rpt gen_tac >> disch_tac >> ho_match_mp_tac CL_PosD_ind >>
  simp [CL_PosJ_NfFree_def, CL_Expr_occDeep_def] >>
  rpt conj_tac
  >- (rw [] >> metis_tac [])
  >- (rpt strip_tac >>
      `~CL_Expr_occDeep ctx.names (CL_Expr_forallE a b)` by metis_tac [] >>
      fs [CL_Expr_occDeep_def] >>
      metis_tac [local_occDeep_open, CL_Expr_occDeep_abstract1])
  >- metis_tac []
  >- metis_tac []
  >- metis_tac []
  >- metis_tac []
  >- metis_tac [local_occDeep_open]
QED

(* Lean: ConLeche.posD_nfFree  Verify_Inductives_NfMemberFree.lean:861 *)
Theorem CL_posD_nfFree:
  !(mode:CL_CheckMode) (env:CL_Env) (ctx:CL_NestCtx) (FF:num).
    CL_WhnfNamesFree env ctx.names ==>
    (!(j:CL_PosJ) (ts:CL_PosTree list).
       CL_PosD (CL_fueledOps mode FF) env ctx j ts ==> CL_PosJ_NfFree ctx.names j)
Proof
  rpt gen_tac >> disch_tac >>
  mp_tac (Q.SPECL [`CL_fueledOps mode FF`, `env`, `ctx`] local_posD_free) >>
  simp [CL_fueledOps_def] >> metis_tac [CL_whnf_occDeep]
QED

(* Lean: ConLeche.closeTelescope_occDeep  Verify_Inductives_NfMemberFree.lean:898 *)
Theorem CL_closeTelescope_occDeep:
  !(names:CL_Name list) (nds:CL_Expr list) (i:num) (body:CL_Expr).
    (!(p:CL_Expr). MEM p nds ==> ~CL_Expr_occDeep names p) ==>
    ~CL_Expr_occDeep names body ==>
    ~CL_Expr_occDeep names (CL_closeTelescope nds i body)
Proof
  gen_tac >> Induct >> simp [CL_closeTelescope_def, CL_Expr_occDeep_def] >>
  metis_tac [CL_Expr_occDeep_abstract1]
QED

(* Lean: ConLeche.memberCtorD_occDeep  Verify_Inductives_NfMemberFree.lean:909 *)
Theorem CL_memberCtorD_occDeep:
  !(mode:CL_CheckMode) (env:CL_Env) (ctx:CL_NestCtx) (FF:num) (nF:num) (crest:CL_Expr) (ks:CL_NestFieldKind list) (tyN:CL_Expr) (ts:CL_PosTree list).
    CL_WhnfNamesFree env ctx.names ==>
    CL_MemberCtorD (CL_fueledOps mode FF) env ctx nF crest ks tyN ts ==>
    ~CL_Expr_occDeep ctx.names crest ==>
    ~CL_Expr_occDeep ctx.names tyN
Proof
  rw [CL_MemberCtorD_def] >>
  `CL_PosJ_NfFree ctx.names (CL_PosJ_tele [] (CL_NestCtx_hiAt ctx 0) nF 0 crest ks nds cur)` by
    metis_tac [CL_posD_nfFree] >>
  fs [CL_PosJ_NfFree_def] >> metis_tac [CL_closeTelescope_occDeep]
QED

(* Lean: ConLeche.memberCtorD_nestOcc_zero  Verify_Inductives_NfMemberFree.lean:921 *)
Theorem CL_memberCtorD_nestOcc_zero:
  !(mode:CL_CheckMode) (env:CL_Env) (ctx:CL_NestCtx) (FF:num) (nF:num) (crest:CL_Expr) (ks:CL_NestFieldKind list) (tyN:CL_Expr) (ts:CL_PosTree list).
    CL_WhnfNamesFree env ctx.names ==>
    CL_MemberCtorD (CL_fueledOps mode FF) env ctx nF crest ks tyN ts ==>
    ~CL_Expr_occDeep ctx.names crest ==>
    ~CL_Expr_nestOcc ctx.names 0 0 tyN
Proof
  metis_tac [CL_memberCtorD_occDeep, CL_Expr_nestOcc_zero_of_occDeep]
QED

(* Lean: ConLeche.Expr.annOcc  Verify_Inductives_NfMemberFree.lean:939 *)
Definition CL_Expr_annOcc_def:
  ((CL_Expr_annOcc : CL_Name list -> CL_Expr -> bool) (names:CL_Name list) (CL_Expr_fvar _ ty) <=>
     CL_Expr_occDeep names ty) /\
  ((CL_Expr_annOcc : CL_Name list -> CL_Expr -> bool) (names:CL_Name list) (CL_Expr_app f a) <=>
     CL_Expr_annOcc names f \/ CL_Expr_annOcc names a) /\
  ((CL_Expr_annOcc : CL_Name list -> CL_Expr -> bool) (names:CL_Name list) (CL_Expr_lam ty body) <=>
     CL_Expr_annOcc names ty \/ CL_Expr_annOcc names body) /\
  ((CL_Expr_annOcc : CL_Name list -> CL_Expr -> bool) (names:CL_Name list) (CL_Expr_forallE ty body) <=>
     CL_Expr_annOcc names ty \/ CL_Expr_annOcc names body) /\
  ((CL_Expr_annOcc : CL_Name list -> CL_Expr -> bool) (names:CL_Name list) (CL_Expr_letE ty vall body) <=>
     (CL_Expr_annOcc names ty \/ CL_Expr_annOcc names vall) \/ CL_Expr_annOcc names body) /\
  ((CL_Expr_annOcc : CL_Name list -> CL_Expr -> bool) (names:CL_Name list) (CL_Expr_proj _ _ sub) <=>
     CL_Expr_annOcc names sub) /\
  ((CL_Expr_annOcc : CL_Name list -> CL_Expr -> bool) (names:CL_Name list) _ <=> F)
End

(* Lean: ConLeche.Expr.occDeep_of_nestOcc_annOcc  Verify_Inductives_NfMemberFree.lean:949 *)
Theorem CL_Expr_occDeep_of_nestOcc_annOcc:
  !(names:CL_Name list) (e:CL_Expr).
    ~CL_Expr_nestOcc names 0 0 e ==> ~CL_Expr_annOcc names e ==> ~CL_Expr_occDeep names e
Proof
  gen_tac >> Induct >>
  simp [CL_Expr_nestOcc_def, CL_Expr_annOcc_def, CL_Expr_occDeep_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Expr.annOcc_of_hasFvar  Verify_Inductives_NfMemberFree.lean:978 *)
Theorem CL_Expr_annOcc_of_hasFvar:
  !(names:CL_Name list) (e:CL_Expr). ~CL_Expr_hasFvar e ==> ~CL_Expr_annOcc names e
Proof
  gen_tac >> Induct >> simp [CL_Expr_hasFvar_def, CL_Expr_annOcc_def] >> metis_tac []
QED

(* Lean: ConLeche.Expr.annOcc_instantiate1  Verify_Inductives_NfMemberFree.lean:998 *)
Theorem CL_Expr_annOcc_instantiate1:
  !(names:CL_Name list) (v:CL_Expr).
    ~CL_Expr_annOcc names v ==>
    (!(e:CL_Expr) (k:num). ~CL_Expr_annOcc names e ==> ~CL_Expr_annOcc names (CL_Expr_instantiate1 e v k))
Proof
  rpt gen_tac >> disch_tac >> Induct >>
  simp [CL_Expr_instantiate1_def, CL_Expr_annOcc_def]
  >- (rpt gen_tac >> rpt IF_CASES_TAC >> fs [CL_Expr_annOcc_def]) >>
  metis_tac []
QED

(* Lean: ConLeche.annOcc_instPisWith  Verify_Inductives_NfMemberFree.lean:1025 *)
Theorem CL_annOcc_instPisWith:
  !(names:CL_Name list) (args:CL_Expr list) (e:CL_Expr) (r:CL_Expr).
    (!(a:CL_Expr). MEM a args ==> ~CL_Expr_annOcc names a) ==>
    ~CL_Expr_annOcc names e ==>
    CL_instPisWith args e = SOME r ==>
    ~CL_Expr_annOcc names r
Proof
  gen_tac >> Induct
  >- (simp [CL_instPisWith_def] >> metis_tac []) >>
  rpt gen_tac >> Cases_on `e` >>
  simp [CL_instPisWith_def, CL_Expr_annOcc_def] >>
  metis_tac [CL_Expr_annOcc_instantiate1]
QED

(* Lean: ConLeche.Expr.annOcc_replaceApps  Verify_Inductives_NfMemberFree.lean:1042 *)
Theorem CL_Expr_annOcc_replaceApps:
  !(names:CL_Name list) (f:CL_Name -> CL_Level list -> CL_Expr option) (b:num) (n:num).
    (!(c:CL_Name) (us:CL_Level list) (x:CL_Expr). f c us = SOME x ==> ~CL_Expr_annOcc names x) ==>
    (!(e:CL_Expr). ~CL_Expr_annOcc names e ==> ~CL_Expr_annOcc names (CL_Expr_replaceApps f b n e))
Proof
  rpt gen_tac >> disch_tac >>
  `!e x. CL_Expr_appHoleQ f b n e = SOME x ==> ~CL_Expr_annOcc names x` by
    (rpt gen_tac >> Cases_on `CL_Expr_phAppQ b e n` >> simp [CL_Expr_appHoleQ_def] >> metis_tac []) >>
  Induct >> simp [CL_Expr_replaceApps_def, CL_Expr_annOcc_def, CL_Option_getD_def] >>
  rpt gen_tac >> TRY CASE_TAC >> fs [CL_Expr_annOcc_def] >> metis_tac []
QED

(* Lean: ConLeche.nestCanonCrest_annOcc  Verify_Inductives_NfMemberFree.lean:1081 *)
Theorem CL_nestCanonCrest_annOcc:
  !(names:CL_Name list) (us:CL_Level list) (n:num) (cty:CL_Expr) (A:CL_Expr).
    ~CL_Expr_hasFvar cty ==> CL_nestCanonCrest names us n cty = SOME A ==> ~CL_Expr_annOcc names A
Proof
  rw [CL_nestCanonCrest_def] >>
  Cases_on `CL_instPisWith (CL_nestPhs n) cty` >> gvs [] >>
  mp_tac (Q.SPECL [`names`, `CL_nestCanonSub names us n`, `0`, `n`]
                 CL_Expr_annOcc_replaceApps) >>
  impl_tac
  >- (rw [CL_nestCanonSub_def] >>
      gvs [AllCaseEqs(), OPTION_MAP_EQ_SOME, CL_Expr_annOcc_def, CL_Expr_occDeep_def]) >>
  disch_then irule >>
  `!a. MEM a (CL_nestPhs n) ==> ~CL_Expr_annOcc names a` by
    simp [CL_nestPhs_def, MEM_MAP, PULL_EXISTS, CL_Expr_annOcc_def, CL_Expr_occDeep_def] >>
  metis_tac [CL_annOcc_instPisWith, CL_Expr_annOcc_of_hasFvar]
QED
