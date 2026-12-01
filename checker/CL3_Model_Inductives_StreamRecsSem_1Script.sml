Theory CL3_Model_Inductives_StreamRecsSem_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Core CL_SetModel_Ops_2 CLT_SetModel_Ops CL_Semantics_Interp_1
  CL_Term_Subst_1 CLT_Term_Subst CL_Semantics_Kit_1 CLT_Model_Env_Laws CL_Semantics_Sat_1 CLT_Semantics_Sat
  CL_Model_OpenedCtx_1 CL_Semantics_WellDenoted_1 CLT_Semantics_WellDenoted CLT_Model_Currency
  CLT_SetTheory_Derive_TypeU CLT_SetTheory_Derive_Graphs CL_Model_Rules_RedSoundKit_2 CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Kernel_ExprOps CLT_Kernel_CoreDefs CL_Verify_Subst_1 CL3_Model_IndTele_1
  CL3_Verify_Inductives_DirectGen_1 CL3_Verify_Inductives_ClassGenSyntax_1 CL3_Verify_Subst_1 CL3_Verify_Subst_2 CL3_Verify_Subst_3
  CL3_Verify_Subst_4 CL3_Verify_Subst_5 CL3_Verify_Subst_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.TEqAt  Model_Inductives_StreamRecsSem.lean:66 *)
Definition CL_Model_TEqAt_def:
  ((CL_Model_TEqAt : 'V CL_SetTheory_ops -> num -> (num -> 'V) -> CL_Term_Term -> CL_Term_Term -> bool)
     (L:'V CL_SetTheory_ops)
     0
     (rho:num -> 'V)
     (TT:CL_Term_Term)
     (T':CL_Term_Term) <=>
     CL_Semantics_interp L rho TT = CL_Semantics_interp L rho T') /\
  ((CL_Model_TEqAt : 'V CL_SetTheory_ops -> num -> (num -> 'V) -> CL_Term_Term -> CL_Term_Term -> bool)
     (L:'V CL_SetTheory_ops)
     (SUC (k:num))
     (rho:num -> 'V)
     (TT:CL_Term_Term)
     (T':CL_Term_Term) <=>
     (?(A:CL_Term_Term) (B:CL_Term_Term) (A':CL_Term_Term) (B':CL_Term_Term).
        TT = CL_Term_Term_pi A B /\
        T' = CL_Term_Term_pi A' B' /\
        CL_Semantics_interp L rho A = CL_Semantics_interp L rho A' /\
        (!(x:'V).
           L.Mem x (CL_Semantics_interp L rho A) ==> CL_Model_TEqAt L k (CL_Semantics_cons x rho) B B')))
End

(* Lean: ConLeche.Model.TEqAt.interp_eq  Model_Inductives_StreamRecsSem.lean:76 *)
Theorem CL_Model_TEqAt_interp_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (rho:num -> 'V) (TT:CL_Term_Term) (T':CL_Term_Term).
       CL_Model_TEqAt L k rho TT T' ==> CL_Semantics_interp L rho TT = CL_Semantics_interp L rho T')
Proof
  gen_tac >> strip_tac >> Induct_on `k` >> simp [CL_Model_TEqAt_def] >>
  rpt strip_tac >> gvs [CL_Semantics_interp_pi] >>
  irule CL_SetModel_piV_congr >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.TEqAt.symm  Model_Inductives_StreamRecsSem.lean:86 *)
Theorem CL_Model_TEqAt_symm:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (rho:num -> 'V) (TT:CL_Term_Term) (T':CL_Term_Term).
       CL_Model_TEqAt L k rho TT T' ==> CL_Model_TEqAt L k rho T' TT)
Proof
  gen_tac >> strip_tac >> Induct_on `k` >> simp [CL_Model_TEqAt_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.TEqAt.inst  Model_Inductives_StreamRecsSem.lean:93 *)
Theorem CL_Model_TEqAt_inst:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (c:num) (rho:num -> 'V) (a:CL_Term_Term) (TT:CL_Term_Term) (T':CL_Term_Term).
       CL_Model_TEqAt L k (CL_Semantics_instE c (CL_Semantics_interp L (CL_Semantics_shiftE c 0 rho) a) rho)
         TT
         T' ==>
       CL_Model_TEqAt L k rho (CL_Term_Term_inst TT a c) (CL_Term_Term_inst T' a c))
Proof
  gen_tac >> strip_tac >> Induct_on `k`
  >- simp [CL_Model_TEqAt_def, CL_Semantics_interp_inst] >>
  simp [CL_Model_TEqAt_def, CL_Term_Term_inst_def] >>
  rpt strip_tac >> gvs [CL_Term_Term_inst_def, CL_Semantics_interp_inst] >>
  rpt strip_tac >> first_x_assum irule >>
  simp [CL_Semantics_shiftE_succ_cons, GSYM CL_Semantics_cons_instE]
QED

(* Lean: ConLeche.Model.TEqAt.fit  Model_Inductives_StreamRecsSem.lean:111 *)
Theorem CL_Model_TEqAt_fit:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (TT:CL_Term_Term) (xs:CL_Term_Term list) (rest:CL_Term_Term).
       CL_Model_TeleFitPA L rho TT xs rest ==>
       (!(k:num) (T':CL_Term_Term).
          CL_Model_TEqAt L k rho TT T' ==>
          LENGTH xs <= k ==>
          (?(rest':CL_Term_Term). CL_Model_TeleFitPA L rho T' xs rest')))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  ho_match_mp_tac CL_Model_TeleFitPA_ind >> conj_tac
  >- metis_tac [CL_Model_TeleFitPA_nil] >>
  rpt gen_tac >> strip_tac >> Cases_on `k` >>
  simp [CL_Model_TEqAt_def] >> rpt strip_tac >> gvs [] >>
  `CL_Model_TEqAt L n rho (CL_Term_Term_inst B a 0) (CL_Term_Term_inst B'' a 0)` by
    (irule CL_Model_TEqAt_inst >>
     simp [CL_Semantics_shiftE_zero_zero, CL_Semantics_instE_zero] >> metis_tac []) >>
  metis_tac [CL_Model_TeleFitPA_cons]
QED

Theorem stream_getD_append_single[local]:
  !xs a i z. i < LENGTH xs ==>
    CL_List_getD (xs ++ [a]) i z = CL_List_getD xs i z
Proof
  rpt strip_tac >>
  `i < LENGTH (xs ++ [a])` by (simp [] >> decide_tac) >>
  simp [CL_List_getD_def, oEL_THM, EL_APPEND_EQN]
QED

(* Lean: ConLeche.Model.tEqAt_of_tele  Model_Inductives_StreamRecsSem.lean:131 *)
Theorem CL_Model_tEqAt_of_tele:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (TT:CL_Term_Term) (Gamma:CL_Term_Term list) (R:CL_Term_Term).
       CL_Model_PiTeleAV k TT Gamma R ==>
       (!(T':CL_Term_Term) (Gamma':CL_Term_Term list) (R':CL_Term_Term).
          CL_Model_PiTeleAV k T' Gamma' R' ==>
          (!(Delta0:CL_Term_Term list).
             (!(i:num).
                i < k ==>
                (!(sigma:num -> 'V).
                   CL_Semantics_Sat L (DROP (k - i) Gamma' ++ Delta0) sigma ==>
                   CL_Semantics_interp L sigma (CL_List_getD Gamma (k - 1 - i) CL_Term_instInhabitedTerm) =
                     CL_Semantics_interp L sigma (CL_List_getD Gamma' (k - 1 - i) CL_Term_instInhabitedTerm))) ==>
             (!(sigma:num -> 'V).
                CL_Semantics_Sat L (Gamma' ++ Delta0) sigma ==>
                CL_Semantics_interp L sigma R = CL_Semantics_interp L sigma R') ==>
             (!(rho:num -> 'V). CL_Semantics_Sat L Delta0 rho ==> CL_Model_TEqAt L k rho TT T'))))
Proof
  gen_tac >> strip_tac >> ho_match_mp_tac CL_Model_PiTeleAV_strongind >>
  conj_tac
  >- (simp [CL_Model_TEqAt_def] >> simp [Once CL_Model_PiTeleAV_cases]) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  disch_then (strip_assume_tac o MATCH_MP CL_Model_PiTeleAV_succ_inv) >>
  gvs [] >> rpt strip_tac >>
  rename1 `CL_Model_TEqAt L (k + 1) rho (CL_Term_Term_pi A TT) (CL_Term_Term_pi A' B)` >>
  imp_res_tac CL_Model_PiTeleAV_length >>
  `CL_Semantics_interp L rho A = CL_Semantics_interp L rho A'` by
    (qpat_x_assum `!i:num. i < _ ==> _` (qspec_then `0` mp_tac) >>
     simp [DROP_APPEND, DROP_LENGTH_TOO_LONG, CL_List_getD_def,
           CL_Option_getD_def, oEL_THM, EL_APPEND_EQN, ADD1]) >>
  simp [GSYM ADD1, CL_Model_TEqAt_def] >> rpt strip_tac >>
  qpat_x_assum `CL_Model_PiTeleAV k B Gamma'' R'` (fn h =>
    qpat_x_assum `!T2 G2 R2. CL_Model_PiTeleAV k T2 G2 R2 ==> _`
      (qspecl_then [`B`, `Gamma''`, `R'`] (fn ih =>
        mp_tac (Q.SPEC `A' :: Delta0` (MATCH_MP ih h))))) >>
  PURE_REWRITE_TAC [APPEND_ASSOC, APPEND] >>
  impl_tac
  >- (rpt strip_tac >>
      `i + 1 < k + 1` by decide_tac >>
      `k - (i + 1) < k` by decide_tac >>
      `k + 1 - (i + 1) = k - i` by decide_tac >>
      `k - i <= k` by decide_tac >>
      qpat_x_assum `!i:num. i < _ ==> _` (qspec_then `i + 1` mp_tac) >>
      asm_simp_tac (srw_ss()) [DROP_APPEND1] >>
      PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >>
      disch_then (qspec_then `sigma` mp_tac) >>
      `CL_List_getD (Gamma ++ [A]) (k - (i + 1)) CL_Term_instInhabitedTerm =
       CL_List_getD Gamma (k - (i + 1)) CL_Term_instInhabitedTerm` by
         (irule stream_getD_append_single >> simp []) >>
      `CL_List_getD (Gamma'' ++ [A']) (k - (i + 1)) CL_Term_instInhabitedTerm =
       CL_List_getD Gamma'' (k - (i + 1)) CL_Term_instInhabitedTerm` by
         (irule stream_getD_append_single >> simp []) >>
      ASM_REWRITE_TAC []) >>
  impl_tac >- (PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >>
               qpat_x_assum `!sigma. CL_Semantics_Sat _ _ _ ==> _ = _` mp_tac >>
               PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >> simp []) >>
  disch_then (qspec_then `CL_Semantics_cons x rho` irule) >>
  irule CL_Semantics_Sat_cons >> fs []
QED

(* Lean: ConLeche.Model.piTeleAV_residue_ty  Model_Inductives_StreamRecsSem.lean:188 *)
Theorem CL_Model_piTeleAV_residue_ty:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(k:num) (TT:CL_Term_Term) (Gamma:CL_Term_Term list) (R:CL_Term_Term).
       CL_Model_PiTeleAV k TT Gamma R ==>
       (!(Delta0:CL_Term_Term list).
          (!(rho:num -> 'V). CL_Semantics_Sat L Delta0 rho ==> CL_Model_WellDenotedTy L rho TT) ==>
          (!(rho:num -> 'V). CL_Semantics_Sat L (Gamma ++ Delta0) rho ==> CL_Model_WellDenotedTy L rho R)))
Proof
  gen_tac >> strip_tac >> ho_match_mp_tac CL_Model_PiTeleAV_ind >>
  simp [] >> rpt gen_tac >> strip_tac >> rpt gen_tac >>
  disch_tac >> rpt strip_tac >>
  qpat_x_assum `!D. _ ==> !rho. _ ==> CL_Model_WellDenotedTy _ _ _`
    (qspec_then `A :: Delta0` mp_tac) >>
  impl_tac
  >- (gen_tac >> disch_tac >>
      drule_all CL_Model_Sat_cons_inv >> strip_tac >>
      qpat_x_assum `!sigma. CL_Semantics_Sat L Delta0 sigma ==> _`
        (qspec_then `(\j. rho' (j + 1))` mp_tac) >>
      simp [CL_Model_WellDenotedTy_def, CL_Semantics_WellDenoted_pi] >>
      strip_tac >>
      qpat_x_assum `!x. _ ==> CL_Semantics_WellDenoted _ _ _`
        (qspec_then `rho' 0` mp_tac) >>
      qpat_x_assum `!x. _ ==> CL_SetTheory_IsTy _ _`
        (qspec_then `rho' 0` mp_tac) >>
      simp [CL_Model_cons_eta]) >>
  disch_then irule >>
  qpat_x_assum `CL_Semantics_Sat L ((Gamma ++ [A]) ++ Delta0) rho` mp_tac >>
  PURE_REWRITE_TAC [GSYM APPEND_ASSOC, APPEND] >> simp []
QED

(* Lean: ConLeche.Model.interp_mkAppN_head_congr  Model_Inductives_StreamRecsSem.lean:211 *)
Theorem CL_Model_interp_mkAppN_head_congr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (ass:CL_Term_Term list) (f:CL_Term_Term) (f':CL_Term_Term).
       CL_Semantics_interp L rho f = CL_Semantics_interp L rho f' ==>
       CL_Semantics_interp L rho (CL_Term_Term_mkAppN f ass) =
         CL_Semantics_interp L rho (CL_Term_Term_mkAppN f' ass))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `ass` >>
  simp [CL_Term_Term_mkAppN_def] >> rpt strip_tac >>
  first_x_assum irule >> simp [CL_Semantics_interp_app]
QED

(* Lean: ConLeche.Model.wellDenoted_mkAppN_head_congr  Model_Inductives_StreamRecsSem.lean:220 *)
Theorem CL_Model_wellDenoted_mkAppN_head_congr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (ass:CL_Term_Term list) (f:CL_Term_Term) (f':CL_Term_Term).
       CL_Semantics_WellDenoted L rho f' ==>
       CL_Semantics_interp L rho f = CL_Semantics_interp L rho f' ==>
       CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN f ass) ==>
       CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN f' ass))
Proof
  rpt gen_tac >> strip_tac >> gen_tac >> Induct_on `ass` >>
  simp [CL_Term_Term_mkAppN_def] >> rpt strip_tac >>
  qpat_x_assum `!f f'. _`
    (qspecl_then [`CL_Term_Term_app f h`, `CL_Term_Term_app f' h`] mp_tac) >>
  simp [CL_Semantics_interp_app] >>
  impl_tac
  >- (drule_all CL_Model_Rules_mkAppN_head >>
      simp [CL_Semantics_WellDenoted_app]) >>
  simp []
QED

(* Lean: ConLeche.Model.endsInSort_of_piResult  Model_Inductives_StreamRecsSem.lean:239 *)
Theorem CL_Model_endsInSort_of_piResult:
  !(u:CL_Level) (e:CL_Expr). CL_Expr_piResult e = CL_Expr_sort u ==> (?(j:num). CL_EndsInSort j u e)
Proof
  gen_tac >> Induct_on `e` >> simp [CL_Expr_piResult_def] >>
  rpt strip_tac
  >- (qexists_tac `0` >> simp [CL_EndsInSort_def]) >>
  first_x_assum drule >> strip_tac >>
  qexists_tac `SUC j` >> simp [CL_EndsInSort_def]
QED

(* Lean: ConLeche.Model.openPis_dom_endsInSort  Model_Inductives_StreamRecsSem.lean:249 *)
Theorem CL_Model_openPis_dom_endsInSort:
  !(u:CL_Level) (j:num) (n:num) (e:CL_Expr) (d:num) (fvs:CL_Expr list) (oo:CL_Expr) (bs:CL_Expr list) (b:CL_Expr).
    CL_openPisAtFvars n e d = SOME (fvs, oo) ==>
    CL_Expr_stripPis n e = SOME (bs, b) ==>
    (!(p:num).
       p < n ==>
       CL_EndsInSort j u (CL_List_getD bs p CL_instInhabitedExpr) ==>
       (?(ty:CL_Expr). oEL p fvs = SOME (CL_Expr_fvar (d + p) ty) /\ CL_EndsInSort j u ty))
Proof
  gen_tac >> gen_tac >>
  Induct_on `n` >> simp [] >> Cases_on `e` >>
  simp [CL_openPisAtFvars_def, CL_Expr_stripPis_def,
        OPTION_MAP_EQ_SOME, EXISTS_PROD] >>
  rpt gen_tac >> simp [AllCaseEqs()] >> rpt strip_tac >> gvs [] >>
  rename1 `?ty. oEL p (CL_Expr_fvar d dom :: vs) = SOME (CL_Expr_fvar (d + p) ty) /\ CL_EndsInSort j u ty` >>
  rename1 `CL_Expr_stripPis n body = SOME (ds, b)` >>
  Cases_on `p`
  >- (qexists_tac `dom` >> fs [oEL_def, CL_List_getD_def, CL_Option_getD_def]) >>
  rename1 `?ty. oEL (SUC p) (CL_Expr_fvar d dom :: vs) = SOME (CL_Expr_fvar (d + SUC p) ty) /\ CL_EndsInSort j u ty` >>
  fs [oEL_def, CL_List_getD_def, CL_Option_getD_def, ADD1] >>
  `LENGTH ds = n` by metis_tac [CL_Expr_stripPis_length] >>
  `?x. oEL p ds = SOME x` by simp [oEL_THM] >>
  drule (Q.SPEC `CL_Expr_fvar d dom` CL_stripPis_instantiate1_full) >>
  disch_then (qspecl_then [`dom`, `d`, `0`] strip_assume_tac) >>
  `oEL p bs' = SOME (CL_Expr_instantiate1 x (CL_Expr_fvar d dom) p)` by (first_x_assum (qspecl_then [`p`, `x`] mp_tac) >> simp [ADD_CLAUSES]) >>
  `CL_EndsInSort j u (CL_Expr_instantiate1 x (CL_Expr_fvar d dom) p)` by
    (irule CL_EndsInSort_instantiate1' >> fs []) >>
  qpat_x_assum `!e d fvs oo bs b. _`
    (qspecl_then [`CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0`, `d + 1`,
                 `vs`, `oo`, `bs'`, `CL_Expr_instantiate1 b (CL_Expr_fvar d dom) n`] mp_tac) >>
  simp [CL_List_getD_def, CL_Option_getD_def] >>
  disch_then (qspec_then `p` mp_tac) >> simp [DECIDE ``!d p:num. d + 1 + p = d + (p + 1)``]
QED
