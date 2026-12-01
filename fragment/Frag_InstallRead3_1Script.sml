Theory Frag_InstallRead3_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_GenScope_1 Frag_GenScope_2 Frag_IndCommon_1
  Frag_IndCommon_2 Frag_IndCommon_3 Frag_IndSem_1 Frag_IndSem_2 Frag_IndSem_3 Frag_IndSem_4 Frag_IndSem_5
  Frag_IndSem_6 Frag_IndSem_7 Frag_IndSem_8 Frag_IndRec_1 Frag_Read_1 Frag_Read_2 Frag_Read_3 Frag_Read_4
  Frag_Read_5 Frag_Read_6 Frag_Read_7 Frag_InstallRead2_1 Frag_InstallRead2_2

(* Lean: Fragment.IndSpec.RecAgree  InstallRead3.lean:34 *)
Definition IndSpec_RecAgree_def:
  IndSpec_RecAgree phi1 phi2 SS <=>
    Level_eval phi1 (IndSpec_ell SS) = Level_eval phi2 (IndSpec_ell SS)
End

(* Lean: Fragment.IndSpec.RecAgree.q_holds  InstallRead3.lean:38 *)
Theorem IndSpec_RecAgree_q_holds:
  !SS phi1 phi2. IndSpec_RecAgree phi1 phi2 SS ==>
    IndSpec_qv SS phi1 = IndSpec_qv SS phi2
Proof
  simp[IndSpec_RecAgree_def, IndSpec_q_holds]
QED

(* Lean: Fragment.IndSpec.Reader.read₂  InstallRead3.lean:42 *)
Theorem IndSpec_Reader_read2:
  !L. IndLib L ==> !SS M phi env FF M1 M2 phi1 phi2.
    IndSpec_Reader L SS env M phi FF M1 phi1 ==>
    IndSpec_Reader L SS env M phi FF M2 phi2 ==>
    !k e. Expr_Scoped env SS.toIndBase.lparams k e ==>
    !vs ps rho1 rho2. k <= LENGTH vs + LENGTH ps ==>
      interp L M1 phi1 (consList vs (consList ps rho1)) e =
      interp L M2 phi2 (consList vs (consList ps rho2)) e
Proof
  metis_tac[IndSpec_Reader_read]
QED

(* Lean: Fragment.IndSpec.Reader.agree_params₂  InstallRead3.lean:50 *)
Theorem IndSpec_Reader_agree_params2:
  !L. IndLib L ==> !SS M phi env FF. IndSpec_Scoped SS env ==>
    !M1 M2 phi1 phi2.
      IndSpec_Reader L SS env M phi FF M1 phi1 ==>
      IndSpec_Reader L SS env M phi FF M2 phi2 ==>
      !rho1 rho2. CtxAgree L M1 M2 phi1 phi2 rho1 rho2 SS.toIndBase.params
Proof
  rpt strip_tac >> rw[CtxAgree_def] >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `LENGTH vs = LENGTH (DROP (i + 1) SS.toIndBase.params)` by metis_tac[FitsVals_length] >>
  `Expr_Scoped env SS.toIndBase.lparams (IndSpec_nP SS - 1 - i) AA` by
    fs[IndSpec_Scoped_def] >>
  `IndSpec_nP SS - 1 - i <= LENGTH vs + LENGTH ([]:'V list)` by
    (fs[IndSpec_nP_def, LENGTH_DROP] >> decide_tac) >>
  mp_tac (Q.SPEC `L` IndSpec_Reader_read2) >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (mp_tac o Q.SPECL [`SS`,`M`,`phi`,`env`,`FF`,`M1`,`M2`,`phi1`,`phi2`]) >>
  impl_tac >- first_assum ACCEPT_TAC >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (mp_tac o Q.SPECL [`IndSpec_nP SS - 1 - i`,`AA`]) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (mp_tac o Q.SPECL [`vs`,`[]`,`rho1`,`rho2`]) >>
  fs[consList_nil, LENGTH_DROP, IndSpec_nP_def] >> decide_tac
QED

(* Lean: Fragment.Expr.liftCtx_drop  InstallRead3.lean:61 *)
Theorem Expr_liftCtx_drop:
  !f G n. DROP n (Expr_liftCtx f G) = Expr_liftCtx f (DROP n G)
Proof
  gen_tac >> Induct >> simp[Expr_liftCtx_def] >>
  Cases_on `n` >> simp[Expr_liftCtx_def]
QED

(* Lean: Fragment.IndSpec.Reader.agree_fieldCtxAt  InstallRead3.lean:69 *)
Theorem IndSpec_Reader_agree_fieldCtxAt:
  !L. IndLib L ==> !SS M phi env FF. IndSpec_Scoped SS env ==>
    !M1 M2 phi1 phi2.
      IndSpec_Reader L SS env M phi FF M1 phi1 ==>
      IndSpec_Reader L SS env M phi FF M2 phi2 ==>
      !c. MEM c SS.toIndBase.ctors ==>
      !oo os1 os2 ps rho1 rho2.
        LENGTH os1 = oo ==> LENGTH os2 = oo ==> LENGTH ps = IndSpec_nP SS ==>
        FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
        CtxWD L M2 phi2 (consList ps rho2) (IndSpec_fieldCtx SS c.fields) ==>
        IndSpec_NestFit L SS M phi ==>
        CtxAgree L M1 M2 phi1 phi2
          (consList os1 (consList ps rho1)) (consList os2 (consList ps rho2))
          (IndSpec_fieldCtxAt SS c oo)
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `!i f. oEL i c.fields = SOME f ==> IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - i) f` by
    (fs[IndSpec_Scoped_def] >> metis_tac[]) >>
  `CtxAgree L M1 M2 phi1 phi2 (consList ps rho1) (consList ps rho2) (IndSpec_fieldCtx SS c.fields)` by
    (irule IndSpec_Reader_agree_fieldCtx >> metis_tac[]) >>
  PURE_REWRITE_TAC [CtxAgree_def, IndSpec_fieldCtxAt_def, Expr_liftCtx_getElemQ,
    IndSpec_length_fieldCtx, OPTION_MAP_EQ_SOME] >> rpt strip_tac >>
  qpat_x_assum `AA = _` SUBST_ALL_TAC >>
  rename1 `oEL i (IndSpec_fieldCtx SS c.fields) = SOME z` >>
  `LENGTH vs = LENGTH (DROP (i + 1) (Expr_liftCtx (\k A. Expr_liftN oo A k) (IndSpec_fieldCtx SS c.fields)))` by
    metis_tac[FitsVals_length] >>
  `LENGTH vs = LENGTH c.fields - 1 - i` by
    (fs[Expr_length_liftCtx, IndSpec_length_fieldCtx, LENGTH_DROP] >> decide_tac) >>
  `FitsVals L M1 phi1 (consList ps rho1) (DROP (i + 1) (IndSpec_fieldCtx SS c.fields)) vs` by
    (qpat_x_assum `FitsVals L M1 phi1 (consList os1 _) _ vs`
       (mp_tac o PURE_REWRITE_RULE[Expr_liftCtx_drop]) >>
     drule_then (qspecl_then [`M1`,`phi1`,`oo`,`os1`,`ps`,`rho1`,
       `DROP (i + 1) (IndSpec_fieldCtx SS c.fields)`,`vs`] mp_tac) FitsVals_liftCtx_liftN >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  `interp L M1 phi1 (consList vs (consList ps rho1)) z = interp L M2 phi2 (consList vs (consList ps rho2)) z` by
    (fs[CtxAgree_def] >> metis_tac[]) >>
  qpat_x_assum `LENGTH vs = LENGTH c.fields - 1 - i` (ONCE_REWRITE_TAC o single o SYM) >>
  drule_then (fn th =>
    qspecl_then [`M1`,`phi1`,`oo`,`os1`,`ps`,`vs`,`rho1`,`z`] mp_tac th >>
    qspecl_then [`M2`,`phi2`,`oo`,`os2`,`ps`,`vs`,`rho2`,`z`] mp_tac th) interp_liftCtx_liftN_entry >>
  asm_rewrite_tac[] >> metis_tac[]
QED

Triviality install_ctx_single:
  IndLib L ==> interp L M1 phi1 rho1 A = interp L M2 phi2 rho2 A ==>
    CtxAgree L M1 M2 phi1 phi2 rho1 rho2 [A]
Proof
  strip_tac >> disch_tac >> irule CtxAgree_of_cons >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  simp[CtxAgree_def, oEL_def] >> rpt strip_tac >>
  `LENGTH vs = 0` by metis_tac[FitsVals_length, LENGTH] >>
  fs[consList_nil]
QED

Triviality install_fits_single:
  IndLib L ==> FitsVals L M phi rho [A] vs ==> ?v. vs = [v]
Proof
  strip_tac >> strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `LENGTH vs = LENGTH [A]` by metis_tac[FitsVals_length] >>
  Cases_on `vs` >> fs[] >> Cases_on `t` >> fs[]
QED

(* Lean: Fragment.IndSpec.Reader.agree_ihCtxAux  InstallRead3.lean:93 *)
Theorem IndSpec_Reader_agree_ihCtxAux:
  !L. IndLib L ==> !SS M phi env FF. IndSpec_Scoped SS env ==> SS.nest = NONE ==>
    !M1 M2 phi1 phi2.
      IndSpec_Reader L SS env M phi FF M1 phi1 ==>
      IndSpec_Reader L SS env M phi FF M2 phi2 ==>
      IndSpec_RecAgree phi1 phi2 SS ==>
      !c. MEM c SS.toIndBase.ctors ==>
      !oo fs os ps rho1 rho2.
        LENGTH fs = LENGTH c.fields ==> LENGTH os = oo ==> 0 < oo ==> LENGTH ps = IndSpec_nP SS ==>
        !lfs. (!kf. MEM kf lfs ==> MEM kf (CtorSpec_recFields c)) ==>
        !l ihsE. LENGTH ihsE = l ==>
          CtxAgree L M1 M2 phi1 phi2
            (consList ihsE (consList fs (consList os (consList ps rho1))))
            (consList ihsE (consList fs (consList os (consList ps rho2))))
            (IndSpec_ihCtxAux (LENGTH c.fields) oo lfs l)
Proof
  rpt strip_tac >>
  qpat_x_assum `LENGTH ihsE = l` mp_tac >> map_every qid_spec_tac [`ihsE`,`l`] >>
  qpat_x_assum `!kf. MEM kf lfs ==> MEM kf (CtorSpec_recFields c)` mp_tac >>
  qid_spec_tac `lfs` >> Induct >- simp[IndSpec_ihCtxAux_def, CtxAgree_def, oEL_def] >>
  PURE_REWRITE_TAC[IndSpec_ihCtxAux_def] >> rpt strip_tac >>
  irule CtxAgree_append >> asm_rewrite_tac[] >> reverse conj_tac
  >- (irule install_ctx_single >> asm_rewrite_tac[] >>
      `MEM h (CtorSpec_recFields c)` by metis_tac[MEM] >>
      metis_tac[IndSpec_Reader_read_ihTy]) >>
  rpt strip_tac >> drule_all install_fits_single >> strip_tac >>
  qpat_x_assum `ws = _` SUBST_ALL_TAC >>
  qpat_x_assum `(!kf. MEM kf lfs ==> _) ==> _` mp_tac >>
  impl_tac >- metis_tac[MEM] >>
  disch_then (qspecl_then [`l + 1`, `v::ihsE`] mp_tac) >>
  fs[consList_def, ADD1]
QED

(* Lean: Fragment.IndSpec.Reader₂.agree_minorTy  InstallRead3.lean:132 *)
Theorem IndSpec_Reader2_agree_minorTy:
  !L. IndLib L ==> !SS M phi env. IndSpec_Scoped SS env ==>
    !M1 M2 phi1 phi2.
      IndSpec_Reader2 L env SS M phi M1 phi1 ==>
      IndSpec_Reader2 L env SS M phi M2 phi2 ==>
      IndSpec_RecAgree phi1 phi2 SS ==> SS.nest = NONE ==> Env_findQ env SS.toIndBase.name = NONE ==>
      !j c. oEL j SS.toIndBase.ctors = SOME c ==>
      !minsE m ps rho1 rho2. LENGTH minsE = j ==> LENGTH ps = IndSpec_nP SS ==>
        FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
        CtxWD L M2 phi2 (consList ps rho2) (IndSpec_fieldCtx SS c.fields) ==>
        interp L M1 phi1 (consList minsE (cons m (consList ps rho1))) (IndSpec_minorTy SS c j) =
        interp L M2 phi2 (consList minsE (cons m (consList ps rho2))) (IndSpec_minorTy SS c j)
Proof
  rpt strip_tac >>
  `SetLib L` by fs[IndLib_def, UnivLib_def] >>
  `MEM c SS.toIndBase.ctors` by metis_tac[oEL_EQ_EL, MEM_EL] >>
  `!i f. oEL i c.fields = SOME f ==> IndSpec_fieldScoped SS env (LENGTH c.fields - 1 - i) f` by
    (fs[IndSpec_Scoped_def] >> metis_tac[]) >>
  `IndSpec_NestFit L SS M phi` by metis_tac[IndSpec_NestFit_of_plain] >>
  `IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M1 phi1 /\
   IndSpec_Reader L SS env M phi (IndSpec_Fam L SS M) M2 phi2` by fs[IndSpec_Reader2_def] >>
  `LENGTH (minsE ++ [m]) = j + 1` by fs[ADD1] >>
  `CtxAgree L M1 M2 phi1 phi2 (consList (minsE ++ [m]) (consList ps rho1))
    (consList (minsE ++ [m]) (consList ps rho2)) (IndSpec_fieldCtxAt SS c (j + 1))` by
    (irule IndSpec_Reader_agree_fieldCtxAt >> metis_tac[]) >>
  `!fs. FitsVals L M1 phi1 (consList (minsE ++ [m]) (consList ps rho1)) (IndSpec_fieldCtxAt SS c (j + 1)) fs ==>
    LENGTH fs = LENGTH c.fields /\
    IndSpec_FitsFields L SS M (MAP phi SS.toIndBase.lparams) (IndSpec_Fam L SS M (MAP phi SS.toIndBase.lparams) ps) ps c.fields fs /\
    (!k f. oEL (LENGTH c.fields - 1 - k) c.fields = SOME f ==> k < LENGTH c.fields ==>
      IndSpec_IdxFitAt L SS M phi ps (IndSpec_earlier fs k) f)` by
    (gen_tac >> disch_tac >>
     `FitsVals L M2 phi2 (consList (minsE ++ [m]) (consList ps rho2)) (IndSpec_fieldCtxAt SS c (j + 1)) fs` by
       metis_tac[FitsVals_congr2] >>
     `FitsVals L M2 phi2 (consList ps rho2) (IndSpec_fieldCtx SS c.fields) fs` by
       (qpat_x_assum `FitsVals L M2 phi2 _ _ fs`
          (mp_tac o PURE_REWRITE_RULE[IndSpec_fieldCtxAt_def]) >>
        drule_then (qspecl_then [`M2`,`phi2`,`j+1`,`minsE ++ [m]`,`ps`,`rho2`,
          `IndSpec_fieldCtx SS c.fields`,`fs`] mp_tac) FitsVals_liftCtx_liftN >>
        asm_rewrite_tac[] >> metis_tac[]) >>
     mp_tac (Q.INST [`L` |-> `L`, `SS` |-> `SS`, `env` |-> `env`, `M` |-> `M`,
         `phi` |-> `phi`, `FF` |-> `IndSpec_Fam L SS M`, `M'` |-> `M2`, `phi'` |-> `phi2`,
         `fields` |-> `c.fields`, `ps` |-> `ps`, `rho` |-> `rho2`, `vs` |-> `fs`]
         (SPEC_ALL IndSpec_Reader_fits_fieldCtx)) >>
     asm_rewrite_tac[] >> metis_tac[IndSpec_FitsFields_length]) >>
  `!r. consList minsE (cons m (consList ps r)) = consList (minsE ++ [m]) (consList ps r)` by
    simp[consList_append, consList_def] >>
  drule_then (fn th => asm_simp_tac (srw_ss()) [IndSpec_minorTy_def, LET_THM, th]) interp_mkPis >>
  irule piCtx_congr2 >> asm_rewrite_tac[] >> reverse conj_tac
  >- (irule CtxAgree_append >> asm_rewrite_tac[] >> rpt strip_tac >>
      `LENGTH ws = LENGTH c.fields` by metis_tac[] >>
      simp[IndSpec_ihCtx_eq] >>
      qspecl_then [`L`] mp_tac IndSpec_Reader_agree_ihCtxAux >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qspecl_then [`SS`,`M`,`phi`,`env`,`IndSpec_Fam L SS M`] mp_tac) >>
      asm_rewrite_tac[] >>
      disch_then (qspecl_then [`M1`,`M2`,`phi1`,`phi2`] mp_tac) >>
      asm_rewrite_tac[] >> disch_then (qspec_then `c` mp_tac) >> asm_rewrite_tac[] >>
      disch_then (qspecl_then [`j+1`,`ws`,`minsE ++ [m]`,`ps`,`rho1`,`rho2`] mp_tac) >>
      asm_rewrite_tac[] >> simp[] >>
      disch_then (qspec_then `CtorSpec_recFields c` mp_tac) >> simp[] >>
      disch_then (qspec_then `[]` mp_tac) >> simp[consList_nil])
  >- (rpt strip_tac >>
      `LENGTH vs = LENGTH (IndSpec_ihCtx c j ++ IndSpec_fieldCtxAt SS c (j + 1))` by metis_tac[FitsVals_length] >>
      qpat_x_assum `LENGTH vs = _` (strip_assume_tac o REWRITE_RULE[LENGTH_APPEND, LENGTH_EQ_NUM]) >>
      qpat_x_assum `vs = _` SUBST_ALL_TAC >>
      rename1 `LENGTH ihsR = LENGTH (IndSpec_ihCtx c j)` >>
      rename1 `LENGTH fs = LENGTH (IndSpec_fieldCtxAt SS c (j + 1))` >>
      `FitsVals L M1 phi1 (consList (minsE ++ [m]) (consList ps rho1)) (IndSpec_fieldCtxAt SS c (j + 1)) fs` by
        metis_tac[FitsVals_append] >>
      `LENGTH ihsR = LENGTH (CtorSpec_recFields c)` by fs[IndSpec_ihCtx_eq, IndSpec_length_ihCtxAux] >>
      qpat_x_assum `!fs. FitsVals _ _ _ _ _ fs ==> _` (qspec_then `fs` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
      simp[consList_append] >>
      let fun read mf pf r = Q.INST [`L` |-> `L`, `SS` |-> `SS`, `env` |-> `env`,
          `M` |-> `M`, `phi` |-> `phi`, `M'` |-> mf, `phi'` |-> pf, `rho` |-> r,
          `j` |-> `j`, `c` |-> `c`, `nIh` |-> `LENGTH (CtorSpec_recFields c)`,
          `ihsE` |-> `ihsR`, `fs` |-> `fs`, `os` |-> `minsE ++ [m]`, `ps` |-> `ps`]
          (SPEC_ALL IndSpec_Reader2_read_concl_minor)
      in mp_tac (read `M1` `phi1` `rho1`) >> mp_tac (read `M2` `phi2` `rho2`) end >>
      asm_simp_tac (srw_ss()) [consList_append, AC ADD_ASSOC ADD_COMM] >> metis_tac[])
QED

(* Lean: Fragment.IndSpec.Reader₂.agree_minorsFrom  InstallRead3.lean:185 *)
Theorem IndSpec_Reader2_agree_minorsFrom:
  !L. IndLib L ==> !SS M phi env. IndSpec_Scoped SS env ==>
    !M1 M2 phi1 phi2.
      IndSpec_Reader2 L env SS M phi M1 phi1 ==>
      IndSpec_Reader2 L env SS M phi M2 phi2 ==>
      IndSpec_RecAgree phi1 phi2 SS ==> SS.nest = NONE ==> Env_findQ env SS.toIndBase.name = NONE ==>
      !m ps rho1 rho2. LENGTH ps = IndSpec_nP SS ==>
        FitsVals L M (IndSpec_psi SS (MAP phi SS.toIndBase.lparams)) (base L) SS.toIndBase.params ps ==>
        (!c. MEM c SS.toIndBase.ctors ==> CtxWD L M2 phi2 (consList ps rho2) (IndSpec_fieldCtx SS c.fields)) ==>
        !cs j. (!i c. oEL i cs = SOME c ==> oEL (j + i) SS.toIndBase.ctors = SOME c) ==>
        !minsE. LENGTH minsE = j ==>
          CtxAgree L M1 M2 phi1 phi2
            (consList minsE (cons m (consList ps rho1))) (consList minsE (cons m (consList ps rho2)))
            (IndSpec_minorsFrom SS cs j)
Proof
  rpt strip_tac >>
  qpat_x_assum `LENGTH minsE = j` mp_tac >> qid_spec_tac `minsE` >>
  qpat_x_assum `!i c. oEL i cs = SOME c ==> oEL (j + i) SS.toIndBase.ctors = SOME c` mp_tac >>
  qid_spec_tac `j` >> qid_spec_tac `cs` >> Induct >- simp[IndSpec_minorsFrom_def, CtxAgree_def, oEL_def] >>
  simp[IndSpec_minorsFrom_def] >>
  rpt strip_tac >>
  `oEL j SS.toIndBase.ctors = SOME h` by
    (qpat_x_assum `!i c. oEL i (h::cs) = SOME c ==> _` (qspecl_then [`0`,`h`] mp_tac) >> simp[oEL_def]) >>
  `MEM h SS.toIndBase.ctors` by metis_tac[oEL_EQ_EL, MEM_EL] >>
  irule CtxAgree_append >> asm_rewrite_tac[] >> reverse conj_tac
  >- (irule install_ctx_single >> asm_rewrite_tac[] >>
      irule IndSpec_Reader2_agree_minorTy >> metis_tac[]) >>
  rpt strip_tac >> drule_all install_fits_single >> strip_tac >>
  qpat_x_assum `ws = _` SUBST_ALL_TAC >> simp[consList_def] >>
  qpat_x_assum `!k. (!i c. oEL i cs = SOME c ==> _) ==> _` (qspec_then `j + 1` mp_tac) >>
  impl_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!i c. oEL i (h::cs) = SOME c ==> _` (qspecl_then [`SUC i`,`c`] mp_tac) >>
      simp[oEL_def, ADD1, AC ADD_ASSOC ADD_COMM]) >>
  disch_then (qspec_then `v::minsE` mp_tac) >> fs[consList_def, ADD1]
QED
