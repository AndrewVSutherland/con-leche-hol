Theory CL3_Verify_Inductives_ClassGenScope_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Prelude CLT3_Kernel_Inductives_GenRec CLT_Kernel_Expr CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_ClassRead
  CLT_Kernel_Name CLT3_Kernel_Inductives_RecCheck CLT_Kernel_ExprOps CL_Kernel_ExprOps_1 CLT_Kernel_Env
  CL3_Kernel_Inductives_GenRec_1 CL3_Verify_Inductives_NestScope_1 CL3_Verify_Inductives_NestScope_2
  CL3_Kernel_Inductives_RecCheck_1 CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem minor_mem_scope[local]:
  !d vs depth. (!k v. oEL k vs = SOME v ==>
    ?ty. v = CL_Expr_fvar (d + k) ty /\ CL_ScB (d + k) ty) /\
  d + LENGTH vs <= depth ==>
  !v. MEM v vs ==> CL_ScB depth v
Proof
  rpt gen_tac >> strip_tac >> simp [MEM_EL] >> rpt strip_tac >>
  first_x_assum (qspecl_then [`n`, `EL n vs`] mp_tac) >>
  simp [oEL_THM] >> strip_tac >> gvs [] >>
  irule CL_ScB_fvar >> simp []
QED

Theorem minor_oEL_map[local]:
  oEL k (MAP f vs) = SOME y <=> ?v. oEL k vs = SOME v /\ y = f v
Proof
  Cases_on `k < LENGTH vs` >> simp [oEL_THM, EL_MAP] >> metis_tac []
QED

Theorem minor_oEL_count[local]:
  k < n ==> oEL k (COUNT_LIST n) = SOME k
Proof
  simp [oEL_THM, EL_COUNT_LIST, LENGTH_COUNT_LIST]
QED

(* Lean: ConLeche.ClassGen.minorTy_scoped  Verify_Inductives_ClassGenScope.lean:379 *)
Theorem CL_ClassGen_minorTy_scoped:
  !(g:CL_ClassGen).
    CL_ClassGenScoped g ==>
    (!(s:num) (c:num) (CC:CL_Name) (ihs0:(num # num) list).
       oEL s g.slots = SOME (CL_ClassSlot_minor c CC ihs0) ==>
       (!(x:CL_ClassCtor).
          MEM x (CL_List_getD g.ctors c []) ==>
          x.cv.name = CC ==>
          (!(TT:CL_Expr). CL_ClassGen_minorTy g c x (g.nP + s) = SOME TT ==> CL_ScB (g.nP + s) TT)))
Proof
  simp [CL_ClassGenScoped_def] >> rpt strip_tac >>
  `?sc. sc < s /\
     CL_ClassRead_motiveSlot (<|slots := g.slots; recCls := []|> : CL_ClassRead) c = SOME sc`
    by metis_tac [] >>
  `!t tele. MEM (CL_ClassField_recursive t tele) x.kinds ==>
     ?st. st < s /\
       CL_ClassRead_motiveSlot (<|slots := g.slots; recCls := []|> : CL_ClassRead) t = SOME st`
    by metis_tac [] >>
  `CL_ScB (g.nP + s) x.tyD` by (irule CL_ScB_mono >> qexists_tac `g.nP` >> simp [] >> metis_tac []) >>
  fs [CL_ClassGen_minorTy_def] >>
  Cases_on `CL_openPisAtFvars x.nF x.tyD (g.nP + s)` >> fs [] >>
  rename1 `CL_openPisAtFvars _ _ _ = SOME opened` >> PairCases_on `opened` >> fs [] >>
  rename1 `CL_openPisAtFvars _ _ _ = SOME (fvs,res)` >>
  qpat_x_assum `CL_openPisAtFvars _ _ _ = SOME _`
    (fn th => assume_tac th >> mp_tac (MATCH_MP CL_ScB_openPis th)) >>
  impl_tac >- simp [] >> strip_tac >>
  Cases_on `CL_targetPiDomsWith fvs x.tyN` >> fs [] >>
  rename1 `CL_targetPiDomsWith _ _ = SOME ws` >>
  `CL_ScB (g.nP + s + x.nF) x.tyN`
    by (irule CL_ScB_mono >> qexists_tac `g.nP` >> simp [] >> metis_tac []) >>
  `!v. MEM v fvs ==> CL_ScB (g.nP + s + x.nF) v`
    by (match_mp_tac minor_mem_scope >> qexists_tac `g.nP + s` >> simp []) >>
  `!i. i < x.nF ==> CL_ScB (g.nP + s + x.nF) (CL_List_getD ws i CL_instInhabitedExpr)`
    by (qspecl_then [`g.nP + s + x.nF`, `fvs`, `x.tyN`, `ws`]
           mp_tac CL_ScB_targetPiDomsWith_getD >> simp []) >>
  (* The map builds one inductive hypothesis for each recursive field. *)
  qmatch_asmsub_abbrev_tac `CL_List_mapM_opt _ (COUNT_LIST (LENGTH recs))` >>
  qpat_x_assum `(case _ of NONE => _ | SOME _ => _) = SOME _` mp_tac >>
  BasicProvers.TOP_CASE_TAC >> simp [] >> disch_then (SUBST_ALL_TAC o SYM) >>
  rename1 `CL_List_mapM_opt _ _ = SOME ihs` >>
  `LENGTH ihs = LENGTH recs` by (drule CL_option_mapM_length >> simp [LENGTH_COUNT_LIST]) >>
  `!i. i < x.nF ==> ?ty.
     CL_List_getD fvs i CL_instInhabitedExpr = CL_Expr_fvar (g.nP + s + i) ty /\
     CL_ScB (g.nP + s + i) ty`
    by (rpt strip_tac >>
        `i < LENGTH fvs` by simp [] >>
        qpat_x_assum `!k v. oEL k fvs = SOME v ==> _`
          (qspecl_then [`i`, `EL i fvs`] mp_tac) >>
        simp [CL_List_getD_def, CL_Option_getD_def, oEL_THM]) >>
  `!l b. oEL l ihs = SOME b ==> CL_ScB (g.nP + s + x.nF + l) b`
    by (rpt strip_tac >>
        `l < LENGTH recs` by fs [oEL_EQ_EL] >>
        qpat_x_assum `CL_List_mapM_opt _ _ = SOME ihs`
          (fn th => mp_tac (MATCH_MP CL_option_mapM_getElemQ th)) >>
        disch_then (qspecl_then [`l`,`l`] mp_tac) >>
        simp [minor_oEL_count] >> strip_tac >>
        Cases_on `CL_List_getD recs l (0,(0,0))` >>
        rename1 `CL_List_getD recs l _ = (i,p)` >> PairCases_on `p` >>
        rename1 `CL_List_getD recs l _ = (i,t,tele)` >> fs [] >>
        `MEM (i,t,tele) recs` by metis_tac [CL_getD_mem_of_lt] >>
        `i < x.nF /\ CL_List_getD x.kinds i CL_ClassField_ordinary = CL_ClassField_recursive t tele`
          by (irule CL_ClassGen_recs_mem >> fs [Abbr`recs`]) >>
        `MEM (CL_ClassField_recursive t tele) x.kinds` by metis_tac [CL_ClassField_mem_of_getD] >>
        qpat_x_assum `!t tele. MEM (CL_ClassField_recursive t tele) x.kinds ==> _`
          (qspecl_then [`t`,`tele`] mp_tac) >> simp [] >> strip_tac >>
        rename1 `CL_ClassRead_motiveSlot _ t = SOME st` >>
        Cases_on `CL_ClassGen_ihParts g t tele (CL_List_getD ws i CL_instInhabitedExpr)
                     (g.nP + s + x.nF + l)` >> fs [] >>
        rename1 `CL_ClassGen_ihParts _ _ _ _ _ = SOME parts` >> PairCases_on `parts` >> fs [] >>
        rename1 `CL_ClassGen_ihParts _ _ _ _ _ = SOME (xs,idx)` >>
        `LENGTH xs = tele /\
         (!k v. oEL k xs = SOME v ==>
           ?ty. v = CL_Expr_fvar (g.nP + s + x.nF + l + k) ty /\
                CL_ScB (g.nP + s + x.nF + l + k) ty) /\
         (!a. MEM a idx ==> CL_ScB (g.nP + s + x.nF + l + tele) a)`
          by (qspecl_then [`g`, `t`, `tele`, `g.nP + s + x.nF`, `g.nP + s + x.nF + l`,
                           `CL_List_getD ws i CL_instInhabitedExpr`, `xs`, `idx`]
                mp_tac CL_ClassGen_ihParts_scoped >> simp []) >>
        qpat_x_assum `CL_closeTelescope _ _ _ = b` (SUBST_ALL_TAC o SYM) >> fs [] >>
        irule CL_ScB_of_closeTelescope >> conj_tac >~ [`CL_ScB _ (CL_Expr_mkAppN _ _)`]
        >- (simp [LENGTH_MAP] >>
            `CL_ClassGen_motVar g t = CL_Expr_fvar (g.nP + st) (CL_Expr_sort CL_Level_zero)`
              by metis_tac [CL_ClassGen_motVar_eq] >>
            simp [] >> irule CL_ScB_mkAppN >>
            conj_tac >~ [`!a. MEM a _ ==> CL_ScB _ a`]
            >- (simp [MEM_APPEND] >> rpt strip_tac >> fs [] >>
                irule CL_ScB_mkAppN >> conj_tac >~ [`!a. MEM a _ ==> CL_ScB _ a`]
                >- (match_mp_tac minor_mem_scope >> qexists_tac `g.nP + s + x.nF + l` >> simp []) >>
                qpat_x_assum `!i. i < x.nF ==> ?ty. _`
                  (qspec_then `i` mp_tac) >> simp [] >> strip_tac >>
                simp [] >> irule CL_ScB_fvar >> simp [] >> numLib.ARITH_TAC) >>
            irule CL_ScB_fvar >> simp [CL_ScB_sort] >> numLib.ARITH_TAC) >>
        simp [minor_oEL_map] >> rpt strip_tac >>
        qpat_x_assum `!k v. oEL k xs = SOME v ==> _`
          (qspecl_then [`k`,`v`] mp_tac) >> simp [] >> strip_tac >>
        metis_tac [CL_ScB_binder]) >>
  (* The minor body is under both the field and induction-hypothesis binders. *)
  irule CL_ScB_of_closeTelescope >> conj_tac >~ [`CL_ScB _ (CL_Expr_mkAppN _ _)`]
  >- (simp [LENGTH_APPEND] >>
      `CL_ClassGen_motVar g c = CL_Expr_fvar (g.nP + sc) (CL_Expr_sort CL_Level_zero)`
        by metis_tac [CL_ClassGen_motVar_eq] >>
      simp [] >> irule CL_ScB_mkAppN >> conj_tac >~ [`!a. MEM a _ ==> CL_ScB _ a`]
      >- (simp [MEM_APPEND] >> rpt strip_tac >> fs []
          >- (irule CL_ScB_mono >> qexists_tac `g.nP + s + x.nF` >>
              simp [] >> metis_tac [CL_ScB_getAppArgs, MEM_DROP_IMP]) >>
          irule CL_ScB_mkAppN >> simp [CL_ScB_const, MEM_APPEND] >>
          rpt strip_tac
          >- (irule CL_ScB_mono >> qexists_tac `g.nP` >> simp [] >> metis_tac []) >>
          `!v. MEM v fvs ==> CL_ScB (g.nP + s + (x.nF + LENGTH recs)) v`
            by (match_mp_tac minor_mem_scope >> qexists_tac `g.nP + s` >> simp []) >> fs []) >>
      irule CL_ScB_fvar >> simp [CL_ScB_sort] >> numLib.ARITH_TAC) >>
  rpt strip_tac >> Cases_on `k < LENGTH fvs`
  >- (`oEL k (MAP (CL_ClassGen_binder g) fvs) = SOME nd`
        by fs [oEL_EQ_EL, EL_APPEND_EQN] >>
      qpat_x_assum `oEL k (MAP (CL_ClassGen_binder g) fvs) = SOME nd` mp_tac >>
      simp [minor_oEL_map] >> strip_tac >>
      qpat_x_assum `!k v. oEL k fvs = SOME v ==> _`
        (qspecl_then [`k`,`v`] mp_tac) >> simp [] >> strip_tac >>
      metis_tac [CL_ScB_binder]) >>
  `oEL (k - LENGTH fvs) ihs = SOME nd`
    by (fs [oEL_EQ_EL, EL_APPEND_EQN] >> numLib.ARITH_TAC) >>
  `g.nP + s + x.nF + (k - LENGTH fvs) = g.nP + s + k`
    by (fs [] >> numLib.ARITH_TAC) >>
  qpat_x_assum `!l b. oEL l ihs = SOME b ==> _`
    (qspecl_then [`k - LENGTH fvs`,`nd`] mp_tac) >>
  simp []
QED
