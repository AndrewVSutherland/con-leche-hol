Theory CL3_Model_Inductives_GenRuleSyn_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT3_Prelude CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_GenRec CLT_Kernel_Name
  CLT_Kernel_ExprOps CLT3_Kernel_ExprOps CL_Kernel_ExprOps_1 CLT_Kernel_Env CL_Verify_Subst_1 CLT_Verify_Shift
  CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4 CL3_Kernel_Inductives_GenRec_1
  CL3_Model_Inductives_NestPosOut_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_Inductives_ClassGenMinorSyn_1
  CL3_Model_Inductives_GenRuleSyn_1 CL3_Model_Inductives_GenRuleSyn_3 CL3_Model_Inductives_GenRuleSyn_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem gr_mem:
  MEM a xs <=> ?k. oEL k xs = SOME a
Proof
  simp [MEM_EL, oEL_EQ_EL] >> metis_tac []
QED

Theorem gr_index:
  (!i. i < LENGTH xs ==> ?a. oEL i xs = SOME a) /\
  (!i xs a. oEL i xs = SOME a ==> i < LENGTH xs)
Proof
  simp [oEL_EQ_EL]
QED

Theorem gr_append_left:
  i < LENGTH xs ==> oEL i (xs ++ ys) = oEL i xs
Proof
  simp [oEL_THM, EL_APPEND1]
QED

Theorem gr_append_right:
  oEL (LENGTH xs + i) (xs ++ ys) = oEL i ys
Proof
  simp [oEL_THM, EL_APPEND2]
QED

Theorem gr_map:
  oEL i (MAP f xs) = OPTION_MAP f (oEL i xs)
Proof
  rw [oEL_THM, EL_MAP]
QED

Theorem gr_getD:
  oEL i xs = SOME a ==> CL_List_getD xs i d = a
Proof
  simp [CL_List_getD_def, CL_Option_getD_def]
QED

Theorem gr_scoped_fvars:
  (!k a. oEL k xs = SOME a ==>
     ?ty. a = CL_Expr_fvar (d+k) ty /\ CL_ScB (d+k) ty) ==>
  d + LENGTH xs <= e ==>
  !a. MEM a xs ==> CL_ScB e a
Proof
  rw [gr_mem] >> res_tac >> gvs [] >>
  irule CL_ScB_fvar >> simp [] >>
  imp_res_tac (CONJUNCT2 gr_index) >> decide_tac
QED

Theorem gr_scoped_binders:
  (!k a. oEL k xs = SOME a ==>
     ?ty. a = CL_Expr_fvar (d+k) ty /\ CL_ScB (d+k) ty) ==>
  !k b. oEL k (MAP (CL_ClassGen_binder g) xs) = SOME b ==> CL_ScB (d+k) b
Proof
  rw [gr_map] >> Cases_on `oEL k xs` >> gvs [] >>
  res_tac >> gvs [] >> irule CL_ScB_binder >> simp []
QED

Theorem gr_closed_list:
  (!k a. oEL k xs = SOME a ==> CL_ScB (d+k) a) ==>
  !a. MEM a xs ==> CL_Expr_looseBVarsBounded 0 a
Proof
  rw [gr_mem] >> res_tac >> fs [CL_ScB_def]
QED

Theorem gr_app:
  ((?i ty. h = CL_Expr_fvar i ty) \/ (?r us. h = CL_Expr_const r us)) ==>
  CL_Expr_ErasedEq e (CL_Expr_mkAppN h xs) ==>
  CL_Expr_ErasedEq (CL_Expr_getAppFn e) h /\
  LENGTH (CL_Expr_getAppArgs e) = LENGTH xs /\
  (!i z a. oEL i (CL_Expr_getAppArgs e) = SOME z ==> oEL i xs = SOME a ==>
     CL_Expr_ErasedEq z a)
Proof
  disch_then (mp_tac o MATCH_MP CL_Model_getApp_mkAppN_atom) >> strip_tac >>
  disch_then (mp_tac o MATCH_MP CL_Model_erasedEq_getApp) >> simp [] >> metis_tac []
QED

Theorem gr_app_arg:
  LENGTH (CL_Expr_getAppArgs e) = LENGTH xs /\
  (!i z a. oEL i (CL_Expr_getAppArgs e) = SOME z ==> oEL i xs = SOME a ==>
     CL_Expr_ErasedEq z a) /\ oEL k xs = SOME a ==>
  ?z. oEL k (CL_Expr_getAppArgs e) = SOME z /\ CL_Expr_ErasedEq z a
Proof
  strip_tac >> imp_res_tac (CONJUNCT2 gr_index) >>
  `k < LENGTH (CL_Expr_getAppArgs e)` by fs [] >>
  `?z. oEL k (CL_Expr_getAppArgs e) = SOME z` by simp [oEL_THM] >>
  metis_tac []
QED

(* T2 and T3 both carry the same fvar-type accessor. *)
Theorem gr_fvar_type:
  CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD y = CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD y
Proof
  Cases_on `y` >> simp [CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def,
                         CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def]
QED

Theorem gr_call:
  CL_ClassGenScoped g /\
  LENGTH xs = n /\
  (!k a. oEL k xs = SOME a ==>
     ?ty. a = CL_Expr_fvar (d+k) ty /\ CL_ScB (d+k) ty) /\
  CL_ScB (d+n) (CL_Expr_mkAppN (CL_Expr_const r us) (CL_Model_genPvars g ++ idx ++ [major])) /\
  CL_Expr_ErasedEq z (CL_closeLams (MAP (CL_ClassGen_binder g) xs) d
    (CL_Expr_mkAppN (CL_Expr_const r us) (CL_Model_genPvars g ++ idx ++ [major]))) ==>
  ?bl call.
    CL_Model_openLamsM n z d = SOME (bl, call) /\
    CL_Expr_getAppFn call = CL_Expr_const r us /\
    LENGTH g.pre < LENGTH (CL_Expr_getAppArgs call) /\
    (!k. k < LENGTH g.pre ==>
      ?ty. oEL k (CL_Expr_getAppArgs call) = SOME (CL_Expr_fvar k ty)) /\
    LENGTH bl = LENGTH xs /\
    (!k b y. oEL k bl = SOME b ==> oEL k xs = SOME y ==>
      CL_Expr_ErasedEq b (CL_Expr_fvarTypeD y)) /\
    LENGTH (DROP (LENGTH g.pre) (CL_Expr_getAppArgs call)) = LENGTH idx + 1 /\
    (!k z a. oEL k (DROP (LENGTH g.pre) (CL_Expr_getAppArgs call)) = SOME z ==>
      oEL k (idx ++ [major]) = SOME a ==> CL_Expr_ErasedEq z a)
Proof
  strip_tac >>
  `!k b. oEL k (MAP (CL_ClassGen_binder g) xs) = SOME b ==> CL_ScB (d+k) b`
    by (match_mp_tac gr_scoped_binders >> simp []) >>
  `!a. MEM a (MAP (CL_ClassGen_binder g) xs) ==> CL_Expr_looseBVarsBounded 0 a`
    by (match_mp_tac gr_closed_list >> simp []) >>
  `CL_Expr_looseBVarsBounded 0
      (CL_Expr_mkAppN (CL_Expr_const r us) (CL_Model_genPvars g ++ idx ++ [major]))`
    by fs [CL_ScB_def] >>
  qspecl_then [`MAP (CL_ClassGen_binder g) xs`, `d`,
    `CL_Expr_mkAppN (CL_Expr_const r us) (CL_Model_genPvars g ++ idx ++ [major])`, `z`]
    mp_tac CL_Model_open_of_erasedEq_closeLams >>
  simp [] >> strip_tac >>
  `CL_Expr_ErasedEq (CL_Expr_getAppFn rest) (CL_Expr_const r us) /\
   LENGTH (CL_Expr_getAppArgs rest) = LENGTH (CL_Model_genPvars g ++ idx ++ [major]) /\
   (!i z a. oEL i (CL_Expr_getAppArgs rest) = SOME z ==>
      oEL i (CL_Model_genPvars g ++ idx ++ [major]) = SOME a ==> CL_Expr_ErasedEq z a)`
    by (qspecl_then [`CL_Expr_const r us`, `rest`, `CL_Model_genPvars g ++ idx ++ [major]`]
          mp_tac (Q.GENL [`h`,`e`,`xs`] gr_app) >> simp [] >> metis_tac []) >>
  qexistsl_tac [`bs`,`rest`] >> simp [] >> rpt conj_tac
  >- metis_tac [CL_Model_erasedEq_const_inv]
  >- simp [CL_Model_genPvars_length]
  >- (rpt strip_tac >>
      `?a. oEL k (CL_Model_genPvars g) = SOME a` by simp [oEL_THM, CL_Model_genPvars_length] >>
      `oEL k (CL_Model_genPvars g ++ idx ++ [major]) = SOME a`
        by simp [gr_append_left, CL_Model_genPvars_length] >>
      `?ty. a = CL_Expr_fvar k ty /\ CL_ScB k ty` by metis_tac [CL_Model_genPvars_scoped] >>
      `?z. oEL k (CL_Expr_getAppArgs rest) = SOME z /\ CL_Expr_ErasedEq z a`
        by (irule gr_app_arg >> metis_tac []) >>
      fs [] >> metis_tac [CL_Model_erasedEq_fvar_inv])
  >- metis_tac [CL_Model_openLamsM_length]
  >- (rpt strip_tac >>
      qpat_x_assum `!i b nd. oEL i bs = SOME b ==> _`
        (qspecl_then [`k`,`b`,`CL_Expr_fvarTypeD y`] mp_tac) >>
      simp [gr_map, CL_ClassGen_binder_def, gr_fvar_type])
  >- simp [LENGTH_DROP, CL_Model_genPvars_length]
  >- (rpt strip_tac >>
      `oEL (LENGTH g.pre + k) (CL_Model_genPvars g ++ idx ++ [major]) = SOME a`
        by (ONCE_REWRITE_TAC [GSYM APPEND_ASSOC] >>
            ONCE_REWRITE_TAC [GSYM CL_Model_genPvars_length] >>
            PURE_REWRITE_TAC [gr_append_right] >> FIRST_ASSUM ACCEPT_TAC) >>
      fs [oEL_DROP] >> metis_tac [])
QED

(* Lean: ConLeche.Model.genRule_shapeD  Model_Inductives_GenRuleSyn.lean:405 *)
Theorem CL_Model_genRule_shapeD:
  !(g:CL_ClassGen).
    CL_ClassGenScoped g ==>
    (!(recOf:num -> CL_Name option) (rlvls:CL_Level list) (c:num) (x:CL_ClassCtor).
       MEM x (CL_List_getD g.ctors c []) ==>
       (!(gen:CL_Expr).
          CL_classGenRule g recOf rlvls c x = SOME gen ==>
          (!(rhs:CL_Expr).
             rhs = gen ==>
             (?(fvs:CL_Expr list) (res:CL_Expr) (ws:CL_Expr list) (s:num) (bs:CL_Expr list) (body:CL_Expr).
                CL_openPisAtFvars x.nF x.tyD (LENGTH g.pre) = SOME (fvs, res) /\
                CL_targetPiDomsWith fvs x.tyN = SOME ws /\
                CL_Model_genSlotOf g c x.cv.name = SOME s /\
                s < LENGTH g.slots /\
                CL_Model_openLamsM (LENGTH g.pre + x.nF) rhs 0 = SOME (bs, body) /\
                (!(k:num) (b:CL_Expr) (nd:CL_Expr).
                   oEL k bs = SOME b ==>
                   oEL k (g.pre ++ MAP (CL_ClassGen_binder g) fvs) = SOME nd ==>
                   CL_Expr_ErasedEq b nd) /\
                (?(TT:CL_Expr). CL_Expr_getAppFn body = CL_Expr_fvar (g.nP + s) TT) /\
                LENGTH (CL_Expr_getAppArgs body) = x.nF + LENGTH (CL_ClassCtor_recs x) /\
                (!(k:num).
                   k < x.nF ==>
                   (?(TT:CL_Expr).
                      oEL k (CL_Expr_getAppArgs body) = SOME (CL_Expr_fvar (LENGTH g.pre + k) TT))) /\
                (!(l:num) (q:num # (num # num)).
                   oEL l (CL_ClassCtor_recs x) = SOME q ==>
                   (?(r:CL_Name) (xs:CL_Expr list) (idx:CL_Expr list) (bl:CL_Expr list) (call:CL_Expr).
                      recOf (FST (SND q)) = SOME r /\
                      CL_ClassGen_ihParts g (FST (SND q)) (SND (SND q))
                        (CL_List_getD ws (FST q) CL_instInhabitedExpr)
                        (LENGTH g.pre + x.nF) =
                        SOME (xs, idx) /\
                      CL_Model_openLamsM (SND (SND q))
                        (CL_List_getD (CL_Expr_getAppArgs body) (x.nF + l) CL_instInhabitedExpr)
                        (LENGTH g.pre + x.nF) =
                        SOME (bl, call) /\
                      CL_Expr_getAppFn call = CL_Expr_const r rlvls /\
                      LENGTH g.pre < LENGTH (CL_Expr_getAppArgs call) /\
                      (!(k:num).
                         k < LENGTH g.pre ==>
                         (?(TT:CL_Expr). oEL k (CL_Expr_getAppArgs call) = SOME (CL_Expr_fvar k TT))) /\
                      LENGTH bl = LENGTH xs /\
                      (!(k:num) (b:CL_Expr) (y:CL_Expr).
                         oEL k bl = SOME b ==>
                         oEL k xs = SOME y ==>
                         CL_Expr_ErasedEq b (CL_Expr_fvarTypeD y)) /\
                      LENGTH (DROP (LENGTH g.pre) (CL_Expr_getAppArgs call)) = LENGTH idx + 1 /\
                      (!(k:num) (z:CL_Expr) (a:CL_Expr).
                         oEL k (DROP (LENGTH g.pre) (CL_Expr_getAppArgs call)) = SOME z ==>
                         oEL k (idx ++ [CL_Expr_mkAppN (CL_List_getD fvs (FST q) CL_instInhabitedExpr) xs]) =
                           SOME a ==>
                         CL_Expr_ErasedEq z a)))))))
Proof
  rpt strip_tac >>
  drule CL_Model_classGenRule_spec >> strip_tac >>
  `CL_ClassGen_prefixBinders g = SOME g.pre /\ CL_ScB g.nP x.tyD /\ CL_ScB g.nP x.tyN`
    by (qpat_x_assum `CL_ClassGenScoped g` (mp_tac o REWRITE_RULE [CL_ClassGenScoped_def]) >>
        strip_tac >> simp [] >> metis_tac []) >>
  drule CL_ClassGen_prefixBinders_scoped >> disch_then drule >> strip_tac >>
  `CL_ScB (LENGTH g.pre) x.tyD /\ CL_ScB (LENGTH g.pre + x.nF) x.tyN`
    by (conj_tac >> irule CL_ScB_mono >> qexists_tac `g.nP` >> simp []) >>
  drule CL_ScB_openPis >> disch_then drule >> strip_tac >>
  `!a. MEM a fvs ==> CL_ScB (LENGTH g.pre + x.nF) a`
    by (qspecl_then [`fvs`,`LENGTH g.pre`,`LENGTH g.pre + x.nF`]
          mp_tac (Q.GENL [`xs`,`d`,`e`] gr_scoped_fvars) >> simp []) >>
  `!a. MEM a (CL_Model_genPvars g) ==> CL_ScB (LENGTH g.pre) a`
    by (rw [gr_mem] >> drule CL_Model_genPvars_scoped >> disch_then drule >> strip_tac >>
        simp [] >> irule CL_ScB_fvar >> simp [] >>
        imp_res_tac (CONJUNCT2 gr_index) >> fs [CL_Model_genPvars_length]) >>
  `!l i t n. oEL l (CL_ClassCtor_recs x) = SOME (i,t,n) ==>
     ?xs idx r ih.
       oEL l ihs = SOME ih /\ recOf t = SOME r /\
       CL_ClassGen_ihParts g t n (CL_List_getD ws i CL_instInhabitedExpr) (LENGTH g.pre + x.nF) = SOME (xs,idx) /\
       LENGTH xs = n /\
       (!k a. oEL k xs = SOME a ==>
          ?ty. a = CL_Expr_fvar (LENGTH g.pre + x.nF + k) ty /\ CL_ScB (LENGTH g.pre + x.nF + k) ty) /\
       CL_ScB (LENGTH g.pre + x.nF + n)
         (CL_Expr_mkAppN (CL_Expr_const r rlvls)
           (CL_Model_genPvars g ++ idx ++ [CL_Expr_mkAppN (CL_List_getD fvs i CL_instInhabitedExpr) xs])) /\
       ih = CL_closeLams (MAP (CL_ClassGen_binder g) xs) (LENGTH g.pre + x.nF)
         (CL_Expr_mkAppN (CL_Expr_const r rlvls)
           (CL_Model_genPvars g ++ idx ++ [CL_Expr_mkAppN (CL_List_getD fvs i CL_instInhabitedExpr) xs]))`
  by (rpt strip_tac >>
      qpat_x_assum `!l q. oEL l (CL_ClassCtor_recs x) = SOME q ==> _`
        (qspecl_then [`l`, `(i,t,n)`] mp_tac) >> simp [] >> strip_tac >>
      `MEM (i,t,n) (CL_ClassCtor_recs x)` by (rw [gr_mem] >> metis_tac []) >>
      `i < x.nF` by (fs [CL_ClassCtor_recs_def] >> drule CL_ClassGen_recs_mem >> simp []) >>
      `CL_ScB (LENGTH g.pre + x.nF) (CL_List_getD ws i CL_instInhabitedExpr)`
        by (irule CL_ScB_targetPiDomsWith_getD >> qexistsl_tac [`fvs`,`x.tyN`] >> simp []) >>
      qspecl_then [`g`,`t`,`n`,`LENGTH g.pre + x.nF`,`LENGTH g.pre + x.nF`,
        `CL_List_getD ws i CL_instInhabitedExpr`,`xs`,`idx`]
        mp_tac CL_ClassGen_ihParts_scoped >> simp [] >> strip_tac >>
      irule CL_ScB_mkAppN >> simp [CL_ScB_const, MEM_APPEND] >>
      rpt strip_tac
      >- (irule CL_ScB_mono >> qexists_tac `LENGTH g.pre` >> simp [])
      >- (irule CL_ScB_mono >> qexists_tac `LENGTH g.pre + x.nF + n` >> simp [])
      >- (qpat_x_assum `_ = CL_Expr_mkAppN _ _` SUBST_ALL_TAC >> irule CL_ScB_mkAppN >> conj_tac
          >- (qspecl_then [`xs`,`LENGTH g.pre + x.nF`,`LENGTH g.pre + x.nF + n`]
                mp_tac (Q.GENL [`xs`,`d`,`e`] gr_scoped_fvars) >> simp [])
          >- (irule CL_ScB_mono >> qexists_tac `LENGTH g.pre + x.nF` >> simp [] >>
              `?a. oEL i fvs = SOME a` by simp [oEL_THM] >>
              `MEM a fvs` by (rw [gr_mem] >> qexists_tac `i` >> simp []) >>
              qpat_x_assum `!a. MEM a fvs ==> _` (qspec_then `a` mp_tac) >>
              simp [CL_List_getD_def, CL_Option_getD_def]))) >>
  `!a. MEM a ihs ==> CL_ScB (LENGTH g.pre + x.nF) a`
    by (rw [gr_mem] >>
        `k < LENGTH (CL_ClassCtor_recs x)` by (imp_res_tac (CONJUNCT2 gr_index) >> fs []) >>
        `?q. oEL k (CL_ClassCtor_recs x) = SOME q` by simp [oEL_THM] >>
        PairCases_on `q` >>
        qpat_x_assum `!l i t n. oEL l (CL_ClassCtor_recs x) = _ ==> _`
          (qspecl_then [`k`,`q0`,`q1`,`q2`] mp_tac) >> simp [] >> strip_tac >> gvs [] >>
        irule CL_ScB_of_closeLams >> simp [] >>
        qspecl_then [`g`,`xs`,`LENGTH g.pre + x.nF`] mp_tac
          (Q.GENL [`g`,`xs`,`d`] gr_scoped_binders) >> simp []) >>
  `!a. MEM a (g.pre ++ MAP (CL_ClassGen_binder g) fvs) ==> CL_Expr_looseBVarsBounded 0 a`
    by (simp [MEM_APPEND, DISJ_IMP_THM, FORALL_AND_THM] >> conj_tac
        >- (qspecl_then [`g.pre`,`0`] mp_tac (Q.GENL [`xs`,`d`] gr_closed_list) >> simp [])
        >- (qspecl_then [`MAP (CL_ClassGen_binder g) fvs`,`LENGTH g.pre`] mp_tac
              (Q.GENL [`xs`,`d`] gr_closed_list) >> disch_then match_mp_tac >>
            match_mp_tac gr_scoped_binders >> simp [])) >>
  `CL_Expr_looseBVarsBounded 0 (CL_Expr_mkAppN (CL_ClassGen_slotVar g s) (fvs ++ ihs))`
    by (`CL_ScB (LENGTH g.pre + x.nF) (CL_Expr_mkAppN (CL_ClassGen_slotVar g s) (fvs ++ ihs))`
        by (irule CL_ScB_mkAppN >> conj_tac
            >- (PURE_REWRITE_TAC [MEM_APPEND] >> rpt strip_tac >> res_tac)
            >- (simp [CL_ClassGen_slotVar_def] >> irule CL_ScB_fvar >> simp [CL_ScB_sort] >> decide_tac)) >>
        fs [CL_ScB_def]) >>
  qspecl_then [`g.pre ++ MAP (CL_ClassGen_binder g) fvs`, `0`,
    `CL_Expr_mkAppN (CL_ClassGen_slotVar g s) (fvs ++ ihs)`,
    `CL_closeLams (g.pre ++ MAP (CL_ClassGen_binder g) fvs) 0
       (CL_Expr_mkAppN (CL_ClassGen_slotVar g s) (fvs ++ ihs))`]
    mp_tac CL_Model_open_of_erasedEq_closeLams >>
  simp [CL_Expr_ErasedEq_rfl] >> strip_tac >>
  `CL_Expr_ErasedEq (CL_Expr_getAppFn rest) (CL_ClassGen_slotVar g s) /\
   LENGTH (CL_Expr_getAppArgs rest) = LENGTH (fvs ++ ihs) /\
   (!i z a. oEL i (CL_Expr_getAppArgs rest) = SOME z ==>
      oEL i (fvs ++ ihs) = SOME a ==> CL_Expr_ErasedEq z a)`
    by (qspecl_then [`CL_ClassGen_slotVar g s`, `rest`, `fvs ++ ihs`]
          mp_tac (Q.GENL [`h`,`e`,`xs`] gr_app) >> simp [CL_ClassGen_slotVar_def] >> metis_tac []) >>
  qexistsl_tac [`bs`,`rest`] >> simp [] >> rpt conj_tac
  >- (rpt strip_tac >> res_tac)
  >- (fs [CL_ClassGen_slotVar_def] >> metis_tac [CL_Model_erasedEq_fvar_inv])
  >- (rpt strip_tac >>
      `?a. oEL k fvs = SOME a` by simp [oEL_THM] >>
      `oEL k (fvs ++ ihs) = SOME a` by simp [gr_append_left] >>
      `?ty. a = CL_Expr_fvar (LENGTH g.pre + k) ty /\ CL_ScB (LENGTH g.pre + k) ty` by metis_tac [] >>
      `?z. oEL k (CL_Expr_getAppArgs rest) = SOME z /\ CL_Expr_ErasedEq z a`
        by (irule gr_app_arg >> metis_tac []) >>
      fs [] >> metis_tac [CL_Model_erasedEq_fvar_inv])
  >- (rpt strip_tac >> PairCases_on `q` >>
      qpat_x_assum `!l i t n. oEL l (CL_ClassCtor_recs x) = _ ==> _`
        (qspecl_then [`l`,`q0`,`q1`,`q2`] mp_tac) >>
      impl_tac >- FIRST_ASSUM ACCEPT_TAC >> strip_tac >>
      `oEL (x.nF + l) (fvs ++ ihs) = SOME ih` by (qspecl_then [`fvs`,`l`,`ihs`] mp_tac (Q.GENL [`xs`,`i`,`ys`] gr_append_right) >> simp []) >>
      `?z. oEL (x.nF + l) (CL_Expr_getAppArgs rest) = SOME z /\ CL_Expr_ErasedEq z ih`
        by (irule gr_app_arg >> metis_tac []) >>
      `CL_List_getD (CL_Expr_getAppArgs rest) (x.nF + l) CL_instInhabitedExpr = z` by metis_tac [gr_getD] >>
      qexistsl_tac [`r`,`xs`,`idx`] >>
      qspecl_then [`g`,`xs`,`q2`,`LENGTH g.pre + x.nF`,`r`,`rlvls`,`idx`,
        `CL_Expr_mkAppN (CL_List_getD fvs q0 CL_instInhabitedExpr) xs`,`z`]
        mp_tac (Q.GENL [`g`,`xs`,`n`,`d`,`r`,`us`,`idx`,`major`,`z`] gr_call) >>
      impl_tac
      >- (rpt conj_tac >> TRY (FIRST_ASSUM ACCEPT_TAC) >>
          qpat_x_assum `ih = _` (SUBST1_TAC o SYM) >> FIRST_ASSUM ACCEPT_TAC) >>
      strip_tac >> qexistsl_tac [`bl`,`call`] >> gvs [] >> rpt strip_tac >> res_tac)
QED
