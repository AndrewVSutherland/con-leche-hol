Theory CL3_Model_Inductives_GenClsMinor_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CLT3_Kernel_ExprOps CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_GenRec CLT_Kernel_Expr CLT3_Kernel_Inductives_ClassRead CLT_Kernel_ExprOps
  CL_Verify_InferLeaves_1 CLT_Term_Syntax CLT_Kernel_Name CL_Verify_Denote_1 CLT_Semantics_Tower_TowerKit
  CLT_Kernel_Env CL_Kernel_ExprOps_1 CL_Verify_Denote_Lemmas_1 CL_Verify_Subst_1 CLT_Verify_Shift
  CLT_Verify_Denote_Lemmas CLT_Verify_Denote CLT_Kernel_CoreDefs CL_Verify_Shift_1 CL_Verify_Denote_IndFrame_1
  CL_Verify_Denote_Inst_1 CLT_Term_Subst CLT_SetTheory_Core CLT_Model_Env_EnvModel CL_Model_Env_EnvModel_1
  CLT_SetTheory_Derive_Pt CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs
  CL_Semantics_Interp_1 CL_SetTheory_Derive_TypeU_1 CL_SetModel_Ops_3 CLT_Kernel_Level
  CL_SetTheory_Derive_Graphs_1 CLT_SetModel_Ops CLT_SetTheory_Derive_Empty CL_SetTheory_Derive_Univ_1
  CLT_SetTheory_Derive_TypeU CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4 CL3_Verify_Inductives_GenDepth_1
  CL3_Verify_Inductives_GenDepth_2 CL3_Verify_Inductives_GenDepth_3 CL3_Kernel_Inductives_GenRec_1
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17
  CL3_Model_Inductives_BlockRecData_18 CL3_Model_Inductives_GenRecRules_1 CL3_Model_Inductives_GenRecRules_3
  CL3_Model_Inductives_GenRecRules_5 CL3_Model_Inductives_GenRecRules_7 CL3_Model_Inductives_GenRecRules_9
  CL3_Model_Inductives_GenRecRules_11 CL3_Model_Inductives_GenRecRules_13 CL3_Model_Inductives_GenRecRules_15
  CL3_Model_Inductives_GenRecRules_17 CL3_Model_Inductives_GenRecRules_19 CL3_Model_Inductives_GenRecRules_20
  CL3_Model_Inductives_GenRecRules_21 CL3_Model_Inductives_GenRecRules_23 CL3_Model_Inductives_ClassGenStep_1
  CL3_Model_Inductives_TargetOutRows_1 CL3_Model_Inductives_TargetOutRows_2 CL3_Model_Inductives_ClassRecKit_1
  CL3_Model_Inductives_ClassRecKit_2 CL3_Model_Inductives_ClassRecKit_3 CL3_Model_Inductives_ClassRecKit_4
  CL3_Model_Inductives_ClassRecKit_5 CL3_Model_Inductives_GenRecAssembly_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Verify_Inductives_ClassGenMinorSyn_1 CL3_Verify_Inductives_ClassGenSyntax_1 CL3_SetTheory_Derive_Univ_1
  CL3_SetTheory_Derive_Graphs_1 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Model_Inductives_GenClsMinor_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem ih_oEL_map[local]:
  oEL k (MAP f xs) = OPTION_MAP f (oEL k xs)
Proof
  simp [oEL_THM, EL_MAP] >> rw[] >> simp[EL_MAP]
QED

Theorem ih_xs_scoped[local]:
  (!k x. oEL k xs = SOME x ==> ?ty. x = CL_Expr_fvar (d + k) ty /\ CL_ScB (d + k) ty) ==>
  !x. MEM x xs ==> CL_ScB (d + LENGTH xs) x
Proof
  strip_tac >> simp [MEM_EL] >> rpt strip_tac >> gvs[] >>
  first_x_assum (qspecl_then [`n`, `EL n xs`] mp_tac) >> simp[oEL_EQ_EL] >>
  strip_tac >> gvs[] >> irule CL_ScB_fvar >> simp[]
QED

(* Lean: ConLeche.Model.genIhTy_scb  Model_Inductives_GenClsMinor.lean:258 *)
Theorem CL_Model_genIhTy_scb:
  !(g:CL_ClassGen) (t:num) (tele:num) (st:num) (w:CL_Expr) (f:CL_Expr) (d:num) (ty:CL_Expr).
    CL_ClassRead_motiveSlot (<| slots := g.slots ; recCls := [] |> : CL_ClassRead) t = SOME st ==>
    g.nP + st < d ==>
    CL_ScB d w ==>
    CL_ScB d f ==>
    CL_ClassGen_ihTy g t tele w f d = SOME ty ==>
    CL_ScB d ty
Proof
  rpt gen_tac >> strip_tac >> rpt strip_tac >>
  `CL_ClassGen_motVar g t = CL_Expr_fvar (g.nP + st) (CL_Expr_sort CL_Level_zero)`
    by metis_tac[CL_ClassGen_motVar_eq] >>
  gvs[CL_ClassGen_ihTy_def, AllCaseEqs()] >>
  PairCases_on `xx` >> gvs[] >>
  rename1 `CL_ClassGen_ihParts g t tele w d = SOME (xs,idx)` >>
  qspecl_then [`g`,`t`,`tele`,`d`,`d`,`w`,`xs`,`idx`] mp_tac CL_ClassGen_ihParts_scoped >>
  simp[] >> strip_tac >>
  irule CL_ScB_of_closeTelescope >> simp[] >> conj_tac
  >- (rpt gen_tac >> simp[ih_oEL_map, AllCaseEqs()] >> strip_tac >>
      gvs[] >> res_tac >> metis_tac[CL_ScB_binder]) >>
  irule CL_ScB_mkAppN >> simp[CL_ScB_sort, CL_ScB_fvar] >>
  rpt strip_tac >- metis_tac[] >>
  gvs[] >>
  `CL_ScB (d + LENGTH xs) f` by (irule CL_ScB_mono >> qexists_tac `d` >> simp[]) >>
  irule CL_ScB_mkAppN >> simp[] >> rpt strip_tac >> metis_tac[ih_xs_scoped]
QED

(* The binder and the domain reader use the two identical copies of fvarTypeD. *)
Theorem ih_fvarTypeD_eq[local]:
  CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD e = CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD e
Proof
  Cases_on `e` >> simp[CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def,
                       CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.Model.genIhTy_read  Model_Inductives_GenClsMinor.lean:292 *)
Theorem CL_Model_genIhTy_read:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (psi:CL_Name -> num) (g:CL_ClassGen) (t:num) (tele:num) (st:num) (w:CL_Expr) (f:CL_Expr) (D:num) (xs:CL_Expr list) (idx:CL_Expr list) (ty0:CL_Expr) (a:CL_Term_Term).
    CL_ClassRead_motiveSlot (<| slots := g.slots ; recCls := [] |> : CL_ClassRead) t = SOME st ==>
    CL_ScB D w ==>
    CL_Expr_looseBVarsBounded 0 f ==>
    CL_ClassGen_ihParts g t tele w D = SOME (xs, idx) ==>
    CL_ClassGen_ihTy g t tele w f D = SOME ty0 ==>
    (!(r:num).
       CL_Verify_denote acval env psi D ty0 = SOME a ==>
       a =
         CL_Model_genIhDomAV D (g.nP + st)
           (r,
            (CL_Model_readOpenedDoms acval env psi D xs,
             (MAP
                (\(e:CL_Expr).
                   CL_Option_getD (CL_Verify_denote acval env psi (D + LENGTH xs) e)
                     CL_Term_instInhabitedTerm)
                idx,
              CL_Option_getD (CL_Verify_denote acval env psi (D + LENGTH xs) (CL_Expr_mkAppN f xs))
                CL_Term_instInhabitedTerm))))
Proof
  rpt strip_tac >>
  `CL_ClassGen_motVar g t = CL_Expr_fvar (g.nP + st) (CL_Expr_sort CL_Level_zero)`
    by metis_tac[CL_ClassGen_motVar_eq] >>
  gvs[CL_ClassGen_ihTy_def] >>
  qspecl_then [`g`,`t`,`tele`,`D`,`D`,`w`,`xs`,`idx`] mp_tac CL_ClassGen_ihParts_scoped >>
  simp[] >> strip_tac >>
  `!p. MEM p (MAP (CL_ClassGen_binder g) xs) ==> CL_Expr_looseBVarsBounded 0 p` by
    (simp[MEM_MAP, PULL_EXISTS, MEM_EL] >> rpt strip_tac >> gvs[] >>
     `oEL n xs = SOME (EL n xs)` by simp[oEL_EQ_EL] >>
     res_tac >> gvs[CL_ClassGen_binder_def, CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def, CL_ScB_def]) >>
  qabbrev_tac `body = CL_Expr_mkAppN (CL_Expr_fvar (g.nP + st) (CL_Expr_sort CL_Level_zero))
                   (idx ++ [CL_Expr_mkAppN f xs])` >>
  `CL_Expr_looseBVarsBounded 0 body` by
    (unabbrev_all_tac >> irule CL_looseBVarsBounded_mkAppN >>
     simp[CL_Expr_looseBVarsBounded_def, MEM_APPEND] >> rpt strip_tac
     >- metis_tac[CL_ScB_def] >>
     gvs[] >> irule CL_looseBVarsBounded_mkAppN >> simp[] >>
     rpt strip_tac >> metis_tac[ih_xs_scoped, CL_ScB_def]) >>
  qspecl_then [`acval`,`env`,`psi`,`MAP (CL_ClassGen_binder g) xs`,`D`,`body`,
               `CL_closeTelescope (MAP (CL_ClassGen_binder g) xs) D body`,`a`]
    mp_tac CL_Model_denote_closeTelescope_read >>
  simp[CL_Expr_ErasedEq_rfl] >> impl_tac >- (unabbrev_all_tac >> fs[]) >>
  strip_tac >>
  `bs = CL_Model_readOpenedDoms acval env psi D xs` by
    (simp[LIST_EQ_REWRITE, CL_Model_readOpenedDoms_length_eq] >> rpt strip_tac >>
     rename1 `EL k bs = _` >>
     `k < LENGTH xs` by metis_tac[] >>
     `oEL k xs = SOME (EL k xs)` by simp[oEL_EQ_EL] >>
     `oEL k (MAP (CL_ClassGen_binder g) xs) = SOME (CL_ClassGen_binder g (EL k xs))`
       by simp[ih_oEL_map] >>
     qpat_x_assum `!k nd. oEL k (MAP (CL_ClassGen_binder g) xs) = SOME nd ==> _`
       (qspecl_then [`k`,`CL_ClassGen_binder g (EL k xs)`] mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     `EL k bs = a'` by metis_tac[oEL_EQ_EL] >>
     gvs[CL_Model_readOpenedDoms_getElem, CL_ClassGen_binder_def,
         ih_fvarTypeD_eq, CL_Option_getD_def]) >>
  qunabbrev_tac `body` >> fs[] >>
  drule_then strip_assume_tac CL_Verify_denote_mkAppN_inv >>
  drule_then assume_tac CL_Model_denoteSpine_eq_map >>
  gvs[CL_Verify_denote_fvar,CL_Model_genIhDomAV_def,
      CL_Model_readOpenedDoms_length_eq,MAP_APPEND]
QED

(* Lean: ConLeche.Model.genIhdAV_getElem  Model_Inductives_GenClsMinor.lean:353 *)
Theorem CL_Model_genIhdAV_getElem:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (g:CL_ClassGen) (rd:CL_ClassRead) (psi:CL_Name -> num) (c:num) (j:num) (l:num) (i:num) (t:num) (tele:num) (fvs:CL_Expr list) (res:CL_Expr) (ws:CL_Expr list) (xs:CL_Expr list) (idx:CL_Expr list).
    oEL l (CL_ClassCtor_recs (CL_Model_genCtorAt g rd c j)) = SOME (i, (t, tele)) ==>
    CL_openPisAtFvars (CL_Model_genCtorAt g rd c j).nF (CL_Model_genCtorAt g rd c j).tyD (LENGTH g.pre) =
      SOME (fvs, res) ==>
    CL_targetPiDomsWith fvs (CL_Model_genCtorAt g rd c j).tyN = SOME ws ==>
    CL_ClassGen_ihParts g t tele (CL_List_getD ws i CL_instInhabitedExpr)
      (LENGTH g.pre + (CL_Model_genCtorAt g rd c j).nF) =
      SOME (xs, idx) ==>
    oEL l (CL_Model_genIhdAV acval env g rd psi c j) =
      SOME
        (CL_Model_genRecIdx rd t,
         (CL_Model_readOpenedDoms acval env psi (LENGTH g.pre + (CL_Model_genCtorAt g rd c j).nF) xs,
          (MAP
             (\(e:CL_Expr).
                CL_Option_getD
                  (CL_Verify_denote acval env psi
                     (LENGTH g.pre + (CL_Model_genCtorAt g rd c j).nF + LENGTH xs)
                     e)
                  CL_Term_instInhabitedTerm)
             idx,
           CL_Option_getD
             (CL_Verify_denote acval env psi (LENGTH g.pre + (CL_Model_genCtorAt g rd c j).nF + LENGTH xs)
                (CL_Expr_mkAppN (CL_List_getD fvs i CL_instInhabitedExpr) xs))
             CL_Term_instInhabitedTerm)))
Proof
  rpt strip_tac >>
  simp[CL_Model_genIhdAV_def, ih_oEL_map, CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.genIhEntry_read  Model_Inductives_GenClsMinor.lean:372 *)
Theorem CL_Model_genIhEntry_read:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       m = acval ==>
       (!(psi:CL_Name -> num) (g:CL_ClassGen) (rd:CL_ClassRead) (c:num) (j:num) (l:num) (i:num) (t:num) (tele:num) (st:num) (fvs:CL_Expr list) (res:CL_Expr) (ws:CL_Expr list) (ty:CL_Expr) (a:CL_Term_Term).
          oEL l (CL_ClassCtor_recs (CL_Model_genCtorAt g rd c j)) = SOME (i, (t, tele)) ==>
          CL_openPisAtFvars (CL_Model_genCtorAt g rd c j).nF (CL_Model_genCtorAt g rd c j).tyD
            (LENGTH g.pre) =
            SOME (fvs, res) ==>
          (!(k:num) (y:CL_Expr).
             oEL k fvs = SOME y ==>
             (?(ty1:CL_Expr). y = CL_Expr_fvar (LENGTH g.pre + k) ty1 /\ CL_ScB (LENGTH g.pre + k) ty1)) ==>
          CL_targetPiDomsWith fvs (CL_Model_genCtorAt g rd c j).tyN = SOME ws ==>
          CL_ScB (LENGTH g.pre + (CL_Model_genCtorAt g rd c j).nF) (CL_List_getD ws i CL_instInhabitedExpr) ==>
          (?(xs:CL_Expr list) (idx:CL_Expr list).
             CL_ClassGen_ihParts g t tele (CL_List_getD ws i CL_instInhabitedExpr)
               (LENGTH g.pre + (CL_Model_genCtorAt g rd c j).nF) =
               SOME (xs, idx)) ==>
          CL_ClassRead_motiveSlot (<| slots := g.slots ; recCls := [] |> : CL_ClassRead) t = SOME st ==>
          g.nP + st < LENGTH g.pre ==>
          CL_ClassGen_ihTy g t tele (CL_List_getD ws i CL_instInhabitedExpr)
            (CL_List_getD fvs i CL_instInhabitedExpr)
            (LENGTH g.pre + (CL_Model_genCtorAt g rd c j).nF + l) =
            SOME ty ==>
          CL_Verify_denote acval env psi (LENGTH g.pre + (CL_Model_genCtorAt g rd c j).nF + l) ty = SOME a ==>
          (?(q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))).
             oEL l (CL_Model_genIhdAV acval env g rd psi c j) = SOME q /\
             FST q = CL_Model_genRecIdx rd t /\
             a =
               CL_Term_Term_liftN l
                 (CL_Model_genIhDomAV (LENGTH g.pre + (CL_Model_genCtorAt g rd c j).nF) (g.nP + st) q)
                 0)))
Proof
  rpt strip_tac >> gvs[] >>
  qabbrev_tac `ctor = CL_Model_genCtorAt g rd c j` >>
  qabbrev_tac `D = LENGTH g.pre + ctor.nF` >>
  `i < LENGTH fvs` by
    (`MEM (i,(t,tele)) (CL_ClassCtor_recs ctor)` by metis_tac[oEL_EQ_EL,MEM_EL] >>
     `i < ctor.nF` by (fs[CL_ClassCtor_recs_def] >> metis_tac[CL_ClassGen_recs_mem]) >>
     metis_tac[CL_Verify_openPisAtFvars_length]) >>
  qabbrev_tac `w = CL_List_getD ws i CL_instInhabitedExpr` >>
  qabbrev_tac `f = CL_List_getD fvs i CL_instInhabitedExpr` >>
  `CL_ScB D f` by
    (`oEL i fvs = SOME (EL i fvs)` by simp[oEL_EQ_EL] >>
     `f = EL i fvs` by simp[Abbr`f`,CL_List_getD_def,CL_Option_getD_def] >>
     `LENGTH fvs = ctor.nF` by metis_tac[CL_Verify_openPisAtFvars_length] >>
     qpat_x_assum `!k y. _` (qspecl_then [`i`,`EL i fvs`] mp_tac) >>
     simp[] >> strip_tac >> gvs[] >> irule CL_ScB_fvar >> simp[Abbr`D`]) >>
  `g.nP + st < D` by simp[Abbr`D`] >>
  qabbrev_tac `ty0 = CL_closeTelescope (MAP (CL_ClassGen_binder g) xs) D
    (CL_Expr_mkAppN (CL_ClassGen_motVar g t) (idx ++ [CL_Expr_mkAppN f xs]))` >>
  `CL_ClassGen_ihTy g t tele w f D = SOME ty0` by simp[CL_ClassGen_ihTy_def,Abbr`ty0`] >>
  `CL_ScB D ty0` by metis_tac[CL_Model_genIhTy_scb] >>
  `CL_ClassGen_ihTy g t tele w f (D + l) = SOME ty0` by
    (irule CL_ClassGen_ihTy_depth >> simp[CL_Option_getD_def] >>
     metis_tac[CL_ScB_def,CL_Expr_WScoped_fvarsBelow]) >>
  `ty = ty0` by fs[] >>
  `!n phi k. CL_Term_Term_liftN 1 (acval n phi) k = acval n phi` by
    metis_tac[CL_Model_EnvModel_acval_closed] >>
  qspecl_then [`env`,`psi`,`acval`] mp_tac CL_Verify_denote_lift >> simp[] >>
  disch_then (qspecl_then [`D`,`ty0`] mp_tac) >>
  `CL_Expr_WScoped D ty0` by fs[CL_ScB_def] >>
  simp[] >> disch_then (qspec_then `D + l` mp_tac) >> simp[] >>
  Cases_on `CL_Verify_denote acval env psi D ty0` >> gvs[] >>
  strip_tac >>
  `CL_Expr_looseBVarsBounded 0 f` by fs[CL_ScB_def] >>
  qspecl_then [`acval`,`env`,`psi`,`g`,`t`,`tele`,`st`,`w`,`f`,`D`,`xs`,`idx`,`ty`,`x`]
    mp_tac CL_Model_genIhTy_read >> simp[] >>
  disch_then (qspec_then `CL_Model_genRecIdx rd t` assume_tac) >>
  qspecl_then [`acval`,`env`,`g`,`rd`,`psi`,`c`,`j`,`l`,`i`,`t`,`tele`,`fvs`,`res`,`ws`,`xs`,`idx`]
    mp_tac CL_Model_genIhdAV_getElem >>
  unabbrev_all_tac >> simp[]
QED

Theorem ih_foldl_app_empty[local]:
  CL_SetTheory L ==> !xs. FOLDL (CL_SetTheory_app L) (CL_SetTheory_empty L) xs = CL_SetTheory_empty L
Proof
  strip_tac >> Induct >> simp[CL_SetTheory_app_empty]
QED

(* Lean: ConLeche.Model.mem_univZero_of_endsInSort  Model_Inductives_GenClsMinor.lean:433 *)
Theorem CL_Model_mem_univZero_of_endsInSort:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (u:CL_Level).
       CL_Level_eval phi u = 0 ==>
       (!(m:num) (e:CL_Expr) (d:num) (TT:CL_Term_Term).
          CL_EndsInSort m u e ==>
          CL_Verify_denote acval env phi d e = SOME TT ==>
          (!(sigma:num -> 'V) (f:'V).
             L.Mem f (CL_Semantics_interp L sigma TT) ==>
             (!(args:'V list).
                LENGTH args = m ==>
                CL_SetTheory_IsTy L (FOLDL (CL_SetTheory_app L) f args) ==>
                L.Mem (FOLDL (CL_SetTheory_app L) f args) (CL_SetTheory_univZero L)))))
Proof
  gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Induct_on `m` >-
    (rpt strip_tac >>
     gvs[CL_EndsInSort_def, CL_Verify_denote_sort, CL_Semantics_interp_sort,
         CL_SetTheory_univ_zero] >> Cases_on `args` >> gvs[]) >>
  rpt gen_tac >> Cases_on `e` >> simp[CL_EndsInSort_def] >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  rename1 `CL_Verify_denote acval env phi d (CL_Expr_forallE aa bb) = SOME TT` >>
  drule_then strip_assume_tac CL_Verify_denote_forallE_inv >>
  gvs[CL_Semantics_interp_pi] >> rpt gen_tac >> strip_tac >>
  Cases_on `args` >> simp[] >> rpt strip_tac >>
  Cases_on `L.Mem h (CL_Semantics_interp L sigma ta)`
  >- (qpat_x_assum `!e d TT. _` (qspecl_then
        [`CL_Expr_instantiate1 bb (CL_Expr_fvar d aa) 0`, `d + 1`, `ba`] mp_tac) >>
      simp[CL_EndsInSort_instantiate1'] >>
      disch_then (qspecl_then [`CL_Semantics_cons h sigma`, `CL_SetTheory_app L f h`] mp_tac) >>
      qspecl_then [`L`, `CL_Semantics_interp L sigma ta`, `f`, `h`,
        `\x. CL_Semantics_interp L (CL_Semantics_cons x sigma) ba`] mp_tac CL_SetModel_app_mem_piV >>
      simp[]) >>
  Cases_on `f = CL_SetTheory_pt L`
  >- (gvs[CL_SetTheory_app_pt, CL_Semantics_foldl_app_pt'] >> metis_tac[CL_SetTheory_IsTy_ne_pt]) >>
  `CL_SetTheory_app L f h = CL_SetTheory_empty L` by
    (qspec_then `L` (fn th =>
       qspecl_then [`CL_Semantics_interp L sigma ta`,`f`,`h`,
         `\x. CL_Semantics_interp L (CL_Semantics_cons x sigma) ba`] mp_tac (UNDISCH th))
       CL_SetTheory_app_off_dom_of_mem_piSet >>
     qspecl_then [`L`,`CL_Semantics_interp L sigma ta`,`f`,
       `\x. CL_Semantics_interp L (CL_Semantics_cons x sigma) ba`]
       mp_tac CL_SetModel_mem_piSet_of_mem_piV >> simp[]) >>
  simp[ih_foldl_app_empty, GSYM CL_SetTheory_univ_zero, CL_SetTheory_empty_mem_univ]
QED
