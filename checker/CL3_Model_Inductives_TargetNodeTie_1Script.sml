Theory CL3_Model_Inductives_TargetNodeTie_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CLT_Term_Syntax CLT_Semantics_Interp CLT_SetTheory_Core CLT3_Kernel_Inductives_Positivity
  CLT_Verify_Denote CLT_Verify_Level CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Model_Env_EnvModel CLT_Verify_Shift
  CLT_Verify_Denote_Lemmas CLT_SetTheory_Derive_Pt CL_Semantics_Interp_1 CL_Verify_Denote_1 CL_Verify_Subst_1
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_TargetNodeRb_1
  CL3_Verify_Inductives_PosNodes_1 CL3_Verify_Inductives_PosDeriv_1 CL3_Verify_Inductives_PosDeriv_2
  CL3_Verify_Inductives_PosDeriv_3 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8
  CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10 CL3_Verify_Inductives_NestNfScope_1
  CL3_Verify_Inductives_NestNfScope_2 CL3_Verify_Inductives_NestNfScope_3 CL3_Verify_Inductives_NestNfScope_4
  CL3_Verify_Inductives_ClassGenScope_1 CL3_Verify_Inductives_ClassGenScope_2
  CL3_Verify_Inductives_ClassGenScope_3 CL3_Verify_Inductives_ClassGenScope_4
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_HoleImg_1 CL3_Model_Reading_SubstFvars_1
  CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2 CL3_Model_Inductives_ContSubst_1
  CL3_Model_Inductives_BlockHoleRead_1 CL3_Model_Inductives_BlockHoleRead_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.lpsOf  Model_Inductives_TargetNodeTie.lean:43 *)
Definition CL_Model_lpsOf_def:
  (CL_Model_lpsOf : CL_Env -> CL_Name -> CL_Name list) (env:CL_Env) (n:CL_Name) =
    case CL_Env_findQ env n of
      SOME (ci:CL_ConstantInfo) => (CL_ConstantInfo_toConstantVal ci).levelParams
    | NONE => []
End

(* Lean: ConLeche.Model.nodeTrueVal  Model_Inductives_TargetNodeTie.lean:49 *)
Definition CL_Model_nodeTrueVal_def:
  (CL_Model_nodeTrueVal : 'V CL_SetTheory_ops -> num -> CL_Term_Term list -> 'V list -> (num -> 'V) -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (nP:num)
    (hv:CL_Term_Term list)
    (xs:'V list)
    (rho:num -> 'V) =
    CL_Semantics_consList (TAKE nP xs ++ MAP (CL_Semantics_interp L (CL_Semantics_consList xs rho)) hv) rho
End

(* Lean: ConLeche.Model.nodeHv  Model_Inductives_TargetNodeTie.lean:61 *)
Definition CL_Model_nodeHv_def:
  (CL_Model_nodeHv : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> CL_NestCtx -> (CL_Name -> num) -> CL_NestHole list -> num -> CL_Term_Term list)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (envC:CL_Env)
    (ctx:CL_NestCtx)
    (psi:CL_Name -> num)
    (occ:CL_NestHole list)
    (d:num) =
    MAP
      (\(i:num).
         CL_Option_getD (CL_Verify_denote acval envC psi d (CL_Model_nodeImg ctx occ (ctx.nP + i)))
           CL_Term_Term_prf)
      (COUNT_LIST (CL_NestCtx_hiAt ctx (LENGTH occ) - ctx.nP))
End

(* Lean: ConLeche.Model.nodeψ  Model_Inductives_TargetNodeTie.lean:67 *)
Definition CL_Model_nodepsi_def:
  (CL_Model_nodepsi : CL_Env -> (CL_Name -> num) -> CL_PosTree -> CL_Name -> num) (envC:CL_Env)
    (psi:CL_Name -> num)
    (t:CL_PosTree) =
    CL_Level_substFn psi (CL_Model_lpsOf envC (CL_PosTree_key t).cname) (CL_PosTree_key t).lvls
End

(* Lean: ConLeche.Model.nodeFr  Model_Inductives_TargetNodeTie.lean:72 *)
Definition CL_Model_nodeFr_def:
  (CL_Model_nodeFr : 'V CL_SetTheory_ops -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> CL_NestCtx -> (CL_Name -> num) -> (num -> 'V) -> 'V list -> CL_PosTree -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (envC:CL_Env)
    (ctx:CL_NestCtx)
    (psi:CL_Name -> num)
    (rho:num -> 'V)
    (xs:'V list)
    (t:CL_PosTree) =
    CL_Model_keyFrame L
      (MAP
         (\(x:CL_Expr).
            CL_Option_getD
              (CL_Verify_denote acval envC psi (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_occ t))) x)
              CL_Term_instInhabitedTerm)
         (CL_PosTree_key t).ds)
      (CL_NestCtx_hiAt ctx (LENGTH (CL_PosTree_occ t)))
      (CL_Model_nodeTrueVal L ctx.nP (CL_Model_nodeHv acval envC ctx psi (CL_PosTree_occ t) (LENGTH xs)) xs
         rho)
End

(* Lean: ConLeche.Model.NodeHolesRead  Model_Inductives_TargetNodeTie.lean:82 *)
Definition CL_Model_NodeHolesRead_def:
  (CL_Model_NodeHolesRead : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> CL_NestCtx -> CL_NestHole list -> bool)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (envC:CL_Env)
    (ctx:CL_NestCtx)
    (occ:CL_NestHole list) <=>
    (!(x:CL_Expr). MEM x ctx.params ==> CL_ScB ctx.nP x) /\
    CL_ProgScB ctx occ /\
    (!(psi:CL_Name -> num) (d:num).
       ctx.nP <= d ==>
       (!(i:num).
          i < CL_NestCtx_hiAt ctx (LENGTH occ) ==>
          (?(x:CL_Term_Term). CL_Verify_denote acval envC psi d (CL_Model_nodeImg ctx occ i) = SOME x)))
End

(* Lean: ConLeche.Model.nodeImg_suffix  Model_Inductives_TargetNodeTie.lean:91 *)
Theorem CL_Model_nodeImg_suffix:
  !(ctx:CL_NestCtx) (X:CL_NestHole list) (anc:CL_NestHole list) (v:num).
    v < CL_NestCtx_hiAt ctx (LENGTH anc) ==> CL_Model_nodeImg ctx (X ++ anc) v = CL_Model_nodeImg ctx anc v
Proof
  rpt strip_tac >> simp [CL_Model_nodeImg_def] >>
  imp_res_tac CL_nestHoleImg_suffix >> simp []
QED

(* Lean: ConLeche.Model.progScB_suffix  Model_Inductives_TargetNodeTie.lean:101 *)
Theorem CL_Model_progScB_suffix:
  !(ctx:CL_NestCtx) (X:CL_NestHole list) (anc:CL_NestHole list).
    CL_ProgScB ctx (X ++ anc) ==> CL_ProgScB ctx anc
Proof
  gen_tac >> Induct_on `X` >> simp [CL_ProgScB_def]
QED

(* Lean: ConLeche.Model.NodeHolesRead.suffix  Model_Inductives_TargetNodeTie.lean:107 *)
Theorem CL_Model_NodeHolesRead_suffix:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (envC:CL_Env) (ctx:CL_NestCtx) (X:CL_NestHole list) (anc:CL_NestHole list).
    CL_Model_NodeHolesRead acval envC ctx (X ++ anc) ==> CL_Model_NodeHolesRead acval envC ctx anc
Proof
  rpt gen_tac >> REWRITE_TAC [CL_Model_NodeHolesRead_def] >> strip_tac >>
  conj_tac >- first_assum ACCEPT_TAC >> conj_tac >-
    (irule CL_Model_progScB_suffix >> qexists_tac `X` >> first_assum ACCEPT_TAC) >>
  rpt (gen_tac ORELSE disch_tac) >>
  `i < CL_NestCtx_hiAt ctx (LENGTH (X ++ anc))` by
    (fs [CL_NestCtx_hiAt_def] >> numLib.ARITH_TAC) >>
  `CL_Model_nodeImg ctx (X ++ anc) i = CL_Model_nodeImg ctx anc i` by
    (irule CL_Model_nodeImg_suffix >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!psi d. _` (qspecl_then [`psi`, `d`] mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> disch_then (qspec_then `i` mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >> asm_rewrite_tac []
QED

(* Lean: ConLeche.Model.NodeHolesRead.hs  Model_Inductives_TargetNodeTie.lean:115 *)
Theorem CL_Model_NodeHolesRead_hs:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envC m ==>
       (!(ctx:CL_NestCtx) (occ:CL_NestHole list).
          CL_Model_NodeHolesRead m envC ctx occ ==>
          (!(psi:CL_Name -> num) (d:num).
             ctx.nP <= d ==>
             (!(i:num).
                i < CL_NestCtx_hiAt ctx (LENGTH occ) ==>
                CL_Expr_WScoped d (CL_Model_nodeImg ctx occ i) /\
                CL_Expr_looseBVarsBounded 0 (CL_Model_nodeImg ctx occ i) /\
                CL_Verify_denote m envC psi d (CL_Model_nodeImg ctx occ i) =
                  SOME (CL_Model_nodeImgX L envC m psi ctx occ d i)))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  fs [CL_Model_NodeHolesRead_def] >>
  irule CL_Model_nodeImg_hs >> simp [] >> metis_tac []
QED

(* Lean: ConLeche.Model.readback_spine  Model_Inductives_TargetNodeTie.lean:124 *)
Theorem CL_Model_readback_spine:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (ctx:CL_NestCtx) (occ:CL_NestHole list) (rP:num).
          (!(i:num).
             i < CL_NestCtx_hiAt ctx (LENGTH occ) ==>
             CL_Expr_WScoped rP (CL_Model_nodeImg ctx occ i) /\
             CL_Expr_looseBVarsBounded 0 (CL_Model_nodeImg ctx occ i) /\
             CL_Verify_denote m env phi rP (CL_Model_nodeImg ctx occ i) =
               SOME (CL_Model_nodeImgX L env m phi ctx occ rP i)) ==>
          (!(sigma:num -> 'V) (ds:CL_Expr list) (dsa:CL_Term_Term list).
             (!(x:CL_Expr). MEM x ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH occ)) x) ==>
             CL_Verify_DenoteSpine m env phi (CL_NestCtx_hiAt ctx (LENGTH occ)) ds dsa ==>
             (?(ebs:CL_Term_Term list).
                CL_Verify_DenoteSpine m env phi rP (MAP (CL_Model_nodeRb ctx occ) ds) ebs /\
                MAP (CL_Semantics_interp L sigma) ebs =
                  MAP
                    (CL_Semantics_interp L
                       (CL_Semantics_substE L
                          (CL_Model_substTau (CL_NestCtx_hiAt ctx (LENGTH occ)) rP
                             (CL_Model_nodeImgX L env m phi ctx occ rP))
                          0
                          sigma))
                    dsa))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  qpat_x_assum `!x. MEM x ds ==> _` mp_tac >>
  qpat_x_assum `CL_Verify_DenoteSpine _ _ _ _ ds dsa` mp_tac >>
  MAP_EVERY qid_spec_tac [`dsa`, `ds`] >>
  ho_match_mp_tac CL_Verify_DenoteSpine_ind >> conj_tac >-
    simp [CL_Verify_DenoteSpine_nil] >>
  rpt strip_tac >>
  rename1 `CL_Verify_denote m env phi _ head = SOME aval` >>
  `?eb. CL_Verify_denote m env phi rP (CL_Model_nodeRb ctx occ head) = SOME eb /\
        CL_Semantics_interp L sigma eb = CL_Semantics_interp L
          (CL_Semantics_substE L (CL_Model_substTau (CL_NestCtx_hiAt ctx (LENGTH occ)) rP
             (CL_Model_nodeImgX L env m phi ctx occ rP)) 0 sigma) aval` by
    (irule CL_Model_interp_readback >> simp [] >> metis_tac [MEM]) >>
  `!x. MEM x ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH occ)) x` by
    metis_tac [MEM] >>
  `?ebs. CL_Verify_DenoteSpine m env phi rP (MAP (CL_Model_nodeRb ctx occ) ds) ebs /\
         MAP (CL_Semantics_interp L sigma) ebs = MAP (CL_Semantics_interp L
           (CL_Semantics_substE L (CL_Model_substTau (CL_NestCtx_hiAt ctx (LENGTH occ)) rP
              (CL_Model_nodeImgX L env m phi ctx occ rP)) 0 sigma)) dsa` by
    metis_tac [] >>
  qexists_tac `eb :: ebs` >> simp [CL_Verify_DenoteSpine_cons]
QED

(* Lean: ConLeche.Model.substE_trueVal  Model_Inductives_TargetNodeTie.lean:145 *)
Theorem CL_Model_substE_trueVal:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(n:num) (rP:num) (nP:num) (x:num -> CL_Term_Term) (xs:'V list) (rho:num -> 'V).
       LENGTH xs = rP ==>
       nP <= n ==>
       nP <= rP ==>
       (!(v:num). v < nP ==> x v = CL_Term_Term_bvar (rP - 1 - v)) ==>
       CL_Semantics_substE L (CL_Model_substTau n rP x) 0 (CL_Semantics_consList xs rho) =
         CL_Semantics_consList
           (TAKE nP xs ++
              MAP (CL_Semantics_interp L (CL_Semantics_consList xs rho))
                (MAP (\(i:num). x (nP + i)) (COUNT_LIST (n - nP))))
           rho)
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  drule_then (qspecl_then [`0`, `n`, `rP`, `x`, `CL_Semantics_consList xs rho`] mp_tac)
    CL_Model_substE_substTau >>
  simp [] >> disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  `((\q. CL_Semantics_consList xs rho (q + rP)) = rho)` by
    (rw [FUN_EQ_THM] >> metis_tac [CL_Semantics_consList_apply_add]) >>
  simp [rich_listTheory.MAP_COUNT_LIST, MAP_MAP_o, combinTheory.o_DEF] >>
  `n = (n - nP) + nP` by simp [SUB_ADD] >>
  pop_assum (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th]))) >>
  simp [GENLIST_APPEND] >>
  `GENLIST (\i. CL_Semantics_interp L (CL_Semantics_consList xs rho) (x (nP + i))) (n - nP) =
   GENLIST (\i. CL_Semantics_interp L (CL_Semantics_consList xs rho) (x (i + nP))) (n - nP)` by
    (simp [LIST_EQ_REWRITE, EL_GENLIST] >> rpt strip_tac >> AP_TERM_TAC >> AP_TERM_TAC >> simp [ADD_COMM]) >>
  `GENLIST (\i. CL_Semantics_interp L (CL_Semantics_consList xs rho) (x i)) nP = TAKE nP xs` suffices_by
    (disch_tac >> AP_THM_TAC >> AP_TERM_TAC >> MK_COMB_TAC >-
       (AP_TERM_TAC >> first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC) >>
  simp [LIST_EQ_REWRITE, LENGTH_TAKE, EL_GENLIST, EL_TAKE] >>
  qx_gen_tac `v` >> strip_tac >> simp [CL_Semantics_interp_bvar] >>
  `v < rP /\ rP - (v + 1) < LENGTH xs /\ rP - (rP - (v + 1) + 1) = v` by
    (qpat_x_assum `LENGTH xs = rP` mp_tac >>
     qpat_x_assum `nP <= rP` mp_tac >>
     qpat_x_assum `v < nP` mp_tac >> numLib.ARITH_TAC) >>
  drule_then (qspecl_then [`xs`, `rho`, `rP - (v + 1)`] mp_tac)
    CL_Semantics_consList_getD_of_lt >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
  simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.substE_nodeImgX_trueVal  Model_Inductives_TargetNodeTie.lean:172 *)
Theorem CL_Model_substE_nodeImgX_trueVal:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envC m ==>
       (!(psi:CL_Name -> num) (ctx:CL_NestCtx) (occ:CL_NestHole list) (xs:'V list) (rho:num -> 'V).
          ctx.nP <= LENGTH xs ==>
          CL_Semantics_substE L
            (CL_Model_substTau (CL_NestCtx_hiAt ctx (LENGTH occ)) (LENGTH xs)
               (CL_Model_nodeImgX L envC m psi ctx occ (LENGTH xs)))
            0
            (CL_Semantics_consList xs rho) =
            CL_Model_nodeTrueVal L ctx.nP (CL_Model_nodeHv m envC ctx psi occ (LENGTH xs)) xs rho))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  drule_then (qspecl_then [`CL_NestCtx_hiAt ctx (LENGTH occ)`, `LENGTH xs`, `ctx.nP`, `CL_Model_nodeImgX L envC m psi ctx occ (LENGTH xs)`, `xs`, `rho`] mp_tac)
    CL_Model_substE_trueVal >>
  simp [CL_NestCtx_hiAt_def, CL_Model_nodeTrueVal_def, CL_Model_nodeHv_def,
        CL_Model_nodeImgX_def, CL_Model_nodeImg_def, CL_Verify_denote_fvar, CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.erasedEqL_refl  Model_Inductives_TargetNodeTie.lean:183 *)
Theorem CL_Model_erasedEqL_refl:
  !(l:CL_Expr list). CL_Model_Expr_ErasedEqL l l
Proof
  Induct >> simp [CL_Model_Expr_ErasedEqL_def, CL_Expr_ErasedEq_rfl]
QED
