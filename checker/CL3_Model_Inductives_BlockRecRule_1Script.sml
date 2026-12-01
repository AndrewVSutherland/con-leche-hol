Theory CL3_Model_Inductives_BlockRecRule_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_ExprOps CLT_Kernel_Env CLT_Kernel_Expr
  CLT_Kernel_ExprOps CLT_Kernel_Name CLT_Model_Currency CLT_Model_Env_EnvModel CLT_Rules_Rel
  CLT_Semantics_Interp CLT_Semantics_Sat CLT_SetTheory_Core CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote
  CLT_Verify_Shift CL_Semantics_Interp_1 CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_Shift_1 CL_Term_Subst_1 CLT_SetTheory_Derive_Pt CL_Kernel_ExprOps_1 CL_Semantics_Sat_1
  CL_Model_OpenedCtx_1 CL3_Model_IndFrame_1 CL3_Model_IndFrame_2 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.FvarList  Model_Inductives_BlockRecRule.lean:53 *)
Definition CL_Model_FvarList_def:
  (CL_Model_FvarList : num -> CL_Expr list -> bool) (E:num) (xs:CL_Expr list) <=>
    LENGTH xs = E /\
    (!(j:num). j < E ==> (?(ty:CL_Expr). oEL j xs = SOME (CL_Expr_fvar (E - 1 - j) ty))) /\
    (!(x:CL_Expr). MEM x xs ==> CL_Expr_WScoped E x)
End

(* Lean: ConLeche.Model.FvarList.cons  Model_Inductives_BlockRecRule.lean:62 *)
Theorem CL_Model_FvarList_cons:
  !(E:num) (xs:CL_Expr list).
    CL_Model_FvarList E xs ==>
    (!(ty:CL_Expr). CL_Expr_WScoped E ty ==> CL_Model_FvarList (E + 1) (CL_Expr_fvar E ty :: xs))
Proof
PURE_REWRITE_TAC [CL_Model_FvarList_def] >> rpt strip_tac
  >- simp [ADD1]
  >- (Cases_on `j`
      >- (qexists_tac `ty` >> simp [oEL_def])
      >> rename1 `SUC j < E + 1` >>
      `j < E` by decide_tac >>
      `E + 1 - 1 - SUC j = E - 1 - j` by decide_tac >>
      qpat_x_assum `!j. j < E ==> _` (qspec_then `j` mp_tac) >>
      simp [oEL_def])
  >> fs [MEM] >> gvs [CL_Expr_WScoped_def]
  >> irule CL_Expr_WScoped_mono >> qexists_tac `LENGTH xs` >> simp []
QED

(* Lean: ConLeche.Model.natLitT_liftN_gen  Model_Inductives_BlockRecRule.lean:83 *)
Theorem CL_Model_natLitT_liftN_gen:
  !(za:CL_Term_Term) (sa:CL_Term_Term) (n:num) (k:num).
    CL_Term_Term_liftN n za k = za ==>
    CL_Term_Term_liftN n sa k = sa ==>
    (!(m:num). CL_Term_Term_liftN n (CL_Verify_natLitT za sa m) k = CL_Verify_natLitT za sa m)
Proof
rpt gen_tac >> disch_tac >> disch_tac >> Induct >>
  simp [CL_Verify_natLitT_def, CL_Term_Term_liftN_app]
QED

(* Lean: ConLeche.Model.charListT_liftN_gen  Model_Inductives_BlockRecRule.lean:92 *)
Theorem CL_Model_charListT_liftN_gen:
  !(nilA:CL_Term_Term) (consA:CL_Term_Term) (ofNatA:CL_Term_Term) (za:CL_Term_Term) (sa:CL_Term_Term) (n:num) (k:num).
    CL_Term_Term_liftN n nilA k = nilA ==>
    CL_Term_Term_liftN n consA k = consA ==>
    CL_Term_Term_liftN n ofNatA k = ofNatA ==>
    CL_Term_Term_liftN n za k = za ==>
    CL_Term_Term_liftN n sa k = sa ==>
    (!(cs:CL_Char list).
       CL_Term_Term_liftN n (CL_Verify_charListT nilA consA ofNatA za sa cs) k =
         CL_Verify_charListT nilA consA ofNatA za sa cs)
Proof
rpt gen_tac >> rpt (disch_then assume_tac) >> Induct >>
  simp [CL_Verify_charListT_def, CL_Term_Term_liftN_app, CL_Model_natLitT_liftN_gen]
QED

(* Lean: ConLeche.Model.shiftE_consList_ih  Model_Inductives_BlockRecRule.lean:115 *)
Theorem CL_Model_shiftE_consList_ih:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(d:num) (nR:num) (locals:'V list) (ihvals:'V list) (rho':num -> 'V).
       LENGTH locals = d ==>
       LENGTH ihvals = nR ==>
       CL_Semantics_shiftE nR d (CL_Semantics_consList locals (CL_Semantics_consList ihvals rho')) =
         CL_Semantics_consList locals rho')
Proof
rw [FUN_EQ_THM, CL_Semantics_shiftE_def] >> rename1 `_ = CL_Semantics_consList locals rho' i` >>
  Cases_on `i < LENGTH locals`
  >- (simp [] >> drule CL_Semantics_consList_getD_of_lt >>
      disch_then (fn th => simp [th]))
  >> `i = (i - LENGTH locals) + LENGTH locals` by decide_tac
  >> simp []
  >> `i + LENGTH ihvals = ((i - LENGTH locals) + LENGTH ihvals) + LENGTH locals` by decide_tac
  >> pop_assum SUBST1_TAC >> simp [CL_Semantics_consList_apply_add]
  >> first_x_assum (fn th => CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [th])))
  >> simp [CL_Semantics_consList_apply_add]
QED

(* Lean: ConLeche.Model.IhTyped  Model_Inductives_BlockRecRule.lean:129 *)
Definition CL_Model_IhTyped_def:
  (CL_Model_IhTyped : CL_Env -> num -> CL_Expr -> bool) (envT:CL_Env) (D:num) (e:CL_Expr) <=>
    ?(t:CL_Expr). CL_Rules_Infer envT CL_Rules_Grade_full D e t
End

(* Lean: ConLeche.Model.FvarList.reverse_length  Model_Inductives_BlockRecRule.lean:150 *)
Theorem CL_Model_FvarList_reverse_length:
  !(E:num) (as1:CL_Expr list). CL_Model_FvarList E as1 ==> LENGTH (REVERSE as1) = E
Proof
simp [CL_Model_FvarList_def]
QED

Theorem br_oEL_reverse_at[local]:
  !i xs. i < LENGTH xs ==>
    oEL i (REVERSE xs) = oEL (LENGTH xs - 1 - i) xs
Proof
  rpt strip_tac >>
  `LENGTH xs - 1 - i < LENGTH xs` by decide_tac >>
  `PRE (LENGTH xs - i) = LENGTH xs - 1 - i` by decide_tac >>
  simp [oEL_THM, EL_REVERSE]
QED

(* Lean: ConLeche.Model.FvarList.reverse_idx  Model_Inductives_BlockRecRule.lean:154 *)
Theorem CL_Model_FvarList_reverse_idx:
  !(E:num) (as1:CL_Expr list).
    CL_Model_FvarList E as1 ==>
    (!(k:num) (x:CL_Expr). oEL k (REVERSE as1) = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar k ty))
Proof
PURE_REWRITE_TAC [CL_Model_FvarList_def] >> rpt strip_tac >>
  `k < E` by fs [oEL_EQ_EL] >>
  `LENGTH as1 - 1 - k < E` by decide_tac >>
  `E - 1 - (LENGTH as1 - 1 - k) = k` by decide_tac >>
  `oEL (LENGTH as1 - 1 - k) as1 = SOME x` by metis_tac [br_oEL_reverse_at] >>
  metis_tac [optionTheory.SOME_11]
QED

(* Lean: ConLeche.Model.WalkCtx  Model_Inductives_BlockRecRule.lean:184 *)
Definition CL_Model_WalkCtx_def:
  (CL_Model_WalkCtx : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> num -> (num -> 'V) -> CL_Term_Term list -> CL_Expr list -> bool)
    (L:'V CL_SetTheory_ops)
    (envT:CL_Env)
    (mT:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (D:num)
    (rhofull:num -> 'V)
    (Deltaa:CL_Term_Term list)
    (as2:CL_Expr list) <=>
    LENGTH Deltaa = D /\
    CL_Semantics_Sat L Deltaa rhofull /\
    (!(j:num) (x:CL_Expr).
       oEL j as2 = SOME x ==>
       CL_Verify_denote mT envT phi (D - 1 - j) (CL_Expr_fvarTypeD x) =
         SOME (CL_List_getD Deltaa j CL_Term_instInhabitedTerm)) /\
    (!(s:num).
       s < D ==>
       (!(rho:num -> 'V).
          CL_Semantics_Sat L Deltaa rho ==>
          CL_Model_WellDenotedTy L (\(j:num). rho (j + s + 1))
            (CL_List_getD Deltaa s CL_Term_instInhabitedTerm))) /\
    (!(x:CL_Expr). MEM x as2 ==> CL_Expr_looseBVarsBounded 0 (CL_Expr_fvarTypeD x)) /\
    (!(x:CL_Expr). MEM x as2 ==> CL_Verify_ConstsBound envT x) /\
    (!(x:CL_Expr).
       MEM x as2 ==>
       (!(l:num # CL_Expr).
          MEM l (CL_Expr_fvarLeaves (CL_Expr_fvarTypeD x)) ==> MEM (CL_Expr_fvar (FST l) (SND l)) as2))
End

Theorem br_getD_cons[local]:
  (!x xs d. CL_List_getD (x::xs) 0 d = x) /\
  (!x xs n d. CL_List_getD (x::xs) (SUC n) d = CL_List_getD xs n d)
Proof
  simp [CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

(* Lean: ConLeche.Model.WalkCtx.cons  Model_Inductives_BlockRecRule.lean:203 *)
Theorem CL_Model_WalkCtx_cons:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envT:CL_Env) (mT:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envT mT ==>
       (!(phi:CL_Name -> num) (D:num) (rhofull:num -> 'V) (Deltaa:CL_Term_Term list) (as2:CL_Expr list).
          CL_Model_WalkCtx L envT mT phi D rhofull Deltaa as2 ==>
          (!(ty:CL_Expr) (ta:CL_Term_Term) (x:'V).
             CL_Verify_denote mT envT phi D ty = SOME ta ==>
             CL_Expr_looseBVarsBounded 0 ty ==>
             CL_Verify_ConstsBound envT ty ==>
             (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves ty) ==> MEM (CL_Expr_fvar (FST l) (SND l)) as2) ==>
             (!(rho:num -> 'V). CL_Semantics_Sat L Deltaa rho ==> CL_Model_WellDenotedTy L rho ta) ==>
             L.Mem x (CL_Semantics_interp L rhofull ta) ==>
             CL_Model_WalkCtx L envT mT phi (D + 1) (CL_Semantics_cons x rhofull) (ta :: Deltaa)
               (CL_Expr_fvar D ty :: as2))))
Proof
  PURE_REWRITE_TAC [CL_Model_WalkCtx_def] >> rpt strip_tac
  >- simp []
  >- (qspecl_then [`L`, `Deltaa`, `ta`, `rhofull`, `x`] mp_tac CL_Semantics_Sat_cons >> simp [])
  >- (Cases_on `j`
      >- gvs [oEL_def, CL_List_getD_def, CL_Option_getD_def, CL_Expr_fvarTypeD_def]
      >> rename1 `oEL (SUC j) _ = SOME y` >>
      `D + 1 - 1 - SUC j = D - 1 - j` by decide_tac >>
      pop_assum SUBST1_TAC >>
      qpat_x_assum `!j y. oEL j as2 = SOME y ==> _`
        (qspecl_then [`j`, `y`] mp_tac) >>
      fs [oEL_def, CL_List_getD_def])
  >- (qpat_x_assum `CL_SetTheory L` (fn hL =>
        qpat_x_assum `CL_Semantics_Sat L (ta::Deltaa) rho` (fn hr =>
          assume_tac (MATCH_MP (MATCH_MP CL_Semantics_Sat_tail hL) hr))) >>
      Cases_on `s`
      >- (PURE_REWRITE_TAC [br_getD_cons, ADD_CLAUSES] >>
          qpat_x_assum `!rho. CL_Semantics_Sat L Deltaa rho ==> CL_Model_WellDenotedTy L rho ta`
            (qspec_then `\j. rho (j + 1)` match_mp_tac) >> first_assum ACCEPT_TAC)
      >> rename1 `CL_List_getD (ta::Deltaa) (SUC s) _` >>
      `s < D` by decide_tac >>
      `(\j. rho (j + SUC s + 1)) = (\j. rho (j + s + 1 + 1))` by
        (simp_tac (srw_ss()) [ADD1, ADD_ASSOC]) >>
      pop_assum SUBST1_TAC >> PURE_REWRITE_TAC [br_getD_cons] >>
      qpat_x_assum `!s. s < D ==> _`
        (qspec_then `s` (mp_tac o Q.SPEC `\j. rho (j + 1)` o UNDISCH)) >>
      BETA_TAC >> disch_then match_mp_tac >> first_assum ACCEPT_TAC)
  >- (fs [MEM] >> gvs [CL_Expr_fvarTypeD_def])
  >- (fs [MEM] >> gvs [CL_Verify_constsBound_fvar])
  >> fs [MEM] >> gvs [CL_Expr_fvarTypeD_def] >> DISJ2_TAC >>
  metis_tac [CONJUNCT1 CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.Model.WalkCtx.ctxOk  Model_Inductives_BlockRecRule.lean:254 *)
Theorem CL_Model_WalkCtx_ctxOk:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envT:CL_Env) (mT:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envT mT ==>
       (!(phi:CL_Name -> num) (D:num) (rhofull:num -> 'V) (Deltaa:CL_Term_Term list) (as2:CL_Expr list).
          (!(n:CL_Name) (psi:CL_Name -> num) (k:num). CL_Term_Term_liftN 1 (mT n psi) k = mT n psi) ==>
          CL_Model_FvarList D as2 ==>
          CL_Model_WalkCtx L envT mT phi D rhofull Deltaa as2 ==>
          (!(e:CL_Expr).
             (!(l:num # CL_Expr). MEM l (CL_Expr_fvarLeaves e) ==> MEM (CL_Expr_fvar (FST l) (SND l)) as2) ==>
             CL_Model_CtxOk L envT mT phi D Deltaa e)))
Proof
  PURE_REWRITE_TAC [CL_Model_WalkCtx_def] >> rpt strip_tac >>
  `LENGTH as2 = D` by fs [CL_Model_FvarList_def] >>
  `!i x. oEL i (REVERSE as2) = SOME x ==> ?ty. x = CL_Expr_fvar i ty`
    by (qspecl_then [`D`, `as2`] mp_tac CL_Model_FvarList_reverse_idx >> simp []) >>
  `!i x. oEL i (REVERSE as2) = SOME x ==>
     CL_Verify_denote mT envT phi i (CL_Expr_fvarTypeD x) =
     SOME (CL_List_getD Deltaa (D - 1 - i) CL_Term_instInhabitedTerm)` by
    (rpt strip_tac >> `i < D` by fs [oEL_EQ_EL] >>
     `oEL (D - 1 - i) as2 = SOME x` by
       (qspecl_then [`i`, `as2`] mp_tac br_oEL_reverse_at >> simp []) >>
     `D - 1 - (D - 1 - i) = i` by decide_tac >>
     qpat_x_assum `!j x. oEL j as2 = SOME x ==> _`
        (qspecl_then [`D - 1 - i`, `x`] mp_tac) >> simp []) >>
  `!l. MEM l (CL_Expr_fvarLeaves e) ==> FST l < D` by
    (rpt strip_tac >>
     `MEM (CL_Expr_fvar (FST l) (SND l)) (REVERSE as2)` by simp [] >>
     `?i. oEL i (REVERSE as2) = SOME (CL_Expr_fvar (FST l) (SND l))`
       by metis_tac [MEM_EL, oEL_EQ_EL] >>
     `i < D` by fs [oEL_EQ_EL] >>
     qpat_x_assum `!i x. oEL i (REVERSE as2) = SOME x ==> ?ty. _`
       (qspecl_then [`i`, `CL_Expr_fvar (FST l) (SND l)`] mp_tac) >>
     simp [CL_Expr_11] >> decide_tac) >>
  irule (DISCH_ALL (Q.SPECL [`e`, `D`] (UNDISCH_ALL
    (Q.SPECL [`D`, `REVERSE as2`,
       `\i. CL_List_getD Deltaa (D - 1 - i) CL_Term_instInhabitedTerm`, `Deltaa`]
       (UNDISCH_ALL (Q.SPECL [`L`, `envT`, `mT`, `phi`] CL_Model_ctxOk_of_openers)))))) >>
  simp [] >> rpt strip_tac >>
  TRY (qexists_tac `as2` >> fs [CL_Model_FvarList_def] >> NO_TAC) >>
  TRY (`D - 1 - i < LENGTH Deltaa` by decide_tac >>
       simp [CL_List_getD_def, oEL_THM, CL_Option_getD_def] >> NO_TAC) >>
  TRY (`D - 1 - i < D` by decide_tac >>
       qpat_x_assum `!s. s < D ==> _`
         (qspec_then `D - 1 - i` (mp_tac o Q.SPEC `rho` o UNDISCH)) >>
       simp [] >> NO_TAC)
QED

(* Lean: ConLeche.Model.instantiateList_mkAppN  Model_Inductives_BlockRecRule.lean:301 *)
Theorem CL_Model_instantiateList_mkAppN:
  !(ass:CL_Expr list) (f:CL_Expr) (xs:CL_Expr list) (k:num).
    CL_Expr_instantiateList (CL_Expr_mkAppN f ass) xs k =
      CL_Expr_mkAppN (CL_Expr_instantiateList f xs k)
        (MAP (\(x:CL_Expr). CL_Expr_instantiateList x xs k) ass)
Proof
Induct >> simp [CL_Expr_mkAppN_def, CL_Expr_instantiateList_def]
QED

(* Lean: ConLeche.Model.chain_eq_consList  Model_Inductives_BlockRecRule.lean:336 *)
Theorem CL_Model_chain_eq_consList:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (ws:CL_Term_Term list).
       CL_Model_chain L rho ws = CL_Semantics_consList (MAP (CL_Semantics_interp L rho) ws) rho)
Proof
simp [CL_Model_chain_def, CL_Model_consN_eq_consList]
QED
