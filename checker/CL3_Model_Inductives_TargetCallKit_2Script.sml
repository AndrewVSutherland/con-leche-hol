Theory CL3_Model_Inductives_TargetCallKit_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_SetModel_Ops
  CL_SetModel_Ops_2 CLT_Kernel_Env CL_Semantics_WellDenoted_1 CLT_Term_Syntax CLT_Verify_Denote CLT_Kernel_Expr
  CLT3_Kernel_Inductives_RecCheck CL_Verify_Denote_1 CL_Semantics_Interp_1 CLT_Kernel_Name CLT_Semantics_Interp
  CLT_Kernel_ExprOps CLT_SetTheory_Derive_Graphs CLT_Semantics_WellDenoted CLT_SetTheory_Core
  CLT_Model_Env_EnvModel CL_Kernel_ExprOps_1 CLT_Verify_Level CLT_SetTheory_Derive_TypeU CL_Kernel_Expr_1
  CL3_Model_Inductives_TargetRecRead_1 CL3_Model_Inductives_TargetRecRead_2
  CL3_Model_Inductives_TargetRecRead_3 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Inductives_TargetCallKit_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem target_read_body[local]:
  CL_Model_AbsAgree L k (d + 1) hv b2 b1 ==>
  !vs tau. LENGTH vs = d ==> (!t. t < k ==> tau (k - 1 - t) = hv t) ==>
    !x. CL_Semantics_interp L (CL_Semantics_cons x (CL_Semantics_consList vs tau)) b2 =
        CL_Semantics_interp L (CL_Semantics_cons x (CL_Semantics_consList vs tau)) b1 /\
        (CL_Semantics_WellDenoted L (CL_Semantics_cons x (CL_Semantics_consList vs tau)) b2 ==>
         CL_Semantics_WellDenoted L (CL_Semantics_cons x (CL_Semantics_consList vs tau)) b1)
Proof
  rw [CL_Model_AbsAgree_def] >>
  first_x_assum (qspecl_then [‘vs ++ [x]’, ‘tau’] mp_tac) >>
  simp [CL_Semantics_consList_append, CL_Semantics_consList_def]
QED

Theorem target_read_app[local]:
  !f2 f1 a2 a1.
    CL_Model_ReadAgree (CL_Model_AbsAgree L k d hv) f2 f1 /\
    CL_Model_ReadAgree (CL_Model_AbsAgree L k d hv) a2 a1 ==>
    CL_Model_ReadAgree (CL_Model_AbsAgree L k d hv)
      (case f2 of NONE => NONE | SOME f => case a2 of NONE => NONE | SOME a => SOME (CL_Term_Term_app f a))
      (case f1 of NONE => NONE | SOME f => case a1 of NONE => NONE | SOME a => SOME (CL_Term_Term_app f a))
Proof
  Cases_on ‘f2’ >> Cases_on ‘f1’ >> Cases_on ‘a2’ >> Cases_on ‘a1’ >>
  simp [CL_Model_ReadAgree_def] >>
  rw [CL_Model_AbsAgree_def, CL_Semantics_interp_def, CL_Semantics_WellDenoted_def] >>
  res_tac >> fs []
QED

Theorem target_read_proj[local]:
  !e2 e1.
    CL_SetTheory L /\ CL_Model_ReadAgree (CL_Model_AbsAgree L k d hv) e2 e1 ==>
    CL_Model_ReadAgree (CL_Model_AbsAgree L k d hv)
      (case e2 of NONE => NONE | SOME e => case hit of NONE => NONE | SOME _ => SOME (CL_Verify_projNV n e))
      (case e1 of NONE => NONE | SOME e => case hit of NONE => NONE | SOME _ => SOME (CL_Verify_projNV n e))
Proof
  Cases_on ‘e2’ >> Cases_on ‘e1’ >> Cases_on ‘hit’ >>
  simp [CL_Model_ReadAgree_def] >> rw [CL_Model_AbsAgree_def] >>
  res_tac >> metis_tac [CL_Model_projNV_agree]
QED

Theorem target_read_let[local]:
  !t2 t1 a2 a1 b2 b1.
    CL_Model_ReadAgree (CL_Model_AbsAgree L k d hv) t2 t1 /\
    CL_Model_ReadAgree (CL_Model_AbsAgree L k d hv) a2 a1 /\
    CL_Model_ReadAgree (CL_Model_AbsAgree L k (d + 1) hv) b2 b1 ==>
    CL_Model_ReadAgree (CL_Model_AbsAgree L k d hv)
      (case t2 of NONE => NONE | SOME _ => case a2 of NONE => NONE | SOME a => case b2 of NONE => NONE | SOME b => SOME (CL_Term_Term_letE a b))
      (case t1 of NONE => NONE | SOME _ => case a1 of NONE => NONE | SOME a => case b1 of NONE => NONE | SOME b => SOME (CL_Term_Term_letE a b))
Proof
  Cases_on ‘t2’ >> Cases_on ‘t1’ >> Cases_on ‘a2’ >> Cases_on ‘a1’ >>
  Cases_on ‘b2’ >> Cases_on ‘b1’ >> simp [CL_Model_ReadAgree_def] >>
  rename1 ‘CL_Model_AbsAgree L k d hv (CL_Term_Term_letE aa2 bb2) (CL_Term_Term_letE aa1 bb1)’ >>
  strip_tac >> simp [CL_Model_AbsAgree_def] >> rpt gen_tac >>
  strip_tac >> strip_tac >>
  qpat_x_assum ‘CL_Model_AbsAgree L k d hv aa2 aa1’
    (mp_tac o Q.SPECL [‘vals’, ‘tau’] o REWRITE_RULE [CL_Model_AbsAgree_def]) >>
  qpat_x_assum ‘CL_Model_AbsAgree L k (d + 1) hv bb2 bb1’
    (mp_tac o Q.SPECL [‘vals’, ‘tau’] o MATCH_MP target_read_body) >>
  simp [] >> rpt strip_tac >>
  fs [CL_Semantics_interp_def, CL_Semantics_WellDenoted_def] >> metis_tac []
QED

Theorem target_read_slot[local]:
  !k t vals (tau:num -> 'V).
    t < k ==>
    CL_Semantics_consList vals tau (LENGTH vals + k - (t + 1)) = tau (k - (t + 1))
Proof
  rpt strip_tac >>
  ‘LENGTH vals + k - (t + 1) = (k - (t + 1)) + LENGTH vals’ by decide_tac >>
  ASM_REWRITE_TAC [CL_Semantics_consList_apply_add]
QED

Theorem target_read_depth[local]:
  (b:num) + d + 1 = b + (d + 1)
Proof
  REWRITE_TAC [ADD_ASSOC]
QED

Theorem target_read_cons[local]:
  CL_Expr_instantiate1 (CL_Expr_instantiateList e xs 1) a 0 =
  CL_Expr_instantiateList e (a :: xs) 0
Proof
  simp [CL_Expr_instantiateList_cons]
QED

Theorem target_read_hole[local]:
  t < LENGTH tys ==>
  CL_List_getD (CL_targetHoles tys B) t fallback = CL_Expr_fvar (B + t) (EL t tys)
Proof
  simp [CL_targetHoles_def, CL_List_getD_def, CL_Option_getD_def,
        oEL_THM, LENGTH_MAP, LENGTH_COUNT_LIST, EL_MAP, EL_COUNT_LIST]
QED

Theorem target_read_lam[local]:
  !a2 a1 b2 b1.
    CL_SetTheory L /\ CL_Model_ReadAgree (CL_Model_AbsAgree L k d hv) a2 a1 /\
    CL_Model_ReadAgree (CL_Model_AbsAgree L k (d + 1) hv) b2 b1 ==>
    CL_Model_ReadAgree (CL_Model_AbsAgree L k d hv)
      (case a2 of NONE => NONE | SOME a => case b2 of NONE => NONE | SOME b => SOME (CL_Term_Term_lam a b))
      (case a1 of NONE => NONE | SOME a => case b1 of NONE => NONE | SOME b => SOME (CL_Term_Term_lam a b))
Proof
  Cases_on ‘a2’ >> Cases_on ‘a1’ >> Cases_on ‘b2’ >> Cases_on ‘b1’ >>
  simp [CL_Model_ReadAgree_def] >>
  rename1 ‘CL_Model_AbsAgree L k d hv (CL_Term_Term_lam aa2 bb2) (CL_Term_Term_lam aa1 bb1)’ >>
  strip_tac >> simp [CL_Model_AbsAgree_def] >> rpt gen_tac >>
  strip_tac >> strip_tac >>
  qpat_x_assum ‘CL_Model_AbsAgree L k d hv aa2 aa1’
    (mp_tac o Q.SPECL [‘vals’, ‘tau’] o REWRITE_RULE [CL_Model_AbsAgree_def]) >>
  qpat_x_assum ‘CL_Model_AbsAgree L k (d + 1) hv bb2 bb1’
    (mp_tac o Q.SPECL [‘vals’, ‘tau’] o MATCH_MP target_read_body) >>
  simp [] >> rpt strip_tac >>
  fs [CL_Semantics_interp_def, CL_Semantics_WellDenoted_def] >>
  TRY (irule CL_SetModel_lamV_congr >> simp [] >> NO_TAC) >> metis_tac []
QED

Theorem target_read_pi[local]:
  !a2 a1 b2 b1.
    CL_SetTheory L /\ CL_Model_ReadAgree (CL_Model_AbsAgree L k d hv) a2 a1 /\
    CL_Model_ReadAgree (CL_Model_AbsAgree L k (d + 1) hv) b2 b1 ==>
    CL_Model_ReadAgree (CL_Model_AbsAgree L k d hv)
      (case a2 of NONE => NONE | SOME a => case b2 of NONE => NONE | SOME b => SOME (CL_Term_Term_pi a b))
      (case a1 of NONE => NONE | SOME a => case b1 of NONE => NONE | SOME b => SOME (CL_Term_Term_pi a b))
Proof
  Cases_on ‘a2’ >> Cases_on ‘a1’ >> Cases_on ‘b2’ >> Cases_on ‘b1’ >>
  simp [CL_Model_ReadAgree_def] >>
  rename1 ‘CL_Model_AbsAgree L k d hv (CL_Term_Term_pi aa2 bb2) (CL_Term_Term_pi aa1 bb1)’ >>
  strip_tac >> simp [CL_Model_AbsAgree_def] >> rpt gen_tac >>
  strip_tac >> strip_tac >>
  qpat_x_assum ‘CL_Model_AbsAgree L k d hv aa2 aa1’
    (mp_tac o Q.SPECL [‘vals’, ‘tau’] o REWRITE_RULE [CL_Model_AbsAgree_def]) >>
  qpat_x_assum ‘CL_Model_AbsAgree L k (d + 1) hv bb2 bb1’
    (mp_tac o Q.SPECL [‘vals’, ‘tau’] o MATCH_MP target_read_body) >>
  simp [] >> rpt strip_tac >>
  fs [CL_Semantics_interp_def, CL_Semantics_WellDenoted_def] >>
  TRY (irule CL_SetModel_piV_congr >> simp [] >> NO_TAC) >> metis_tac []
QED

(* Lean: ConLeche.Model.targetAbs_read  Model_Inductives_TargetCallKit.lean:132 *)
Theorem CL_Model_targetAbs_read:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (names:CL_Name list) (lvls:CL_Level list) (formerTys:CL_Expr list) (B:num) (hvC:num -> 'V).
          (!(n:CL_Name) (t:num).
             CL_List_findIdxQ (\(x:CL_Name). x = n) names = SOME t ==>
             t < LENGTH formerTys /\
             (?(ci:CL_ConstantInfo).
                CL_Env_findQ env n = SOME ci /\
                LENGTH lvls = LENGTH (CL_ConstantInfo_toConstantVal ci).levelParams /\
                (!(sigma:num -> 'V).
                   CL_Semantics_interp L sigma
                     (m n (CL_Level_substFn phi (CL_ConstantInfo_toConstantVal ci).levelParams lvls)) =
                     hvC t))) ==>
          (!(e:CL_Expr) (d:num) (as2:CL_Expr list) (as1:CL_Expr list).
             CL_Model_LocList (B + LENGTH formerTys) d as2 ==>
             CL_Model_LocList (B + LENGTH formerTys) d as1 ==>
             CL_Model_ReadAgree (CL_Model_AbsAgree L (LENGTH formerTys) d hvC)
               (CL_Verify_denote m env phi (B + LENGTH formerTys + d)
                  (CL_Expr_instantiateList (CL_targetAbs names lvls (CL_targetHoles formerTys B) e) as2 0))
               (CL_Verify_denote m env phi (B + LENGTH formerTys + d) (CL_Expr_instantiateList e as1 0)))))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  rpt gen_tac >> disch_tac >> Induct_on ‘e’ >>
  rpt strip_tac
  >| [(simp [CL_targetAbs_def] >>
      rename1 ‘CL_Expr_bvar j’ >> Cases_on ‘j < d’ >>
      metis_tac [CL_Model_LocList_bvar_lt, CL_Model_LocList_bvar_ge,
                 NOT_LESS, CL_Verify_denote_fvar, CL_Model_readAgree_refl])
  , simp [CL_targetAbs_def, CL_Expr_instantiateList_def, CL_Model_readAgree_refl]
  , simp [CL_targetAbs_def, CL_Expr_instantiateList_def, CL_Model_readAgree_refl]
  , (rename1 ‘CL_Expr_const n us’ >> Cases_on ‘us = lvls’ >>
      simp [CL_targetAbs_def, CL_Expr_instantiateList_def, CL_Model_readAgree_refl] >>
      Cases_on ‘CL_List_findIdxQ (\x. x = n) names’ >>
      simp [CL_Expr_instantiateList_def, CL_Model_readAgree_refl] >>
      res_tac >>
      fs [target_read_hole, CL_Expr_instantiateList_def, CL_Verify_denote_fvar,
          Once CL_Verify_denote_def, CL_Model_ReadAgree_def] >>
      rw [CL_Model_AbsAgree_def, CL_Semantics_interp_def] >>
      simp [target_read_slot] >>
      fs [CL_Model_EnvModel_def])
  , (REWRITE_TAC [CL_targetAbs_def, CL_Expr_instantiateList_def, CL_Verify_denote_def] >>
      irule target_read_app >> rpt conj_tac >> first_assum irule >> simp [])
  , (REWRITE_TAC [CL_targetAbs_def, CL_Expr_instantiateList_def, CL_Verify_denote_def,
            ADD_CLAUSES, target_read_cons] >> ONCE_REWRITE_TAC [target_read_depth] >>
      irule target_read_lam >> rpt conj_tac >>
      TRY (first_assum irule) >> simp [CL_Model_LocList_cons])
  , (REWRITE_TAC [CL_targetAbs_def, CL_Expr_instantiateList_def, CL_Verify_denote_def,
            ADD_CLAUSES, target_read_cons] >> ONCE_REWRITE_TAC [target_read_depth] >>
      irule target_read_pi >> rpt conj_tac >>
      TRY (first_assum irule) >> simp [CL_Model_LocList_cons])
  , (REWRITE_TAC [CL_targetAbs_def, CL_Expr_instantiateList_def, CL_Verify_denote_def,
            ADD_CLAUSES, target_read_cons] >> ONCE_REWRITE_TAC [target_read_depth] >>
      irule target_read_let >> rpt conj_tac >>
      TRY (first_assum irule) >> simp [CL_Model_LocList_cons])
  , simp [CL_targetAbs_def, CL_Expr_instantiateList_def, CL_Model_readAgree_refl]
  , (REWRITE_TAC [CL_targetAbs_def, CL_Expr_instantiateList_def, CL_Verify_denote_def] >>
      irule target_read_proj >> rpt conj_tac >> first_assum irule >> simp [])]
QED
