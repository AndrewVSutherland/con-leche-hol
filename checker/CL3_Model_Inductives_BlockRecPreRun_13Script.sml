Theory CL3_Model_Inductives_BlockRecPreRun_13
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT3_Kernel_ExprOps
  CLT3_Kernel_Inductives_BlockRec CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Currency CLT_Semantics_Interp
  CLT_Semantics_Sat CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted CLT_SetTheory_Core
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Univ CLT_Term_Subst CLT_Term_Syntax
  CLT_Verify_Denote CLT_Verify_Denote_VClosed CLT_Verify_Shift CL_T3TeleS CLT_Model_Env_EnvModel
  CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_LfpTuple CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_11 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_15 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_3
  CL3_Model_Inductives_BlockRep_5 CL3_Semantics_Tower_BlockRecTower_1 CL3_Semantics_Tower_BlockRecTower_2
  CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4 CL3_Semantics_Tower_BlockRecTower_5
  CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8 CL3_Semantics_Tower_FixTower_10
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_SetModel_UnionRec_1 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_3
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_7
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_11
  CL3_Model_Inductives_FixKit_3 CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructRecKit_1 CL_Semantics_Sat_1 CL_Verify_Denote_IndFrame_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem getD_EL[local]:
  !(l:'a list) i d. CL_List_getD l i d = if i < LENGTH l then EL i l else d
Proof
  Induct >> simp [CL_List_getD_def, CL_Option_getD_def, oEL_def] >> Cases_on ‘i’ >> simp [oEL_def]
  >> rw [] >> gvs [CL_List_getD_def, CL_Option_getD_def, oEL_def]
QED

(* Lean: ConLeche.Model.blockFrameCtx_getD  Model_Inductives_BlockRecPreRun.lean:1020 *)
Theorem CL_Model_blockFrameCtx_getD:
  !(pdoms:CL_Term_Term list) (fdoms:CL_Term_Term list) (ihdoms:CL_Term_Term list) (rP:num) (nF:num) (nR:num).
    LENGTH pdoms = rP ==>
    LENGTH fdoms = nF ==>
    LENGTH ihdoms = nR ==>
    (!(i:num).
       i < rP + nF + nR ==>
       CL_List_getD (REVERSE ihdoms ++ REVERSE (pdoms ++ fdoms)) (rP + nF + nR - 1 - i)
         CL_Term_instInhabitedTerm =
         CL_List_getD (pdoms ++ fdoms ++ ihdoms) i CL_Term_instInhabitedTerm)
Proof
  rpt strip_tac >>
  ‘LENGTH (pdoms ++ fdoms ++ ihdoms) = rP + nF + nR’ by simp [] >>
  ‘REVERSE ihdoms ++ REVERSE (pdoms ++ fdoms) = REVERSE (pdoms ++ fdoms ++ ihdoms)’ by simp [REVERSE_APPEND] >>
  pop_assum SUBST1_TAC >>
  simp [getD_EL, EL_REVERSE] >>
  AP_THM_TAC >> AP_TERM_TAC >> simp []
QED

(* Lean: ConLeche.Model.blockFrameCtx_left  Model_Inductives_BlockRecPreRun.lean:1035 *)
Theorem CL_Model_blockFrameCtx_left:
  !(pdoms:CL_Term_Term list) (fdoms:CL_Term_Term list) (ihdoms:CL_Term_Term list) (rP:num).
    LENGTH pdoms = rP ==>
    (!(i:num).
       i < rP ==>
       CL_List_getD (pdoms ++ fdoms ++ ihdoms) i CL_Term_instInhabitedTerm =
         CL_List_getD pdoms i CL_Term_instInhabitedTerm)
Proof
  rpt strip_tac >> simp [getD_EL, EL_APPEND1]
QED

(* Lean: ConLeche.Model.blockFrameCtx_mid  Model_Inductives_BlockRecPreRun.lean:1043 *)
Theorem CL_Model_blockFrameCtx_mid:
  !(pdoms:CL_Term_Term list) (fdoms:CL_Term_Term list) (ihdoms:CL_Term_Term list) (rP:num) (nF:num).
    LENGTH pdoms = rP ==>
    LENGTH fdoms = nF ==>
    (!(l:num).
       l < nF ==>
       CL_List_getD (pdoms ++ fdoms ++ ihdoms) (rP + l) CL_Term_instInhabitedTerm =
         CL_List_getD fdoms l CL_Term_instInhabitedTerm)
Proof
  rpt strip_tac >> simp [getD_EL, EL_APPEND1, EL_APPEND2]
QED

(* Lean: ConLeche.Model.blockFrameCtx_right  Model_Inductives_BlockRecPreRun.lean:1052 *)
Theorem CL_Model_blockFrameCtx_right:
  !(pdoms:CL_Term_Term list) (fdoms:CL_Term_Term list) (ihdoms:CL_Term_Term list) (rP:num) (nF:num).
    LENGTH pdoms = rP ==>
    LENGTH fdoms = nF ==>
    (!(l:num).
       CL_List_getD (pdoms ++ fdoms ++ ihdoms) (rP + nF + l) CL_Term_instInhabitedTerm =
         CL_List_getD ihdoms l CL_Term_instInhabitedTerm)
Proof
  rpt strip_tac >> simp [getD_EL, EL_APPEND1, EL_APPEND2] >> rw [] >> gvs []
QED

(* Lean: ConLeche.Model.blockRuleHdoms_of  Model_Inductives_BlockRecPreRun.lean:1061 *)
Theorem CL_Model_blockRuleHdoms_of:
  !(envT:CL_Env) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (psi:CL_Name -> num) (rP:num) (nF:num) (nR:num) (pdoms:CL_Term_Term list) (fdoms:CL_Term_Term list) (ihdoms:CL_Term_Term list) (fvsPref:CL_Expr list) (fvsF:CL_Expr list) (fvsIh:CL_Expr list).
    LENGTH pdoms = rP ==>
    LENGTH fdoms = nF ==>
    LENGTH ihdoms = nR ==>
    LENGTH fvsPref = rP ==>
    LENGTH fvsF = nF ==>
    LENGTH fvsIh = nR ==>
    (!(l:num) (x:CL_Expr).
       oEL l fvsPref = SOME x ==>
       CL_Verify_denote acval envT psi l (CL_Expr_fvarTypeD x) =
         SOME (CL_List_getD pdoms l CL_Term_instInhabitedTerm)) ==>
    (!(l:num) (x:CL_Expr).
       oEL l fvsF = SOME x ==>
       CL_Verify_denote acval envT psi (rP + l) (CL_Expr_fvarTypeD x) =
         SOME (CL_List_getD fdoms l CL_Term_instInhabitedTerm)) ==>
    (!(l:num) (x:CL_Expr).
       oEL l fvsIh = SOME x ==>
       CL_Verify_denote acval envT psi (rP + nF + l) (CL_Expr_fvarTypeD x) =
         SOME (CL_List_getD ihdoms l CL_Term_instInhabitedTerm)) ==>
    (!(i:num) (x:CL_Expr).
       oEL i (fvsPref ++ fvsF ++ fvsIh) = SOME x ==>
       CL_Verify_denote acval envT psi i (CL_Expr_fvarTypeD x) =
         SOME
           (CL_List_getD (REVERSE ihdoms ++ REVERSE (pdoms ++ fdoms)) (rP + nF + nR - 1 - i)
              CL_Term_instInhabitedTerm))
Proof
  rpt strip_tac >>
  ‘LENGTH (fvsPref ++ fvsF ++ fvsIh) = rP + nF + nR’ by simp [] >>
  ‘i < rP + nF + nR’ by (fs [oEL_EQ_EL]) >>
  ‘x = EL i (fvsPref ++ fvsF ++ fvsIh)’ by fs [oEL_EQ_EL] >>
  ‘CL_List_getD (REVERSE ihdoms ++ REVERSE (pdoms ++ fdoms)) (rP + nF + nR - 1 - i) CL_Term_instInhabitedTerm
     = CL_List_getD (pdoms ++ fdoms ++ ihdoms) i CL_Term_instInhabitedTerm’
    by (irule CL_Model_blockFrameCtx_getD >> simp []) >>
  pop_assum SUBST1_TAC >>
  Cases_on ‘i < rP’
  >- (‘CL_List_getD (pdoms ++ fdoms ++ ihdoms) i CL_Term_instInhabitedTerm = CL_List_getD pdoms i CL_Term_instInhabitedTerm’
        by (irule CL_Model_blockFrameCtx_left >> simp []) >>
      pop_assum SUBST1_TAC >>
      ‘oEL i fvsPref = SOME x’ by (gvs [oEL_EQ_EL, EL_APPEND1]) >>
      metis_tac []) >>
  Cases_on ‘i < rP + nF’
  >- (‘?l. i = rP + l /\ l < nF’ by (qexists_tac ‘i - rP’ >> simp []) >>
      pop_assum strip_assume_tac >> BasicProvers.VAR_EQ_TAC >>
      ‘CL_List_getD (pdoms ++ fdoms ++ ihdoms) (rP + l) CL_Term_instInhabitedTerm = CL_List_getD fdoms l CL_Term_instInhabitedTerm’
        by (irule CL_Model_blockFrameCtx_mid >> simp []) >>
      pop_assum SUBST1_TAC >>
      ‘oEL l fvsF = SOME x’ by (gvs [oEL_EQ_EL, EL_APPEND1, EL_APPEND2]) >>
      metis_tac []) >>
  ‘?l. i = rP + nF + l’ by (qexists_tac ‘i - (rP + nF)’ >> simp []) >>
  BasicProvers.VAR_EQ_TAC >>
  ‘CL_List_getD (pdoms ++ fdoms ++ ihdoms) (rP + nF + l) CL_Term_instInhabitedTerm = CL_List_getD ihdoms l CL_Term_instInhabitedTerm’
    by (irule CL_Model_blockFrameCtx_right >> simp []) >>
  pop_assum SUBST1_TAC >>
  ‘oEL l fvsIh = SOME x’ by (gvs [oEL_EQ_EL, EL_APPEND2]) >>
  metis_tac []
QED

Theorem drop_rev_take[local]:
  !(D:'a list) i. i <= LENGTH D ==> DROP (LENGTH D - i) (REVERSE D) = REVERSE (TAKE i D)
Proof
  rpt strip_tac >>
  ‘REVERSE D = REVERSE (DROP i D) ++ REVERSE (TAKE i D)’ by simp [GSYM REVERSE_APPEND, TAKE_DROP] >>
  ‘LENGTH D - i = LENGTH (REVERSE (DROP i D))’ by simp [LENGTH_DROP] >>
  pop_assum SUBST1_TAC >> pop_assum SUBST1_TAC >>
  simp [DROP_LENGTH_APPEND]
QED

Theorem hd_aux[local]:
  !(L:'V CL_SetTheory_ops) (D:CL_Term_Term list) (i:num) (rho2:num -> 'V) (t:CL_Term_Term).
    CL_SetTheory L ==> i <= LENGTH D ==>
    CL_Semantics_Sat L (REVERSE (TAKE i D)) rho2 ==>
    (!(sigma:num -> 'V) (ys:'V list). CL_Semantics_SpineFit L sigma (TAKE i D) ys ==>
       CL_Model_WellDenotedTy L (CL_Semantics_consList ys sigma) t) ==>
    CL_Model_WellDenotedTy L rho2 t
Proof
  rpt strip_tac >>
  drule CL_Model_spineFit_of_sat >>
  disch_then (qspecl_then [‘TAKE i D’,‘[]’,‘rho2’] mp_tac) >>
  impl_tac >- simp [] >>
  strip_tac >>
  res_tac >>
  fs [LENGTH_TAKE, CL_Model_consList_range_reverse]
QED

(* Lean: ConLeche.Model.blockRuleHokΔ_of  Model_Inductives_BlockRecPreRun.lean:1108 *)
Theorem CL_Model_blockRuleHokDelta_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rP:num) (nF:num) (nR:num) (pdoms:CL_Term_Term list) (fdoms:CL_Term_Term list) (ihdoms:CL_Term_Term list).
       LENGTH pdoms = rP ==>
       LENGTH fdoms = nF ==>
       LENGTH ihdoms = nR ==>
       (!(l:num).
          l < rP + nF + nR ==>
          (!(sigma:num -> 'V) (ys:'V list).
             CL_Semantics_SpineFit L sigma (TAKE l (pdoms ++ fdoms ++ ihdoms)) ys ==>
             CL_Model_WellDenotedTy L (CL_Semantics_consList ys sigma)
               (CL_List_getD (pdoms ++ fdoms ++ ihdoms) l CL_Term_instInhabitedTerm))) ==>
       (!(i:num).
          i < rP + nF + nR ==>
          (!(rho:num -> 'V).
             CL_Semantics_Sat L (REVERSE ihdoms ++ REVERSE (pdoms ++ fdoms)) rho ==>
             CL_Model_WellDenotedTy L (\(j:num). rho (j + (rP + nF + nR - 1 - i) + 1))
               (CL_List_getD (REVERSE ihdoms ++ REVERSE (pdoms ++ fdoms)) (rP + nF + nR - 1 - i)
                  CL_Term_instInhabitedTerm))))
Proof
  rpt strip_tac >>
  ‘CL_List_getD (REVERSE ihdoms ++ REVERSE (pdoms ++ fdoms)) (rP + nF + nR - 1 - i) CL_Term_instInhabitedTerm
     = CL_List_getD (pdoms ++ fdoms ++ ihdoms) i CL_Term_instInhabitedTerm’
    by (irule CL_Model_blockFrameCtx_getD >> simp []) >>
  pop_assum SUBST1_TAC >>
  ‘REVERSE ihdoms ++ REVERSE (pdoms ++ fdoms) = REVERSE (pdoms ++ fdoms ++ ihdoms)’ by simp [REVERSE_APPEND] >>
  pop_assum (fn th => SUBST1_TAC th >> qpat_x_assum ‘CL_Semantics_Sat _ _ _’ (assume_tac o REWRITE_RULE [th])) >>
  ‘(\j. rho (j + (rP + nF + nR - 1 - i) + 1)) = (\j. rho (j + (rP + nF + nR - i)))’ by
    (rw [FUN_EQ_THM] >> AP_TERM_TAC >> decide_tac) >>
  pop_assum SUBST1_TAC >>
  qabbrev_tac ‘D = pdoms ++ fdoms ++ ihdoms’ >>
  ‘LENGTH D = rP + nF + nR’ by simp [Abbr ‘D’] >>
  drule_all CL_Semantics_Sat_drop >> disch_then (qspec_then ‘rP + nF + nR - i’ assume_tac) >>
  ‘DROP (rP + nF + nR - i) (REVERSE D) = REVERSE (TAKE i D)’ by
    (‘rP + nF + nR - i = LENGTH D - i’ by simp [] >> pop_assum SUBST1_TAC >>
     irule drop_rev_take >> simp []) >>
  pop_assum (fn th_drop => qpat_x_assum ‘CL_Semantics_Sat _ (DROP _ _) _’ (assume_tac o REWRITE_RULE [th_drop])) >>
  mp_tac (Q.SPECL [‘L’,‘D’,‘i’,‘\j. rho (j + (rP + nF + nR - i))’,‘CL_List_getD D i CL_Term_instInhabitedTerm’] hd_aux) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- decide_tac >>
  impl_tac >- first_assum ACCEPT_TAC >>
  impl_tac >- (qpat_x_assum ‘!l. l < _ ==> _’ (qspec_then ‘i’ mp_tac) >> simp []) >>
  simp []
QED

Theorem mem_app3[local]:
  !(l1:'a list) l2 l3 (P:'a -> bool).
    (!x. MEM x l1 ==> P x) ==> (!x. MEM x l2 ==> P x) ==> (!x. MEM x l3 ==> P x) ==>
    (!x. MEM x (l1 ++ l2 ++ l3) ==> P x)
Proof
  rpt strip_tac >> fs [listTheory.MEM_APPEND] >> res_tac
QED

Theorem fvarTypeD_eq[local]:
  !x. CLT3_Kernel_ExprOps$CL_Expr_fvarTypeD x = CL_Kernel_ExprOps_1$CL_Expr_fvarTypeD x
Proof
  Cases >> simp [CLT3_Kernel_ExprOpsTheory.CL_Expr_fvarTypeD_def, CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def]
QED

(* Lean: ConLeche.Model.blockRuleHlbF_of  Model_Inductives_BlockRecPreRun.lean:1194 *)
Theorem CL_Model_blockRuleHlbF_of:
  !(rP:num) (nF:num) (nR:num) (recTy:CL_Expr) (crest:CL_Expr) (ihTele':CL_Expr) (o1:CL_Expr) (o2:CL_Expr) (o3:CL_Expr) (fvsPref:CL_Expr list) (fvsF:CL_Expr list) (fvsIh:CL_Expr list).
    CL_openPisAtFvars rP recTy 0 = SOME (fvsPref, o1) ==>
    CL_openPisAtFvars nF crest rP = SOME (fvsF, o2) ==>
    CL_openPisAtFvars nR ihTele' (rP + nF) = SOME (fvsIh, o3) ==>
    CL_Expr_looseBVarsBounded 0 recTy ==>
    CL_Expr_looseBVarsBounded 0 crest ==>
    CL_Expr_looseBVarsBounded 0 ihTele' ==>
    (!(x:CL_Expr). MEM x (fvsPref ++ fvsF ++ fvsIh) ==> CL_Expr_looseBVarsBounded 0 (CL_Expr_fvarTypeD x)) /\
    CL_Expr_looseBVarsBounded 0 o3
Proof
  rpt strip_tac >>
  imp_res_tac CL_Verify_openPisAtFvars_bounded >> gvs [MEM_APPEND, fvarTypeD_eq]
QED

(* Lean: ConLeche.Model.openPisAtFvars_typeLeaves  Model_Inductives_BlockRecPreRun.lean:1216 *)
Theorem CL_Model_openPisAtFvars_typeLeaves:
  !(k:num) (e:CL_Expr) (d:num) (fvs:CL_Expr list) (body:CL_Expr).
    CL_openPisAtFvars k e d = SOME (fvs, body) ==>
    (!(x:CL_Expr).
       MEM x fvs ==>
       (!(l:num # CL_Expr).
          MEM l (CL_Expr_fvarLeaves (CL_Expr_fvarTypeD x)) ==> MEM l (CL_Expr_fvarLeaves x)))
Proof
  rpt strip_tac >>
  ‘?q. oEL q fvs = SOME x’ by (fs [oEL_EQ_EL, MEM_EL] >> metis_tac []) >>
  drule CL_openPisAtFvars_index >> disch_then drule >> strip_tac >>
  BasicProvers.VAR_EQ_TAC >> fs [fvarTypeD_eq, CL_Kernel_ExprOps_1Theory.CL_Expr_fvarTypeD_def, CL_Expr_fvarLeaves_def]
QED

(* Lean: ConLeche.Model.blockRuleHcbF_of  Model_Inductives_BlockRecPreRun.lean:1228 *)
Theorem CL_Model_blockRuleHcbF_of:
  !(envT:CL_Env) (rP:num) (nF:num) (nR:num) (recTy:CL_Expr) (crest:CL_Expr) (ihTele':CL_Expr) (o1:CL_Expr) (o2:CL_Expr) (o3:CL_Expr) (fvsPref:CL_Expr list) (fvsF:CL_Expr list) (fvsIh:CL_Expr list).
    CL_openPisAtFvars rP recTy 0 = SOME (fvsPref, o1) ==>
    CL_openPisAtFvars nF crest rP = SOME (fvsF, o2) ==>
    CL_openPisAtFvars nR ihTele' (rP + nF) = SOME (fvsIh, o3) ==>
    CL_Verify_ConstsBound envT recTy ==>
    CL_Verify_ConstsBound envT crest ==>
    CL_Verify_ConstsBound envT ihTele' ==>
    (!(x:CL_Expr). MEM x (fvsPref ++ fvsF ++ fvsIh) ==> CL_Verify_ConstsBound envT x)
Proof
  rpt strip_tac >> imp_res_tac CL_Model_openPisAtFvars_constsBound >> gvs [MEM_APPEND]
QED
