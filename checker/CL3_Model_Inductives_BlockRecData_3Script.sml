Theory CL3_Model_Inductives_BlockRecData_3
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Term_Subst CL_Semantics_Interp_1 CLT_Semantics_Interp CLT_SetTheory_Core CL_Semantics_Kit_1
  CLT_SetTheory_Derive_Graphs CLT_Semantics_WellDenoted CLT_Semantics_Tower_TowerKit CLT_Verify_Denote_VClosed
  CL_Verify_Denote_VClosed_1 CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env CL3_Model_Inductives_BlockRecRule_1
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Semantics_Tower_BlockRecTower_1
  CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4
  CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6 CL3_Model_Inductives_BlockRecLaw_1
  CL3_Model_Inductives_BlockRecLaw_2 CL3_Model_Inductives_BlockRecLaw_3 CL3_Model_Inductives_BlockRecLaw_4
  CL3_Model_Inductives_BlockRecLaw_5 CL3_Model_Inductives_BlockRecLaw_6 CL3_Model_Inductives_BlockRecLaw_7
  CL3_Model_Inductives_BlockRecLaw_8 CL3_Model_Inductives_BlockRecLaw_9 CL3_Model_Inductives_BlockRecLaw_10
  CL3_Model_Inductives_StructRecKit_1 CL3_Model_Inductives_StructRecKit_2 CL3_Semantics_Tower_SumTower_1
  CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4
  CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7
  CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10
  CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13
  CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16
  CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19
  CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22
  CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24 CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.liftDomsK  Model_Inductives_BlockRecData.lean:435 *)
Definition CL_Model_liftDomsK_def:
  (CL_Model_liftDomsK : num -> num -> CL_Term_Term list -> CL_Term_Term list) (KK:num) _ [] = [] /\
  (CL_Model_liftDomsK : num -> num -> CL_Term_Term list -> CL_Term_Term list) (KK:num) (k:num)
    ((D:CL_Term_Term) :: (Ds:CL_Term_Term list)) =
    CL_Term_Term_liftN KK D k :: CL_Model_liftDomsK KK (k + 1) Ds
End

(* Lean: ConLeche.Model.liftDomsK_length  Model_Inductives_BlockRecData.lean:445 *)
Theorem CL_Model_liftDomsK_length:
  !(KK:num) (k:num) (Ds:CL_Term_Term list). LENGTH (CL_Model_liftDomsK KK k Ds) = LENGTH Ds
Proof
  rpt gen_tac >> qid_spec_tac `k` >> Induct_on `Ds` >>
  simp [CL_Model_liftDomsK_def]
QED

(* Lean: ConLeche.Model.liftDomsK_append  Model_Inductives_BlockRecData.lean:453 *)
Theorem CL_Model_liftDomsK_append:
  !(KK:num) (k:num) (Ds:CL_Term_Term list) (Es:CL_Term_Term list).
    CL_Model_liftDomsK KK k (Ds ++ Es) =
      CL_Model_liftDomsK KK k Ds ++ CL_Model_liftDomsK KK (k + LENGTH Ds) Es
Proof
  rpt gen_tac >> qid_spec_tac `Es` >> qid_spec_tac `k` >> Induct_on `Ds` >>
  simp [CL_Model_liftDomsK_def, ADD1, AC ADD_ASSOC ADD_COMM]
QED

(* Lean: ConLeche.Model.interp_liftN_chainFrame  Model_Inductives_BlockRecData.lean:463 *)
Theorem CL_Model_interp_liftN_chainFrame:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (a:num -> 'V) (rho:num -> 'V) (ws:'V list) (e:CL_Term_Term).
       CL_Semantics_interp L (CL_Semantics_consList ws (CL_Semantics_chainFrame KK a rho))
         (CL_Term_Term_liftN KK e (LENGTH ws)) =
         CL_Semantics_interp L (CL_Semantics_consList ws rho) e)
Proof
  rpt strip_tac >>
  simp [CL_Semantics_interp_liftN, CL_Semantics_chainFrame_def] >>
  drule CL_Model_shiftE_consList_ih >>
  disch_then (qspecl_then [`LENGTH ws`,`KK`,`ws`,`MAP a (COUNT_LIST KK)`,`rho`] mp_tac) >>
  simp [LENGTH_COUNT_LIST]
QED

(* Lean: ConLeche.Model.spineFit_liftDomsK  Model_Inductives_BlockRecData.lean:471 *)
Theorem CL_Model_spineFit_liftDomsK:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (a:num -> 'V) (rho:num -> 'V) (Ds:CL_Term_Term list) (ws:'V list) (vs:'V list).
       CL_Semantics_SpineFit L (CL_Semantics_consList ws (CL_Semantics_chainFrame KK a rho))
         (CL_Model_liftDomsK KK (LENGTH ws) Ds)
         vs <=>
         CL_Semantics_SpineFit L (CL_Semantics_consList ws rho) Ds vs)
Proof
  gen_tac >> disch_tac >> ntac 3 gen_tac >> Induct_on `Ds`
  >- (rpt gen_tac >> Cases_on `vs` >> simp [CL_Model_liftDomsK_def, CL_Semantics_SpineFit_def]) >>
  rpt gen_tac >> Cases_on `vs` >>
  simp [CL_Model_liftDomsK_def, CL_Semantics_SpineFit_def, CL_Model_interp_liftN_chainFrame] >>
  first_x_assum (qspecl_then [`ws ++ [h']`,`t`] mp_tac) >>
  simp [CL_Semantics_consList_append, CL_Semantics_consList_cons, CL_Semantics_consList_nil]
QED

(* Lean: ConLeche.Model.blockRuleDataAt_of_base  Model_Inductives_BlockRecData.lean:488 *)
Theorem CL_Model_blockRuleDataAt_of_base:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (rP:num) (nP:num) (a:num -> 'V) (rho:num -> 'V) (pdoms0:CL_Term_Term list) (fdoms0:CL_Term_Term list) (es0:CL_Term_Term list) (ihs:CL_Term_Term list) (mk0:CL_Term_Term) (Rb0:CL_Term_Term) (xs:CL_Term_Term list) (ys:CL_Term_Term list) (Ca:CL_Term_Term) (Ra:CL_Term_Term).
       LENGTH pdoms0 = rP ==>
       CL_Semantics_SpineFit L rho (pdoms0 ++ fdoms0)
         (MAP (CL_Semantics_interp L rho) (TAKE rP xs) ++ MAP (CL_Semantics_interp L rho) (DROP nP ys)) ==>
       MAP
         (CL_Semantics_interp L
            (CL_Semantics_consList
               (MAP (CL_Semantics_interp L rho) (TAKE rP xs) ++
                  MAP (CL_Semantics_interp L rho) (DROP nP ys))
               rho))
         es0 =
         MAP (CL_Semantics_interp L rho) (DROP rP xs) ==>
       CL_Semantics_interp L
         (CL_Semantics_consList
            (MAP (CL_Semantics_interp L rho) (TAKE rP xs) ++ MAP (CL_Semantics_interp L rho) (DROP nP ys))
            rho)
         mk0 =
         CL_Semantics_interp L rho (CL_Term_Term_mkAppN Ca ys) ==>
       CL_Semantics_interp L rho (CL_Term_Term_mkAppN Ra (TAKE rP xs ++ DROP nP ys)) =
         CL_Semantics_interp L
           (CL_Semantics_consList
              (MAP (CL_Semantics_interp L (CL_Model_blockRuleFrame L KK a rho rP nP xs ys)) ihs)
              (CL_Semantics_consList
                 (MAP (CL_Semantics_interp L rho) (TAKE rP xs) ++
                    MAP (CL_Semantics_interp L rho) (DROP nP ys))
                 rho))
           Rb0 ==>
       CL_Model_BlockRuleDataAt L KK a (CL_Model_liftDomsK KK 0 pdoms0) (CL_Model_liftDomsK KK rP fdoms0)
         (MAP (\(e:CL_Term_Term). CL_Term_Term_liftN KK e (LENGTH pdoms0 + LENGTH fdoms0)) es0)
         (CL_Term_Term_liftN KK mk0 (LENGTH pdoms0 + LENGTH fdoms0))
         ihs
         (CL_Term_Term_liftN KK Rb0 (LENGTH pdoms0 + LENGTH fdoms0 + LENGTH ihs))
         rho
         rP
         nP
         xs
         ys
         Ca
         Ra)
Proof
  rpt strip_tac >>
  qabbrev_tac `ws = MAP (CL_Semantics_interp L rho) (TAKE rP xs) ++
                    MAP (CL_Semantics_interp L rho) (DROP nP ys)` >>
  qabbrev_tac `fr = CL_Model_blockRuleFrame L KK a rho rP nP xs ys` >>
  qabbrev_tac `iv = MAP (CL_Semantics_interp L fr) ihs` >>
  `LENGTH ws = LENGTH pdoms0 + LENGTH fdoms0` by
    (drule_then (drule_then mp_tac) CL_Semantics_SpineFit_length_eq >> simp []) >>
  `fr = CL_Semantics_consList ws (CL_Semantics_chainFrame KK a rho)` by
    simp [Abbr `fr`, Abbr `ws`, CL_Model_blockRuleFrame_def] >>
  (`!e. CL_Semantics_interp L fr
       (CL_Term_Term_liftN KK e (LENGTH pdoms0 + LENGTH fdoms0)) =
     CL_Semantics_interp L (CL_Semantics_consList ws rho) e`) by
    (pop_assum SUBST1_TAC >>
     qpat_x_assum `LENGTH ws = _` (ONCE_REWRITE_TAC o single o SYM) >>
     simp [CL_Model_interp_liftN_chainFrame]) >>
  `LENGTH iv = LENGTH ihs` by simp [Abbr `iv`] >>
  `CL_Semantics_interp L (CL_Semantics_consList iv fr)
       (CL_Term_Term_liftN KK Rb0 (LENGTH pdoms0 + LENGTH fdoms0 + LENGTH ihs)) =
     CL_Semantics_interp L (CL_Semantics_consList iv (CL_Semantics_consList ws rho)) Rb0` by
    (qpat_x_assum `fr = _` (fn th => ONCE_REWRITE_TAC [th]) >>
     qpat_x_assum `LENGTH ws = _` (ONCE_REWRITE_TAC o single o SYM) >>
     qpat_x_assum `LENGTH iv = _` (ONCE_REWRITE_TAC o single o SYM) >>
     ONCE_REWRITE_TAC [GSYM CL_Semantics_consList_append, GSYM LENGTH_APPEND] >>
     simp [CL_Model_interp_liftN_chainFrame]) >>
  `CL_Model_liftDomsK KK 0 (pdoms0 ++ fdoms0) =
     CL_Model_liftDomsK KK 0 pdoms0 ++ CL_Model_liftDomsK KK rP fdoms0` by
    simp [CL_Model_liftDomsK_append] >>
  `CL_Semantics_SpineFit L (CL_Semantics_chainFrame KK a rho)
      (CL_Model_liftDomsK KK 0 (pdoms0 ++ fdoms0)) ws` by
    (drule CL_Model_spineFit_liftDomsK >>
     disch_then (qspecl_then [`KK`,`a`,`rho`,`pdoms0 ++ fdoms0`,`[]`,`ws`] mp_tac) >>
     simp [CL_Semantics_consList_def]) >>
  `(CL_Semantics_interp L fr o
       (\e. CL_Term_Term_liftN KK e (LENGTH pdoms0 + LENGTH fdoms0))) =
     CL_Semantics_interp L (CL_Semantics_consList ws rho)` by
    simp [FUN_EQ_THM, combinTheory.o_DEF] >>
  gvs [CL_Model_BlockRuleDataAt_def, CL_Model_liftDomsK_length, MAP_MAP_o]
QED

(* Lean: ConLeche.Model.interp_mkAppN_mkLamsAV  Model_Inductives_BlockRecData.lean:561 *)
Theorem CL_Model_interp_mkAppN_mkLamsAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(lds:CL_Term_Term list) (b:CL_Term_Term) (Ra:CL_Term_Term) (rho:num -> 'V) (args:CL_Term_Term list).
       Ra = CL_Semantics_mkLamsAV lds b ==>
       CL_Semantics_WellDenoted L rho Ra ==>
       CL_Semantics_SpineFit L rho lds (MAP (CL_Semantics_interp L rho) args) ==>
       CL_Semantics_interp L rho (CL_Term_Term_mkAppN Ra args) =
         CL_Semantics_interp L (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) args) rho) b)
Proof
  rpt strip_tac >>
  gvs [CL_Semantics_interp_mkAppN, CL_Semantics_foldl_app_map] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule CL_Model_mkLamsAV_fold_graded >> simp []
QED

(* Lean: ConLeche.Model.blockRuleHRa_val  Model_Inductives_BlockRecData.lean:572 *)
Theorem CL_Model_blockRuleHRa_val:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Ra:CL_Term_Term) (Rb0:CL_Term_Term) (A:CL_Term_Term) (lds:CL_Term_Term list) (xs:CL_Term_Term list) (ys:CL_Term_Term list) (rP:num) (nP:num) (ihvals:'V list).
       Ra = CL_Semantics_mkLamsAV lds A ==>
       CL_Semantics_WellDenoted L rho Ra ==>
       CL_Semantics_SpineFit L rho lds
         (MAP (CL_Semantics_interp L rho) (TAKE rP xs) ++ MAP (CL_Semantics_interp L rho) (DROP nP ys)) ==>
       CL_Semantics_interp L
         (CL_Semantics_consList
            (MAP (CL_Semantics_interp L rho) (TAKE rP xs) ++ MAP (CL_Semantics_interp L rho) (DROP nP ys))
            rho)
         A =
         CL_Semantics_interp L
           (CL_Semantics_consList ihvals
              (CL_Semantics_consList
                 (MAP (CL_Semantics_interp L rho) (TAKE rP xs) ++
                    MAP (CL_Semantics_interp L rho) (DROP nP ys))
                 rho))
           Rb0 ==>
       CL_Semantics_interp L rho (CL_Term_Term_mkAppN Ra (TAKE rP xs ++ DROP nP ys)) =
         CL_Semantics_interp L
           (CL_Semantics_consList ihvals
              (CL_Semantics_consList
                 (MAP (CL_Semantics_interp L rho) (TAKE rP xs) ++
                    MAP (CL_Semantics_interp L rho) (DROP nP ys))
                 rho))
           Rb0)
Proof
  rpt strip_tac >>
  `CL_Semantics_interp L rho (CL_Term_Term_mkAppN Ra (TAKE rP xs ++ DROP nP ys)) =
    CL_Semantics_interp L
      (CL_Semantics_consList (MAP (CL_Semantics_interp L rho) (TAKE rP xs ++ DROP nP ys)) rho) A` by
    (irule CL_Model_interp_mkAppN_mkLamsAV >> simp [MAP_APPEND] >> metis_tac []) >>
  fs [MAP_APPEND]
QED

(* Lean: ConLeche.Model.domsBelow_liftDomsK  Model_Inductives_BlockRecData.lean:604 *)
Theorem CL_Model_domsBelow_liftDomsK:
  !(KK:num) (Ds:CL_Term_Term list) (k:num).
    CL_Semantics_DomsBelow k Ds ==> CL_Semantics_DomsBelow (KK + k) (CL_Model_liftDomsK KK k Ds)
Proof
  gen_tac >> Induct_on `Ds` >>
  simp [CL_Model_liftDomsK_def, CL_Semantics_DomsBelow_def] >>
  rpt strip_tac
  >- (`KK + k = k + KK` by simp [ADD_COMM] >>
      pop_assum SUBST1_TAC >> irule CL_Semantics_VExprAux_bvarsBelow_liftN >> first_assum ACCEPT_TAC) >>
  `KK + k + 1 = KK + (k + 1)` by simp [ADD_ASSOC] >>
  pop_assum SUBST1_TAC >> first_x_assum irule >> first_assum ACCEPT_TAC
QED

(* Lean: ConLeche.Model.blockIotaEqsAV  Model_Inductives_BlockRecData.lean:617 *)
Definition CL_Model_blockIotaEqsAV_def:
  (CL_Model_blockIotaEqsAV : num -> (num -> num) -> (num -> CL_Term_Term list) -> (num -> num -> CL_Term_Term list) -> (num -> num -> CL_Term_Term list) -> (num -> num -> CL_Term_Term list) -> (num -> num -> CL_Term_Term) -> (num -> num -> CL_Term_Term) -> CL_Term_Term list)
    (KK:num)
    (nCt:num -> num)
    (pdoms0:num -> CL_Term_Term list)
    (fdoms0:num -> num -> CL_Term_Term list)
    (es0:num -> num -> CL_Term_Term list)
    (ihs:num -> num -> CL_Term_Term list)
    (mk0:num -> num -> CL_Term_Term)
    (Rb0:num -> num -> CL_Term_Term) =
    CL_Semantics_iotaEqsAV KK nCt (\(c:num). CL_Model_liftDomsK KK 0 (pdoms0 c))
      (\(c:num) (j:num). CL_Model_liftDomsK KK (LENGTH (pdoms0 c)) (fdoms0 c j))
      (\(c:num) (j:num).
         MAP (\(e:CL_Term_Term). CL_Term_Term_liftN KK e (LENGTH (pdoms0 c) + LENGTH (fdoms0 c j)))
           (es0 c j))
      (\(c:num) (j:num). CL_Term_Term_liftN KK (mk0 c j) (LENGTH (pdoms0 c) + LENGTH (fdoms0 c j)))
      ihs
      (\(c:num) (j:num).
         CL_Term_Term_liftN KK (Rb0 c j) (LENGTH (pdoms0 c) + LENGTH (fdoms0 c j) + LENGTH (ihs c j)))
End

(* Lean: ConLeche.Model.bvarsBelow_blockIotaEqsAV  Model_Inductives_BlockRecData.lean:635 *)
Theorem CL_Model_bvarsBelow_blockIotaEqsAV:
  !(KK:num) (nCt:num -> num) (pdoms0:num -> CL_Term_Term list) (fdoms0:num -> num -> CL_Term_Term list) (es0:num -> num -> CL_Term_Term list) (ihs:num -> num -> CL_Term_Term list) (mk0:num -> num -> CL_Term_Term) (Rb0:num -> num -> CL_Term_Term).
    (!(c:num). c < KK ==> CL_Semantics_DomsBelow 0 (pdoms0 c)) ==>
    (!(c:num). c < KK ==> (!(j:num). j < nCt c ==> CL_Semantics_DomsBelow (LENGTH (pdoms0 c)) (fdoms0 c j))) ==>
    (!(c:num).
       c < KK ==>
       (!(j:num).
          j < nCt c ==>
          (!(e:CL_Term_Term).
             MEM e (es0 c j) ==> CL_Term_Term_bvarsBelow (LENGTH (pdoms0 c) + LENGTH (fdoms0 c j)) e))) ==>
    (!(c:num).
       c < KK ==>
       (!(j:num). j < nCt c ==> CL_Term_Term_bvarsBelow (LENGTH (pdoms0 c) + LENGTH (fdoms0 c j)) (mk0 c j))) ==>
    (!(c:num).
       c < KK ==>
       (!(j:num).
          j < nCt c ==>
          (!(v:CL_Term_Term).
             MEM v (ihs c j) ==> CL_Term_Term_bvarsBelow (KK + LENGTH (pdoms0 c) + LENGTH (fdoms0 c j)) v))) ==>
    (!(c:num).
       c < KK ==>
       (!(j:num).
          j < nCt c ==>
          CL_Term_Term_bvarsBelow (LENGTH (pdoms0 c) + LENGTH (fdoms0 c j) + LENGTH (ihs c j)) (Rb0 c j))) ==>
    (!(e:CL_Term_Term).
       MEM e (CL_Model_blockIotaEqsAV KK nCt pdoms0 fdoms0 es0 ihs mk0 Rb0) ==> CL_Term_Term_bvarsBelow KK e)
Proof
  ntac 8 gen_tac >> ntac 6 disch_tac >>
  simp [CL_Model_blockIotaEqsAV_def] >>
  ho_match_mp_tac CL_Semantics_forall_iotaEqsAV >> rpt strip_tac >>
  `CL_Semantics_DomsBelow (KK + 0) (CL_Model_liftDomsK KK 0 (pdoms0 c))` by
    (irule CL_Model_domsBelow_liftDomsK >> metis_tac []) >>
  (`!d e. CL_Term_Term_bvarsBelow d e ==>
          CL_Term_Term_bvarsBelow (KK + d) (CL_Term_Term_liftN KK e d)`) by
    (rpt strip_tac >> ONCE_REWRITE_TAC [ADD_COMM] >>
     irule CL_Semantics_VExprAux_bvarsBelow_liftN >> simp []) >>
  irule CL_Model_bvarsBelow_iotaEqAV >>
  conj_tac >- simp [] >> conj_tac >- fs [] >>
  qexistsl_tac [`LENGTH (fdoms0 c j)`,`LENGTH (pdoms0 c)`] >>
  fs [CL_Model_liftDomsK_length, MEM_MAP] >>
  rpt conj_tac >> rpt strip_tac >> gvs [] >>
  TRY (irule CL_Model_domsBelow_liftDomsK) >> metis_tac []
QED

(* Lean: ConLeche.Model.blockRecEqs  Model_Inductives_BlockRecData.lean:689 *)
Definition CL_Model_blockRecEqs_def:
  (CL_Model_blockRecEqs : (num -> num) -> (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> ((CL_Name -> num) -> num -> CL_Term_Term list) -> ((CL_Name -> num) -> num -> num -> CL_Term_Term list) -> ((CL_Name -> num) -> num -> num -> CL_Term_Term list) -> ((CL_Name -> num) -> num -> num -> CL_Term_Term list) -> ((CL_Name -> num) -> num -> num -> CL_Term_Term) -> ((CL_Name -> num) -> num -> num -> CL_Term_Term) -> (CL_Name -> num) -> CL_Term_Term list)
    (nCt:num -> num)
    (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list)
    (pdoms0:(CL_Name -> num) -> num -> CL_Term_Term list)
    (fdoms0:(CL_Name -> num) -> num -> num -> CL_Term_Term list)
    (es0:(CL_Name -> num) -> num -> num -> CL_Term_Term list)
    (ihs:(CL_Name -> num) -> num -> num -> CL_Term_Term list)
    (mk0:(CL_Name -> num) -> num -> num -> CL_Term_Term)
    (Rb0:(CL_Name -> num) -> num -> num -> CL_Term_Term)
    (psi:CL_Name -> num) =
    CL_Model_blockIotaEqsAV (LENGTH rs) nCt (pdoms0 psi) (fdoms0 psi) (es0 psi) (ihs psi) (mk0 psi)
      (Rb0 psi)
End
