Theory CL3_Model_Inductives_BlockRecLaw_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Env_EnvModel
  CLT_Model_Env_Laws CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted
  CLT_SetTheory_Core CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pt CLT_Term_Syntax CLT_Verify_Denote
  CLT_Verify_Denote_OpenVars CLT_Verify_Level CLT3_Kernel_Env CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CL3_Model_Inductives_BlockStageRec_1 CL3_Model_Inductives_BlockStageRec_2
  CL3_Model_Inductives_BlockStageRec_3 CL3_Model_Inductives_BlockStageRec_4
  CL3_Model_Inductives_BlockStageRec_5 CL3_Model_Inductives_BlockStageRec_6 CL3_Semantics_Tower_BlockRecTower_1
  CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4
  CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2
  CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4 CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3
  CL3_Model_Inductives_BlockRecMem_4 CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2
  CL3_Verify_Inductives_RecStage_3 CL3_Model_Inductives_StructEntryKit_1 CL3_Model_Inductives_StructEntryKit_2
  CL3_Model_Inductives_StructEntryKit_3 CL3_Model_Inductives_StructEntryKit_4
  CL3_Model_Inductives_StructEntryKit_5 CL3_Model_Inductives_StructEntryKit_6
  CL3_Model_Inductives_StructEntryKit_7 CL3_Model_Inductives_StructEntryKit_8
  CL3_Model_Inductives_StructEntryKit_9 CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2
  CL3_Model_Inductives_FixKit_3 CL3_Model_Inductives_FixKit_5 CL3_Model_Inductives_FixKit_6
  CL3_Model_Inductives_FixKit_7 CL3_Model_Inductives_FixKit_8 CL3_Model_Inductives_FixKit_9
  CL3_Model_Inductives_FixKit_10 CL3_Model_Inductives_FixKit_11 CL3_Model_Inductives_FixKit_12
  CL3_Model_Inductives_FixKit_13 CL3_Model_Inductives_FixKit_14 CL3_Model_Inductives_FixKit_15
  CL3_Model_Inductives_FixKit_16 CL3_Model_Inductives_FixKit_17 CL3_Model_Inductives_FixKit_18
  CL3_Model_Rules_DefEqSoundKit_1 CL3_Model_Inductives_BlockRecLaw_1 CL3_Model_Inductives_BlockRecLaw_2
  CL3_Model_Inductives_BlockRecLaw_3 CL3_Model_Inductives_BlockRecLaw_4 CL3_Model_Inductives_BlockRecLaw_5
  CL3_Model_Inductives_BlockRecLaw_6 CL3_Model_Inductives_BlockRecLaw_7 CL3_Semantics_Interp_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());
fun apply_instantiated th (asl,w) =
  let val (premises, result) = strip_imp (concl th)
  in if aconv result w then
       (map (fn premise => (asl,premise)) premises,
        fn proofs => List.foldl (fn (proof,rule) => MP rule proof) th proofs)
     else NO_TAC (asl,w)
  end;

(* Lean: ConLeche.Model.blockRecRuleEq_of_iota  Model_Inductives_BlockRecLaw.lean:521 *)
Theorem CL_Model_blockRecRuleEq_of_iota:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (sigma':num -> 'V) (R:'V) (rP:num) (nP:num) (es:CL_Term_Term list) (ihs:CL_Term_Term list) (xs:CL_Term_Term list) (ys:CL_Term_Term list) (mk:CL_Term_Term) (L1:CL_Term_Term) (Ca:CL_Term_Term) (Ra:CL_Term_Term) (Rb:CL_Term_Term).
       CL_Semantics_interp L rho L1 = R ==>
       FOLDL (CL_SetTheory_app L) R
         (MAP (CL_Semantics_interp L rho) (TAKE rP xs) ++ MAP (CL_Semantics_interp L sigma') (es ++ [mk])) =
         CL_Semantics_interp L (CL_Semantics_consList (MAP (CL_Semantics_interp L sigma') ihs) sigma') Rb ==>
       MAP (CL_Semantics_interp L sigma') es = MAP (CL_Semantics_interp L rho) (DROP rP xs) ==>
       CL_Semantics_interp L sigma' mk = CL_Semantics_interp L rho (CL_Term_Term_mkAppN Ca ys) ==>
       CL_Semantics_interp L rho (CL_Term_Term_mkAppN Ra (TAKE rP xs ++ DROP nP ys)) =
         CL_Semantics_interp L (CL_Semantics_consList (MAP (CL_Semantics_interp L sigma') ihs) sigma') Rb ==>
       CL_Semantics_interp L rho (CL_Term_Term_mkAppN L1 (xs ++ [CL_Term_Term_mkAppN Ca ys])) =
         CL_Semantics_interp L rho (CL_Term_Term_mkAppN Ra (TAKE rP xs ++ DROP nP ys)))
Proof
  rpt strip_tac
  >> ‘MAP (CL_Semantics_interp L rho) (xs ++ [CL_Term_Term_mkAppN Ca ys]) =
      MAP (CL_Semantics_interp L rho) (TAKE rP xs) ++
      MAP (CL_Semantics_interp L sigma') (es ++ [mk])’ by
     (asm_simp_tac bool_ss [MAP_APPEND, MAP, APPEND_ASSOC]
      >> REWRITE_TAC [GSYM MAP_APPEND, TAKE_DROP])
  >> drule_then (fn th => CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [th])))
       CL_Semantics_interp_mkAppN_foldl
  >> asm_rewrite_tac []
QED

(* Lean: ConLeche.Model.BlockIotaAt  Model_Inductives_BlockRecLaw.lean:550 *)
Definition CL_Model_BlockIotaAt_def:
  (CL_Model_BlockIotaAt : 'V CL_SetTheory_ops -> num -> num -> (num -> CL_Term_Term) -> CL_Term_Term list -> CL_Term_Term list -> CL_Term_Term list -> CL_Term_Term -> CL_Term_Term list -> CL_Term_Term -> (num -> 'V) -> bool)
    (L:'V CL_SetTheory_ops)
    (KK:num)
    (c:num)
    (leaf:num -> CL_Term_Term)
    (pdoms:CL_Term_Term list)
    (fdoms:CL_Term_Term list)
    (es:CL_Term_Term list)
    (mk:CL_Term_Term)
    (ihs:CL_Term_Term list)
    (Rb:CL_Term_Term)
    (rho:num -> 'V) <=>
    ?(a:num -> 'V).
      (!(c':num). c' < KK ==> CL_Semantics_interp L rho (leaf c') = a c') /\
      (!(xs:'V list) (fs:'V list).
         LENGTH xs = LENGTH pdoms ==>
         CL_Semantics_SpineFit L (CL_Semantics_chainFrame KK a rho) (pdoms ++ fdoms) (xs ++ fs) ==>
         FOLDL (CL_SetTheory_app L) (a c)
           (xs ++
              MAP
                (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK a rho)))
                (es ++ [mk])) =
           CL_Semantics_interp L
             (CL_Semantics_consList
                (MAP
                   (CL_Semantics_interp L
                      (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK a rho)))
                   ihs)
                (CL_Semantics_consList (xs ++ fs) (CL_Semantics_chainFrame KK a rho)))
             Rb)
End

(* Lean: ConLeche.Model.blockIotaAt_of_pre  Model_Inductives_BlockRecLaw.lean:566 *)
Theorem CL_Model_blockIotaAt_of_pre:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(s:num) (KK:num) (c:num) (j:num) (RecTy:num -> CL_Term_Term) (nCt:num -> num) (pdoms:num -> CL_Term_Term list) (fdoms:num -> num -> CL_Term_Term list) (es:num -> num -> CL_Term_Term list) (mk:num -> num -> CL_Term_Term) (ihs:num -> num -> CL_Term_Term list) (Rb:num -> num -> CL_Term_Term) (rho:num -> 'V).
       CL_Semantics_BlockRecPre L s KK RecTy (CL_Semantics_iotaEqsAV KK nCt pdoms fdoms es mk ihs Rb) rho ==>
       c < KK ==>
       j < nCt c ==>
       CL_Model_BlockIotaAt L KK c
         (CL_Semantics_blockRecAV s KK RecTy (CL_Semantics_iotaEqsAV KK nCt pdoms fdoms es mk ihs Rb))
         (pdoms c)
         (fdoms c j)
         (es c j)
         (mk c j)
         (ihs c j)
         (Rb c j)
         rho)
Proof
  rpt strip_tac
  >> drule_then (drule_then strip_assume_tac) CL_Semantics_blockRecAV_iota
  >> rw [CL_Model_BlockIotaAt_def]
  >> qexists_tac ‘a’
  >> conj_tac
  >- (rpt strip_tac >> first_x_assum drule >> simp [])
  >> rpt strip_tac
  >> qpat_x_assum ‘!c. c < KK ==> !j. _’ (qspecl_then [‘c’] mp_tac)
  >> simp []
  >> disch_then (qspec_then ‘j’ mp_tac)
  >> simp []
  >> disch_then (qspecl_then [‘xs’, ‘fs’] mp_tac)
  >> simp []
QED

(* Lean: ConLeche.Model.blockRuleFrame  Model_Inductives_BlockRecLaw.lean:595 *)
Definition CL_Model_blockRuleFrame_def:
  (CL_Model_blockRuleFrame : 'V CL_SetTheory_ops -> num -> (num -> 'V) -> (num -> 'V) -> num -> num -> CL_Term_Term list -> CL_Term_Term list -> num -> 'V)
    (L:'V CL_SetTheory_ops)
    (KK:num)
    (a:num -> 'V)
    (rho:num -> 'V)
    (rP:num)
    (nP:num)
    (xs:CL_Term_Term list)
    (ys:CL_Term_Term list) =
    CL_Semantics_consList
      (MAP (CL_Semantics_interp L rho) (TAKE rP xs) ++ MAP (CL_Semantics_interp L rho) (DROP nP ys))
      (CL_Semantics_chainFrame KK a rho)
End

(* Lean: ConLeche.Model.BlockRuleDataAt  Model_Inductives_BlockRecLaw.lean:602 *)
Definition CL_Model_BlockRuleDataAt_def:
  (CL_Model_BlockRuleDataAt : 'V CL_SetTheory_ops -> num -> (num -> 'V) -> CL_Term_Term list -> CL_Term_Term list -> CL_Term_Term list -> CL_Term_Term -> CL_Term_Term list -> CL_Term_Term -> (num -> 'V) -> num -> num -> CL_Term_Term list -> CL_Term_Term list -> CL_Term_Term -> CL_Term_Term -> bool)
    (L:'V CL_SetTheory_ops)
    (KK:num)
    (a:num -> 'V)
    (pdoms:CL_Term_Term list)
    (fdoms:CL_Term_Term list)
    (es:CL_Term_Term list)
    (mk:CL_Term_Term)
    (ihs:CL_Term_Term list)
    (Rb:CL_Term_Term)
    (rho:num -> 'V)
    (rP:num)
    (nP:num)
    (xs:CL_Term_Term list)
    (ys:CL_Term_Term list)
    (Ca:CL_Term_Term)
    (Ra:CL_Term_Term) <=>
    LENGTH pdoms = rP /\
    CL_Semantics_SpineFit L (CL_Semantics_chainFrame KK a rho) (pdoms ++ fdoms)
      (MAP (CL_Semantics_interp L rho) (TAKE rP xs) ++ MAP (CL_Semantics_interp L rho) (DROP nP ys)) /\
    MAP (CL_Semantics_interp L (CL_Model_blockRuleFrame L KK a rho rP nP xs ys)) es =
      MAP (CL_Semantics_interp L rho) (DROP rP xs) /\
    CL_Semantics_interp L (CL_Model_blockRuleFrame L KK a rho rP nP xs ys) mk =
      CL_Semantics_interp L rho (CL_Term_Term_mkAppN Ca ys) /\
    CL_Semantics_interp L rho (CL_Term_Term_mkAppN Ra (TAKE rP xs ++ DROP nP ys)) =
      CL_Semantics_interp L
        (CL_Semantics_consList
           (MAP (CL_Semantics_interp L (CL_Model_blockRuleFrame L KK a rho rP nP xs ys)) ihs)
           (CL_Model_blockRuleFrame L KK a rho rP nP xs ys))
        Rb
End

(* Lean: ConLeche.Model.blockRecRuleEq_of_data  Model_Inductives_BlockRecLaw.lean:616 *)
Theorem CL_Model_blockRecRuleEq_of_data:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(KK:num) (c:num) (leaf:num -> CL_Term_Term) (pdoms:CL_Term_Term list) (fdoms:CL_Term_Term list) (es:CL_Term_Term list) (ihs:CL_Term_Term list) (mk:CL_Term_Term) (Rb:CL_Term_Term) (rho:num -> 'V).
       CL_Model_BlockIotaAt L KK c leaf pdoms fdoms es mk ihs Rb rho ==>
       c < KK ==>
       (!(rP:num) (nP:num) (xs:CL_Term_Term list) (ys:CL_Term_Term list) (Ca:CL_Term_Term) (Ra:CL_Term_Term).
          rP <= LENGTH xs ==>
          (!(a:num -> 'V).
             (!(c':num). c' < KK ==> CL_Semantics_interp L rho (leaf c') = a c') ==>
             CL_Model_BlockRuleDataAt L KK a pdoms fdoms es mk ihs Rb rho rP nP xs ys Ca Ra) ==>
          CL_Semantics_interp L rho (CL_Term_Term_mkAppN (leaf c) (xs ++ [CL_Term_Term_mkAppN Ca ys])) =
            CL_Semantics_interp L rho (CL_Term_Term_mkAppN Ra (TAKE rP xs ++ DROP nP ys))))
Proof
  rpt strip_tac
  >> fs [CL_Model_BlockIotaAt_def]
  >> qpat_x_assum ‘!a. _ ==> CL_Model_BlockRuleDataAt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _’
       (qspec_then ‘a’ mp_tac)
  >> impl_tac >- first_assum ACCEPT_TAC
  >> rewrite_tac [CL_Model_BlockRuleDataAt_def, CL_Model_blockRuleFrame_def]
  >> strip_tac
  >> qpat_x_assum ‘!xs fs. LENGTH xs = LENGTH pdoms ==> _’
       (qspecl_then [‘MAP (CL_Semantics_interp L rho) (TAKE rP xs)’,
                      ‘MAP (CL_Semantics_interp L rho) (DROP nP ys)’] mp_tac)
  >> impl_tac >- simp [LENGTH_TAKE_EQ]
  >> impl_tac >- first_assum ACCEPT_TAC
  >> disch_tac
  >> drule_then (qspecl_then [‘rho’,
         ‘CL_Semantics_consList
            (MAP (CL_Semantics_interp L rho) (TAKE rP xs) ++
             MAP (CL_Semantics_interp L rho) (DROP nP ys))
            (CL_Semantics_chainFrame KK a rho)’,
         ‘a c’, ‘rP’, ‘nP’, ‘es’, ‘ihs’, ‘xs’, ‘ys’, ‘mk’, ‘leaf c’, ‘Ca’, ‘Ra’, ‘Rb’] apply_instantiated)
       CL_Model_blockRecRuleEq_of_iota
  >> rpt conj_tac
  >> TRY (first_assum ACCEPT_TAC)
  >> fs []
  >> metis_tac []
QED

(* Lean: ConLeche.Model.RecRulePinsOk  Model_Inductives_BlockRecLaw.lean:650 *)
Definition CL_Model_RecRulePinsOk_def:
  (CL_Model_RecRulePinsOk : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_ConstantVal -> num -> CL_RecRule -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (cv:CL_ConstantVal)
    (rP:num)
    (rl:CL_RecRule) <=>
    !(us:CL_Level list).
      LENGTH us = LENGTH cv.levelParams ==>
      (!(lvls:CL_Level list) (pins:CL_Expr list).
         rl.fire = CL_RecRuleFire_nested lvls pins ==>
         (!(i:num).
            i < LENGTH pins ==>
            (?(vpa:CL_Term_Term).
               CL_Verify_denote m3 env phi rP
                 (CL_Verify_openRev 0 rP
                    (CL_Expr_instantiateLevelParams cv.levelParams us
                       (CL_List_getD pins i CL_instInhabitedExpr))) =
                 SOME vpa /\
               (!(rho:num -> 'V) (zs:CL_Term_Term list) (TVa:CL_Term_Term) (restR:CL_Term_Term).
                  LENGTH zs = rP ==>
                  (!(z:CL_Term_Term). MEM z zs ==> CL_Semantics_WellDenoted L rho z) ==>
                  CL_Verify_denote m3 env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) =
                    SOME TVa ==>
                  CL_Model_TeleFitPA L rho TVa zs restR ==>
                  CL_Semantics_WellDenoted L rho (CL_Term_Term_instRevChain zs vpa)))))
End

(* Lean: ConLeche.Model.RecRuleMain  Model_Inductives_BlockRecLaw.lean:681 *)
Definition CL_Model_RecRuleMain_def:
  (CL_Model_RecRuleMain : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_Name -> CL_ConstantVal -> num -> num -> CL_RecRule -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (n:CL_Name)
    (cv:CL_ConstantVal)
    (mI:num)
    (rP:num)
    (rl:CL_RecRule) <=>
    !(us:CL_Level list).
      LENGTH us = LENGTH cv.levelParams ==>
      (?(Ra:CL_Term_Term).
         CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us rl.rhs) = SOME Ra /\
         (!(rho:num -> 'V). CL_Semantics_WellDenoted L rho Ra) /\
         (!(lvls:CL_Level list) (pins:CL_Expr list).
            rl.fire = CL_RecRuleFire_nested lvls pins ==>
            (!(i:num).
               i < LENGTH pins ==>
               (?(vpa:CL_Term_Term).
                  CL_Verify_denote m env phi rP
                    (CL_Verify_openRev 0 rP
                       (CL_Expr_instantiateLevelParams cv.levelParams us
                          (CL_List_getD pins i CL_instInhabitedExpr))) =
                    SOME vpa /\
                  (!(rho:num -> 'V) (zs:CL_Term_Term list) (TVa:CL_Term_Term) (restR:CL_Term_Term).
                     LENGTH zs = rP ==>
                     (!(z:CL_Term_Term). MEM z zs ==> CL_Semantics_WellDenoted L rho z) ==>
                     CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) =
                       SOME TVa ==>
                     CL_Model_TeleFitPA L rho TVa zs restR ==>
                     CL_Semantics_WellDenoted L rho (CL_Term_Term_instRevChain zs vpa))))) /\
         (!(cvj:CL_ConstantVal) (cnP:num) (cnF:num) (iT:CL_Name).
            CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) ==>
            (!(usj:CL_Level list) (rho:num -> 'V) (xs:CL_Term_Term list) (ys:CL_Term_Term list) (TVa:CL_Term_Term) (TVja:CL_Term_Term) (restR:CL_Term_Term) (restC:CL_Term_Term).
               LENGTH xs = mI ==>
               LENGTH ys = cnP + rl.nfields ==>
               LENGTH usj = LENGTH cvj.levelParams ==>
               CL_Level_substFn phi cvj.levelParams usj =
                 CL_Level_substFn phi cvj.levelParams
                   (FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP)) ==>
               (!(y:CL_Term_Term). MEM y ys ==> CL_Semantics_WellDenoted L rho y) ==>
               (CL_Semantics_interp L rho
                  (CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys) =
                  CL_SetTheory_pt L ==>
                CL_Model_IotaIndexPin L rho restC cnP mI rP xs) ==>
               CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) =
                 SOME TVa ==>
               CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type) =
                 SOME TVja ==>
               CL_Model_TeleFitPA L rho TVa
                 (xs ++ [CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys])
                 restR ==>
               CL_Model_TeleFitPA L rho TVja ys restC ==>
               CL_Semantics_interp L rho
                 (CL_Term_Term_mkAppN (m n (CL_Level_substFn phi cv.levelParams us))
                    (xs ++ [CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys])) =
                 CL_Semantics_interp L rho (CL_Term_Term_mkAppN Ra (TAKE rP xs ++ DROP cnP ys)) /\
               ((!(a:CL_Term_Term). MEM a xs ==> CL_Semantics_WellDenoted L rho a) ==>
                (!(b:CL_Term_Term). MEM b ys ==> CL_Semantics_WellDenoted L rho b) ==>
                CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN Ra (TAKE rP xs ++ DROP cnP ys))))))
End

(* Lean: ConLeche.Model.RecRuleExtraNK  Model_Inductives_BlockRecLaw.lean:764 *)
Definition CL_Model_RecRuleExtraNK_def:
  (CL_Model_RecRuleExtraNK : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_Name -> CL_ConstantVal -> num -> num -> bool -> CL_RecRule -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (xn:CL_Name)
    (cv:CL_ConstantVal)
    (mI:num)
    (rP:num)
    (isK:bool)
    (rl:CL_RecRule) <=>
    !(us:CL_Level list).
      LENGTH us = LENGTH cv.levelParams ==>
      (!(TVa:CL_Term_Term).
         CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) = SOME TVa ==>
         (!(cvj:CL_ConstantVal) (cnP:num) (cnF:num) (iT:CL_Name).
            CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) ==>
            IS_SOME (CL_Expr_stripPis (cnP + rl.nfields) cvj.type) /\
            (~isK ==>
             (CL_Model_FamNZ L m env phi cvj
                (FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP)) ==>
              (!(rho:num -> 'V) (xs:CL_Term_Term list) (a:CL_Term_Term) (restR:CL_Term_Term).
                 LENGTH xs = mI ==>
                 CL_Model_TeleFitPA L rho TVa (xs ++ [a]) restR ==>
                 CL_Semantics_interp L rho a <> CL_SetTheory_pt L)) /\
             (CL_Model_FamNZ L m env phi cvj
                (FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP)) ==>
              (!(usj:CL_Level list).
                 LENGTH usj = LENGTH cvj.levelParams ==>
                 (!(TVja:CL_Term_Term).
                    CL_Verify_denote m env phi 0
                      (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type) =
                      SOME TVja ==>
                    (!(rho:num -> 'V) (xs:CL_Term_Term list) (ys:CL_Term_Term list) (restR:CL_Term_Term) (restC:CL_Term_Term).
                       LENGTH xs = mI ==>
                       LENGTH ys = cnP + rl.nfields ==>
                       CL_Model_TeleFitPA L rho TVa
                         (xs ++
                            [CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys])
                         restR ==>
                       CL_Model_TeleFitPA L rho TVja ys restC ==>
                       (!(x:CL_Term_Term). MEM x xs ==> CL_Semantics_WellDenoted L rho x) ==>
                       (!(y:CL_Term_Term). MEM y ys ==> CL_Semantics_WellDenoted L rho y) ==>
                       CL_Semantics_interp L rho
                         (CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys) <>
                         CL_SetTheory_pt L ==>
                       (?(usj':CL_Level list) (ys':CL_Term_Term list) (TVja':CL_Term_Term) (restC':CL_Term_Term).
                          LENGTH usj' = LENGTH cvj.levelParams /\
                          CL_Level_substFn phi cvj.levelParams usj' =
                            CL_Level_substFn phi cvj.levelParams
                              (FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP)) /\
                          CL_Verify_denote m env phi 0
                            (CL_Expr_instantiateLevelParams cvj.levelParams usj' cvj.type) =
                            SOME TVja' /\
                          LENGTH ys' = LENGTH ys /\
                          DROP cnP ys' = DROP cnP ys /\
                          (!(y:CL_Term_Term). MEM y ys' ==> CL_Semantics_WellDenoted L rho y) /\
                          CL_Model_TeleFitPA L rho TVja' ys' restC' /\
                          CL_Semantics_interp L rho
                            (CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj')) ys') =
                            CL_Semantics_interp L rho
                              (CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys)))))) /\
             (!(usj:CL_Level list).
                LENGTH usj = LENGTH cvj.levelParams ==>
                CL_Level_substFn phi cvj.levelParams usj =
                  CL_Level_substFn phi cvj.levelParams
                    (FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP)) ==>
                (!(TVja:CL_Term_Term).
                   CL_Verify_denote m env phi 0
                     (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type) =
                     SOME TVja ==>
                   (!(rho:num -> 'V) (xs:CL_Term_Term list) (a:CL_Term_Term) (restR:CL_Term_Term).
                      LENGTH xs = mI ==>
                      CL_Model_TeleFitPA L rho TVa (xs ++ [a]) restR ==>
                      CL_Semantics_interp L rho a = CL_SetTheory_pt L ==>
                      (!(ys:CL_Term_Term list) (restC:CL_Term_Term).
                         CL_Model_TeleFitPA L rho TVja ys restC ==>
                         LENGTH ys = cnP + rl.nfields ==>
                         (!(y:CL_Term_Term). MEM y ys ==> CL_Semantics_WellDenoted L rho y) ==>
                         CL_Semantics_interp L rho
                           (CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys) =
                           CL_SetTheory_pt L)) /\
                   (!(rho:num -> 'V) (xs:CL_Term_Term list) (ys:CL_Term_Term list) (restR:CL_Term_Term) (restC:CL_Term_Term).
                      LENGTH xs = mI ==>
                      LENGTH ys = cnP + rl.nfields ==>
                      CL_Model_TeleFitPA L rho TVa
                        (xs ++
                           [CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys])
                        restR ==>
                      CL_Model_TeleFitPA L rho TVja ys restC ==>
                      (!(x:CL_Term_Term). MEM x xs ==> CL_Semantics_WellDenoted L rho x) ==>
                      (!(y:CL_Term_Term). MEM y ys ==> CL_Semantics_WellDenoted L rho y) ==>
                      (rl.fire = CL_RecRuleFire_plain ==>
                       CL_Semantics_interp L rho
                         (CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys) =
                         CL_SetTheory_pt L ==>
                       (!(i:num).
                          i < cnP ==>
                          i < mI ==>
                          CL_Semantics_interp L rho (CL_List_getD ys i CL_Term_instInhabitedTerm) <>
                            CL_SetTheory_pt L ==>
                          CL_Semantics_interp L rho (CL_List_getD xs i CL_Term_instInhabitedTerm) <>
                            CL_SetTheory_pt L ==>
                          CL_Semantics_interp L rho (CL_List_getD ys i CL_Term_instInhabitedTerm) =
                            CL_Semantics_interp L rho (CL_List_getD xs i CL_Term_instInhabitedTerm))) ==>
                      (!(lvls:CL_Level list) (pins:CL_Expr list).
                         rl.fire = CL_RecRuleFire_nested lvls pins ==>
                         CL_Semantics_interp L rho
                           (CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys) =
                           CL_SetTheory_pt L ==>
                         (!(i:num).
                            i < cnP ==>
                            (!(vpa:CL_Term_Term).
                               CL_Verify_denote m env phi rP
                                 (CL_Verify_openRev 0 rP
                                    (CL_Expr_instantiateLevelParams cv.levelParams us
                                       (CL_List_getD pins i CL_instInhabitedExpr))) =
                                 SOME vpa ==>
                               CL_Semantics_interp L rho (CL_List_getD ys i CL_Term_instInhabitedTerm) <>
                                 CL_SetTheory_pt L ==>
                               CL_Semantics_interp L rho (CL_Term_Term_instRevChain (TAKE rP xs) vpa) <>
                                 CL_SetTheory_pt L ==>
                               CL_Semantics_interp L rho (CL_List_getD ys i CL_Term_instInhabitedTerm) =
                                 CL_Semantics_interp L rho (CL_Term_Term_instRevChain (TAKE rP xs) vpa)))) ==>
                      (CL_Semantics_interp L rho
                         (CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys) =
                         CL_SetTheory_pt L ==>
                       CL_Model_IotaIndexPinC L rho restC cnP mI rP xs) ==>
                      CL_Semantics_interp L rho
                        (CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys) =
                        CL_SetTheory_pt L ==>
                      CL_Model_IotaIndexPin L rho restC cnP mI rP xs))))))
End

(* Lean: ConLeche.Model.RecRuleKWit  Model_Inductives_BlockRecLaw.lean:869 *)
Definition CL_Model_RecRuleKWit_def:
  (CL_Model_RecRuleKWit : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> CL_Name -> CL_ConstantVal -> num -> num -> bool -> CL_RecRule -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (n:CL_Name)
    (cv:CL_ConstantVal)
    (mI:num)
    (rP:num)
    (isK:bool)
    (rl:CL_RecRule) <=>
    isK ==>
    rl.nfields = 0 /\
    (!(us:CL_Level list).
       LENGTH us = LENGTH cv.levelParams ==>
       (!(TVa:CL_Term_Term).
          CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us cv.type) = SOME TVa ==>
          (!(rho:num -> 'V) (xs:CL_Term_Term list) (a:CL_Term_Term) (restR:CL_Term_Term).
             LENGTH xs = mI ==>
             CL_Model_TeleFitPA L rho TVa (xs ++ [a]) restR ==>
             CL_Semantics_interp L rho
               (CL_Term_Term_mkAppN (m n (CL_Level_substFn phi cv.levelParams us)) (xs ++ [a])) =
               CL_SetTheory_pt L /\
             (!(Ra:CL_Term_Term).
                CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cv.levelParams us rl.rhs) =
                  SOME Ra ==>
                CL_Semantics_interp L rho Ra = CL_SetTheory_pt L) \/
             (?(cvj:CL_ConstantVal) (cnP:num) (cnF:num) (iT:CL_Name) (usj:CL_Level list) (ys:CL_Term_Term list) (TVja:CL_Term_Term) (restR':CL_Term_Term) (restC:CL_Term_Term).
                CL_Env_findQ env rl.ctor = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) /\
                LENGTH ys = cnP + rl.nfields /\
                LENGTH usj = LENGTH cvj.levelParams /\
                CL_Level_substFn phi cvj.levelParams usj =
                  CL_Level_substFn phi cvj.levelParams
                    (FST (CL_recFireComparands rl cnP cv.levelParams us cvj.levelParams [] rP)) /\
                (CL_Semantics_interp L rho
                   (CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys) =
                   CL_SetTheory_pt L ==>
                 CL_Model_IotaIndexPin L rho restC cnP mI rP xs) /\
                CL_Verify_denote m env phi 0 (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type) =
                  SOME TVja /\
                CL_Model_TeleFitPA L rho TVa
                  (xs ++ [CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys])
                  restR' /\
                CL_Model_TeleFitPA L rho TVja ys restC /\
                CL_Semantics_interp L rho a =
                  CL_Semantics_interp L rho
                    (CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys) /\
                ((!(x:CL_Term_Term). MEM x xs ==> CL_Semantics_WellDenoted L rho x) ==>
                 (!(y:CL_Term_Term). MEM y ys ==> CL_Semantics_WellDenoted L rho y))))))
End

(* Lean: ConLeche.Model.recRuleLaw_of_main  Model_Inductives_BlockRecLaw.lean:909 *)
Theorem CL_Model_recRuleLaw_of_main:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (n:CL_Name) (cv:CL_ConstantVal) (mI:num) (rP:num) (isK:bool) (rl:CL_RecRule).
          rP <= mI ==>
          CL_Model_RecRuleMain L env m phi n cv mI rP rl ==>
          CL_Model_RecRuleKWit L env m phi n cv mI rP isK rl ==>
          CL_Model_RecRuleExtraNK L env m phi n cv mI rP isK rl ==>
          CL_Model_RecRuleFit L env m phi cv mI rP rl ==>
          CL_Model_RecRuleLaw L env m phi n cv mI rP isK rl))
Proof
  rewrite_tac [CL_Model_RecRuleLaw_def, CL_Model_RecRuleMain_def]
  >> rpt (gen_tac ORELSE disch_tac)
  >> asm_rewrite_tac [CL_Model_RecRuleExtra_def]
  >> rpt (gen_tac ORELSE disch_tac)
  >> conj_tac
  >- (disch_tac
      >> fs [CL_Model_RecRuleKWit_def]
      >> rpt (gen_tac ORELSE disch_tac)
      >> qpat_x_assum ‘!u. _ ==> ?r. _’ (qspec_then ‘us’ mp_tac)
      >> impl_tac >- first_assum ACCEPT_TAC
      >> disch_then (qx_choose_then ‘rhsMain’ strip_assume_tac)
      >> ‘rhsMain = Ra’ by
           (qpat_x_assum ‘CL_Verify_denote _ _ _ _ _ = SOME rhsMain’ mp_tac
            >> simp [])
      >> pop_assum SUBST_ALL_TAC
      >> qpat_x_assum ‘!u. _ ==> !t. _ ==> !r xx aa rr. LENGTH xx = mI ==> _’
           (qspec_then ‘us’ mp_tac)
      >> impl_tac >- first_assum ACCEPT_TAC
      >> disch_then (qspec_then ‘TVa’ mp_tac)
      >> impl_tac >- first_assum ACCEPT_TAC
      >> disch_then (qspecl_then [‘rho’, ‘xs’, ‘a’, ‘restR’] mp_tac)
      >> impl_tac >- first_assum ACCEPT_TAC
      >> impl_tac >- first_assum ACCEPT_TAC
      >> strip_tac
      >- (‘CL_Semantics_interp L rho Ra = CL_SetTheory_pt L’ by
             (qpat_x_assum ‘!rhs. CL_Verify_denote _ _ _ _ _ = SOME rhs ==>
                                CL_Semantics_interp _ _ rhs = CL_SetTheory_pt _’
                (qspec_then ‘Ra’ mp_tac)
              >> simp [])
          >> conj_tac
          >- (asm_rewrite_tac [] >> CONV_TAC SYM_CONV
              >> irule CL_Model_Rules_interp_mkAppN_pt
              >> asm_rewrite_tac [])
          >> irule CL_Model_mkAppN_wellDenoted_of_pt
          >> rpt conj_tac
          >> TRY (first_assum ACCEPT_TAC)
          >> rpt strip_tac
          >> metis_tac [MEM_TAKE])
      >> ‘!y. MEM y ys ==> CL_Semantics_WellDenoted L rho y’ by metis_tac []
      >> qpat_x_assum ‘!v p f t. CL_Env_findQ _ _ = SOME _ ==> _’
           (qspecl_then [‘cvj’, ‘cnP’, ‘cnF’, ‘iT’] mp_tac)
      >> impl_tac >- first_assum ACCEPT_TAC
      >> disch_then (qspecl_then
           [‘usj’, ‘rho’, ‘xs’, ‘ys’, ‘TVa’, ‘TVja’, ‘restR'’, ‘restC’] mp_tac)
      >> ‘DROP cnP ys = []’ by
           (irule DROP_LENGTH_TOO_LONG >> simp [])
      >> NTAC 10 (impl_tac >-
           (first_assum ACCEPT_TAC ORELSE (simp [] >> NO_TAC) ORELSE
            (qpat_x_assum ‘CL_Level_substFn _ _ usj = _’
               (fn th => ONCE_REWRITE_TAC [GSYM th]) >> first_assum ACCEPT_TAC)))
      >> qpat_x_assum ‘DROP cnP ys = []’ (fn th => rewrite_tac [th, APPEND_NIL])
      >> strip_tac
      >> conj_tac
      >- (‘CL_Semantics_interp L rho
             (CL_Term_Term_mkAppN (m n (CL_Level_substFn phi cv.levelParams us)) (xs ++ [a])) =
           CL_Semantics_interp L rho
             (CL_Term_Term_mkAppN (m n (CL_Level_substFn phi cv.levelParams us))
               (xs ++ [CL_Term_Term_mkAppN (m rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys]))’ by
             (drule_then (fn th => CONV_TAC (BINOP_CONV (ONCE_REWRITE_CONV [th])))
                CL_Semantics_interp_mkAppN_foldl
              >> asm_simp_tac bool_ss [MAP_APPEND, MAP])
          >> metis_tac [])
      >> simp [])
  >> qpat_x_assum ‘CL_Model_RecRuleExtraNK L env m phi n cv mI rP isK rl’
       (qspec_then ‘us’ mp_tac o REWRITE_RULE [CL_Model_RecRuleExtraNK_def])
  >> impl_tac >- first_assum ACCEPT_TAC
  >> disch_then (qspec_then ‘TVa’ mp_tac)
  >> impl_tac >- first_assum ACCEPT_TAC
  >> disch_then ACCEPT_TAC
QED
