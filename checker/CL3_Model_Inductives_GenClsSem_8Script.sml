Theory CL3_Model_Inductives_GenClsSem_8
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair CLT_Prelude
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CL_Verify_EnvWF_1 CLT3_Kernel_Inductives_Positivity CLT_Kernel_Env CLT_Term_Syntax CL_Verify_Denote_1
  CL_Semantics_Kit_1 CLT_Kernel_Expr CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Derive_Graphs
  CL_Verify_Shift_1 CLT3_Kernel_FEnv CLT3_Kernel_Env CLT3_Kernel_Inductives_RecCheck CLT_Kernel_ExprOps
  CLT_Term_Subst CL_Verify_Denote_Lemmas_1 CLT_Semantics_Sat CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CL_Model_Env_EnvModel_1 CLT3_Kernel_Inductives_BlockShape CLT_SetTheory_Derive_LfpTuple CLT_Verify_Level
  CLT_Verify_Shift CLT_Verify_Denote_Lemmas CLT_Verify_Denote CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_6 CL3_Model_Inductives_BlockRecData_7
  CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10
  CL3_Model_Inductives_BlockRecData_11 CL3_Model_Inductives_BlockRecData_12
  CL3_Model_Inductives_BlockRecData_13 CL3_Model_Inductives_BlockRecData_14
  CL3_Model_Inductives_BlockRecData_15 CL3_Model_Inductives_BlockRecData_16
  CL3_Model_Inductives_BlockRecData_17 CL3_Model_Inductives_BlockRecData_18
  CL3_Model_Inductives_TargetOutRows_1 CL3_Model_Inductives_TargetOutRows_2 CL3_Semantics_Tower_BlockRecTower_1
  CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4
  CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6 CL3_Model_Inductives_TargetClasses_1
  CL3_Model_Inductives_TargetClasses_2 CL3_Model_Inductives_TargetClasses_3
  CL3_Model_Inductives_TargetClasses_4 CL3_Model_Inductives_TargetClasses_5
  CL3_Model_Inductives_TargetClasses_6 CL3_Model_Inductives_TargetClasses_7
  CL3_Model_Inductives_TargetClasses_8 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Inductives_ContFrame_1 CL3_Model_Inductives_ContFrame_2 CL3_Model_Inductives_ContFrame_3
  CL3_Model_Inductives_ContInst_1 CL3_Model_Inductives_ContInst_2 CL3_Model_Inductives_ContInst_3
  CL3_Model_Inductives_ContInst_4 CL3_Semantics_Tower_FixTower_1 CL3_Semantics_Tower_FixTower_2
  CL3_Semantics_Tower_FixTower_3 CL3_Semantics_Tower_FixTower_4 CL3_Semantics_Tower_FixTower_5
  CL3_Semantics_Tower_FixTower_6 CL3_Semantics_Tower_FixTower_7 CL3_Semantics_Tower_FixTower_8
  CL3_Semantics_Tower_FixTower_9 CL3_Semantics_Tower_FixTower_10 CL3_Model_Inductives_TargetRuleData_1
  CL3_Model_Inductives_TargetIhData_1 CL3_Model_Inductives_TargetIhData_2 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_ContN2_1 CL3_Model_Inductives_ContN2_2
  CL3_Model_Inductives_ContN2_3 CL3_Model_Inductives_ContN2_4 CL3_Model_Inductives_ContN2_5
  CL3_Model_Inductives_ContN2_6 CL3_Model_Inductives_ContN2_7 CL3_Model_Inductives_ContN2_8
  CL3_Model_Inductives_ContN2_9 CL3_Model_Inductives_ContN2_10 CL3_SetTheory_Derive_LfpTuple_1
  CL3_SetTheory_Derive_LfpTuple_2 CL3_Model_Inductives_TargetOutRow_1 CL3_Model_Inductives_TargetOutRow_2
  CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Model_Inductives_BlockRecPreRun_1
  CL3_Model_Inductives_BlockRecPreRun_2 CL3_Model_Inductives_BlockRecPreRun_3
  CL3_Model_Inductives_BlockRecPreRun_4 CL3_Model_Inductives_BlockRecPreRun_5
  CL3_Model_Inductives_BlockRecPreRun_6 CL3_Model_Inductives_BlockRecPreRun_7
  CL3_Model_Inductives_BlockRecPreRun_8 CL3_Model_Inductives_BlockRecPreRun_9
  CL3_Model_Inductives_BlockRecPreRun_10 CL3_Model_Inductives_BlockRecPreRun_11
  CL3_Model_Inductives_BlockRecPreRun_12 CL3_Model_Inductives_BlockRecPreRun_13
  CL3_Model_Inductives_BlockRecPreRun_14 CL3_Model_Inductives_BlockRecPreRun_15
  CL3_Model_Inductives_BlockRecPreRun_16 CL3_Model_Inductives_BlockRecPreRun_17
  CL3_Verify_Inductives_GenRecRun_1 CL3_Verify_Inductives_GenRecRun_2 CL3_Verify_Inductives_GenRecRun_3
  CL3_Verify_Inductives_GenRecRun_4 CL3_Verify_Inductives_GenRecRun_5 CL3_Verify_Inductives_GenRecRun_6
  CL3_Verify_Inductives_GenRecRun_7 CL3_Verify_Inductives_GenRecRun_8 CL3_Model_Inductives_StructRecKit_1
  CL3_Model_Inductives_StructRecKit_2 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Verify_Inductives_ClassGenScope_1
  CL3_Verify_Inductives_ClassGenScope_2 CL3_Verify_Inductives_ClassGenScope_3
  CL3_Verify_Inductives_ClassGenScope_4 CL3_Semantics_SubstAV_1 CL3_Semantics_SubstAV_2
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Model_NatEqs_1 CL3_Model_NatEqs_2 CL3_Model_NatEqs_3 CL3_Model_NatEqs_4 CL3_Model_NatEqs_5
  CL3_Model_NatEqs_6 CL3_Model_NatEqs_7 CL3_Model_NatEqs_8 CL3_Model_NatEqs_9 CL3_Model_NatEqs_10
  CL3_Model_NatEqs_11 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4 CL3_Model_Cover_5
  CL3_Model_Inductives_StructRecKit_1 CL3_Model_IndReduct_1 CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Inductives_GenClsSem_1
  CL3_Model_Inductives_GenClsSem_2 CL3_Model_Inductives_GenClsSem_3 CL3_Model_Inductives_GenClsSem_4
  CL3_Model_Inductives_GenClsSem_5 CL3_Model_Inductives_GenClsSem_6 CL3_Model_Inductives_GenClsSem_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Triviality genCls_same_append:
  !a b c d. a ++ b = c ++ d /\ LENGTH a = LENGTH c ==> a = c /\ b = d
Proof
  Induct_on `a` >> rpt gen_tac >> Cases_on `c` >> simp [] >> metis_tac []
QED

local
  (* Specialize in Lean binder order, passing implications as hypotheses. *)
  fun inst th groups (asl,w) =
    let
      val ctxt = free_varsl (w::asl)
      fun spec q t =
        SPEC (Parse.typed_parse_in_context
          (type_of (fst (dest_forall (concl t)))) ctxt q) t
    in
      List.foldl (fn (args,t) => if null args then UNDISCH t else List.foldl
        (fn (q,t) => spec q t) t args) th groups
    end
  fun from derive ttac (g as (asl,w)) =
    let
      val th = derive g
      fun premise h = if List.exists (aconv h) asl then ASSUME h
                      else TAC_PROOF ((asl,h), fs [])
      val result = List.foldl (fn (h,t) => PROVE_HYP (premise h) t) th (hyp th)
    in ttac result g end
in
(* Lean: ConLeche.Model.genCls_dec  Model_Inductives_GenClsSem.lean:849 *)
Theorem CL_Model_genCls_dec:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (env1:CL_Env) (envC:CL_Env) (pp:CL_BlockShape) (nestedBit:bool) (pos:CL_NestState) (block:CL_ConstantInfo list) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (R:CL_ConstantVal list # CL_ClassRead # CL_NestCtx # CL_Expr list # CL_ClassKey list # CL_TargetMajor list # CL_NestState # CL_TargetMajor list # CL_ClassCtor list list # CL_Expr list # CL_Expr list # CL_ConstantVal list).
          CL_GenRecRun CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nestedBit pos
            block
            out
            (FST R)
            (FST (SND R))
            (FST (SND (SND R)))
            (FST (SND (SND (SND R))))
            (FST (SND (SND (SND (SND R)))))
            (FST (SND (SND (SND (SND (SND R))))))
            (FST (SND (SND (SND (SND (SND (SND R)))))))
            (FST (SND (SND (SND (SND (SND (SND (SND R))))))))
            (FST (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))
            (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))
            (FST (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R)))))))))))
            (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND (SND R))))))))))) ==>
          CL_ClassGenScoped
            (CL_GenRecRun_g CL_CheckMode_verified FF (CL_mkFEnv env1) env1 (CL_mkFEnv envC) pp nestedBit pos
               block
               out
               R) ==>
          CL_Model_LfpCover L envC (SND mpC) [] ==>
          CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
          (!(c:num) (j:num).
             c < LENGTH (CL_tgtRs out) ==>
             j < CL_Model_blockRecNCt (CL_tgtRs out) c ==>
             (!(cvI:CL_ConstantVal).
                CL_Model_GenClsRd L envC mpC d Dc mc cvc pp out c cvI ==>
                pp.nP <= CL_BlockShape_rulePrefixAt pp c ==>
                (!(psi:CL_Name -> num) (rho:num -> 'V) (xs:'V list) (fs:'V list).
                   LENGTH xs = LENGTH (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) ==>
                   CL_Semantics_SpineFit L rho
                     (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c ++
                        CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j)
                     (xs ++ fs) ==>
                   CL_Model_tgtClsLive L d Dc cvc (FST mpC) envC pp out psi rho xs c ==>
                   CL_Model_tgtClsFit L d Dc mc cvc (FST mpC) envC pp out psi rho xs c
                     (CL_Model_tgtClsTup L d Dc mc cvc pp out psi c
                        (MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho))
                           (CL_Model_tgtEsAV pp out (FST mpC) envC psi c j)))
                     j
                     fs /\
                   L.Mem
                     (CL_Model_tgtClsTup L d Dc mc cvc pp out psi c
                        (MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho))
                           (CL_Model_tgtEsAV pp out (FST mpC) envC psi c j)))
                     (CL_Model_tgtClsIs L d Dc mc cvc (FST mpC) envC pp out psi rho xs c) /\
                   CL_Semantics_isOfW L (CL_Model_tgtClsU d Dc mc cvc pp out psi c)
                     (CL_Model_tgtClsNIdx d pp out c)
                     (CL_Model_tgtClsTup L d Dc mc cvc pp out psi c
                        (MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho))
                           (CL_Model_tgtEsAV pp out (FST mpC) envC psi c j))) =
                     MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho))
                       (CL_Model_tgtEsAV pp out (FST mpC) envC psi c j) /\
                   CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho)
                     (CL_Model_tgtMkAV pp out (FST mpC) envC psi c j) =
                     CL_Model_tgtClsInj d Dc mc cvc pp out psi c j fs /\
                   L.Mem (CL_Model_tgtClsInj d Dc mc cvc pp out psi c j fs)
                     (CL_SetTheory_app L (CL_Model_tgtClsCr L d Dc mc cvc (FST mpC) envC pp out psi rho xs c)
                        (CL_Model_tgtClsTup L d Dc mc cvc pp out psi c
                           (MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho))
                              (CL_Model_tgtEsAV pp out (FST mpC) envC psi c j)))))))))
Proof
  rpt (gen_tac ORELSE disch_tac) >>
  (* Read the prefix and fields at their respective frames. *)
  from (inst CL_Semantics_spineFit_append_inv
    [[`L`],[],[`CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c`,
             `CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j`,`rho`,`xs ++ fs`],[]]) mp_tac >>
  disch_then (qx_choose_then `xs0` (qx_choose_then `fs0` strip_assume_tac)) >>
  `LENGTH xs0 = LENGTH xs` by metis_tac [CL_Semantics_SpineFit_length_eq] >>
  `xs0 = xs /\ fs0 = fs` by (irule genCls_same_append >> simp [] >> metis_tac []) >>
  qpat_x_assum `xs0 = xs` SUBST_ALL_TAC >>
  qpat_x_assum `fs0 = fs` SUBST_ALL_TAC >>
  `oEL c (CL_tgtRs out) = SOME (EL c (CL_tgtRs out))` by simp [oEL_EQ_EL] >>
  from (inst CL_Model_blockRulePdomsAV_length
    [[`L`],[],[`envC`,`mpC`],[],[`pp`,`CL_tgtRs out`,`FF`],[],
     [`c`,`EL c (CL_tgtRs out)`],[],[`psi`]]) assume_tac >>
  `LENGTH xs = CL_Model_tgtRP pp c` by
    fs [CL_Model_tgtRP_def, CL_BlockShape_rulePrefixAt_def] >>
  from (inst CL_Model_genCls_open
    [[`L`],[],[`FF`,`env1`,`envC`,`pp`,`nestedBit`,`pos`,`block`,`out`,`mpC`],[],
     [`d`,`Dc`,`mc`,`cvc`,`R`],[],[],[],[`c`,`j`],[],[],[`cvI`],[],[],[`psi`]]) mp_tac >>
  disch_then (qx_choose_then `ctor` (qx_choose_then `ab` strip_assume_tac)) >>
  from (inst CL_Model_genCls_Cr_eq
    [[`L`],[],[`envC`,`pp`,`out`,`mpC`],[],[`d`,`Dc`,`mc`,`cvc`,`c`,`cvI`],[],
     [`psi`,`rho`,`xs`],[]]) assume_tac >>
  from (inst CL_Model_genCls_Is_eq
    [[`L`],[],[`envC`,`pp`,`out`,`mpC`],[],[`d`,`Dc`,`mc`,`cvc`,`c`,`cvI`],[],
     [`psi`,`rho`,`xs`],[],[],[]]) assume_tac >>
  qpat_x_assum `CL_Model_GenClsRd _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_GenClsRd_def]) >>
  `!x. MEM x (CL_Model_tgtMajor out c).ds ==> CL_Expr_WScoped (CL_Model_tgtRP pp c) x /\
    CL_Expr_looseBVarsBounded 0 x` by
    (rpt strip_tac >> fs [CL_Model_tgtRP_def, GSYM CL_BlockShape_rulePrefixAt_def] >>
     metis_tac [CL_Expr_WScoped_mono]) >>
  `CL_Semantics_Sat L (REVERSE ((CL_Model_tgtClsD d Dc out c).params (CL_Model_tgtClspsi cvc out psi c)))
    (CL_Model_keyFrame L (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c) (CL_Model_tgtRP pp c)
    (CL_Semantics_consList xs rho))` by
    (qpat_x_assum `!psi rho xs. CL_Semantics_SpineFit _ _ _ _ ==> _`
      (mp_tac o Q.SPECL [`psi`,`rho`,`xs`]) >> simp []) >>
  `CL_Semantics_SpineFit L (CL_Semantics_consList xs rho)
       (CL_Term_Term_substTele (CL_Model_instTau L envC mpC psi (CL_Model_tgtClsD d Dc out c) (CL_Model_tgtMajor
         out c).lvls (CL_Model_tgtRP pp c) (CL_Model_tgtMajor out c).ds) 0 ab) fs` by metis_tac [] >>
  `LENGTH fs = SND ctor` by metis_tac [CL_Semantics_SpineFit_length_eq, CL_Model_substTele_length] >>
  qpat_x_assum `!phi. LENGTH ((CL_Model_tgtClsD d Dc out c).params
    (CL_Model_tgtClspsi cvc out phi c)) = _` (assume_tac o Q.SPEC `psi`) >>
  qpat_x_assum `!phi. LENGTH ((CL_Model_tgtClsD d Dc out c).ids _
    (CL_Model_tgtClspsi cvc out phi c)) = _` (assume_tac o Q.SPEC `psi`) >>
  qpat_x_assum `!psi. CL_Model_tgtClspsi _ _ psi _ = _`
    (fn th => let val h = Q.SPEC `psi` th in
      RULE_ASSUM_TAC (PURE_REWRITE_RULE [h]) >> assume_tac h end) >>
  qpat_x_assum `!j ctor. oEL j _ = SOME ctor ==> _`
    (mp_tac o Q.SPECL [`j`,`ctor`]) >>
  impl_tac >- (first_assum ACCEPT_TAC) >>
  strip_tac >>
  (* Decode the instantiated fields and the result indices. *)
  from (inst CL_Model_instCtor_decode
    [[`L`],[],[`envC`,`psi`,`mpC`],[],[`(CL_Model_tgtClsD d Dc out c)`],[],[`cvI.levelParams`],[],
     [`(CL_Model_tgtMajor out c).lvls`],[],[`(CL_Model_tgtRP pp c)`,`(CL_Model_tgtMajor out
       c).ds`],[],[`(CL_Model_tgtOutDsa (FST mpC) envC pp out psi c)`],[],[],[`(CL_Model_tgtClsM mc pp out
       c)`,`j`],[],[],
     [`SND ctor`,`ab`],[],[],[`CL_Semantics_consList xs rho`],[],[`fs`],[]]) strip_assume_tac >>
  `MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho)) (CL_Model_tgtEsAV pp out (FST mpC) envC
    psi c j) = (MAP (\e. CL_Semantics_interp L (CL_Semantics_consList fs (CL_Semantics_consList xs rho))
    (CL_Term_Term_substAV (CL_Model_instTau L envC mpC psi (CL_Model_tgtClsD d Dc out c) (CL_Model_tgtMajor out
    c).lvls (CL_Model_tgtRP pp c) (CL_Model_tgtMajor out c).ds) e (SND ctor))) ((CL_Model_tgtClsD d Dc out
    c).resIdx (CL_Level_substFn psi cvI.levelParams (CL_Model_tgtMajor out c).lvls) (CL_Model_tgtClsM mc pp out
    c) j))` by
    simp [CL_Model_tgtOutEs_def, CL_List_getD_def, CL_Option_getD_def,
      MAP_MAP_o, o_DEF, CL_Semantics_consList_append] >>
  (* Interpret the fired constructor spine. *)
  `(FST ctor).name = (CL_Model_tgtClsD d Dc out c).ctorName (CL_Model_tgtClsM mc pp out c) j` by
    (drule CL_Env_findQ_name >> simp [CL_ConstantInfo_name_def, CL_ConstantInfo_toConstantVal_def]) >>
  `CL_Verify_denote (FST mpC) envC psi ((CL_Model_tgtRP pp c) + SND ctor)
       (CL_Expr_const (FST ctor).name (CL_Model_tgtMajor out c).lvls) =
       SOME (FST mpC (FST ctor).name (CL_Level_substFn psi cvI.levelParams (CL_Model_tgtMajor out c).lvls))` by
    (drule CL_Verify_denote_const >>
      disch_then (qspecl_then [`psi`,`FST mpC`,`(CL_Model_tgtRP pp c) + SND ctor`,`(CL_Model_tgtMajor out
        c).lvls`] mp_tac) >>
      simp [CL_ConstantInfo_toConstantVal_def]) >>
  `CL_Verify_DenoteSpine (FST mpC) envC psi ((CL_Model_tgtRP pp c) + SND ctor) (CL_Model_tgtMajor out c).ds (MAP
    (\x. CL_Term_Term_liftN (SND ctor) x 0) (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c))` by
    (irule CL_Model_denoteSpine_liftD >> simp [] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> metis_tac [CL_Model_EnvModel_acval_closed]) >>
  `CL_Verify_DenoteSpine (FST mpC) envC psi ((CL_Model_tgtRP pp c) + SND ctor)
       (CL_Model_tgtFieldFvs pp out c j) (MAP (\k. CL_Term_Term_bvar ((CL_Model_tgtRP pp c) + SND ctor - 1 -
         ((CL_Model_tgtRP pp c) + k))) (COUNT_LIST (SND ctor)))` by
    (qpat_x_assum `LENGTH (CL_Model_tgtFieldFvs _ _ _ _) = _` (fn h =>
       PURE_ONCE_REWRITE_TAC [GSYM h]) >>
     irule CL_Model_denoteSpine_fvars >> first_assum ACCEPT_TAC) >>
  `CL_Verify_denote (FST mpC) envC psi ((CL_Model_tgtRP pp c) + SND ctor)
     (CL_Expr_mkAppN (CL_Expr_const (FST ctor).name (CL_Model_tgtMajor out c).lvls)
        ((CL_Model_tgtMajor out c).ds ++ CL_Model_tgtFieldFvs pp out c j)) =
     SOME (CL_Term_Term_mkAppN (FST mpC (FST ctor).name (CL_Level_substFn psi cvI.levelParams (CL_Model_tgtMajor
       out c).lvls)) ((MAP (\x. CL_Term_Term_liftN (SND ctor) x 0) (CL_Model_tgtOutDsa (FST mpC) envC pp out psi
       c)) ++ (MAP (\k. CL_Term_Term_bvar ((CL_Model_tgtRP pp c) + SND ctor - 1 - ((CL_Model_tgtRP pp c) + k)))
       (COUNT_LIST (SND ctor)))))` by
    (irule CL_Model_denote_mkAppN_of >> conj_tac >- first_assum ACCEPT_TAC >>
     irule CL_Verify_DenoteSpine_append >> simp []) >>
  `MAP (CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho)) (MAP (\x. CL_Term_Term_liftN (SND ctor) x
    0) (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c)) =
    MAP (CL_Semantics_interp L (CL_Semantics_consList xs rho)) (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c)`
      by
    (simp [MAP_MAP_o, o_DEF, CL_Semantics_consList_append] >>
     AP_THM_TAC >> AP_TERM_TAC >> simp [FUN_EQ_THM] >>
     qpat_x_assum `LENGTH fs = SND ctor` (fn h =>
       PURE_ONCE_REWRITE_TAC [GSYM h]) >> simp [CL_Semantics_interp_liftN_consList]) >>
  `CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho)
      (FST mpC ((CL_Model_tgtClsD d Dc out c).ctorName (CL_Model_tgtClsM mc pp out c) j) (CL_Level_substFn psi
        cvI.levelParams (CL_Model_tgtMajor out c).lvls)) =
    CL_Semantics_interp L (CL_Semantics_consList xs rho) (FST mpC ((CL_Model_tgtClsD d Dc out c).ctorName
      (CL_Model_tgtClsM mc pp out c) j) (CL_Level_substFn psi cvI.levelParams (CL_Model_tgtMajor out c).lvls))`
      by
    (from (inst CL_Model_acval_interp_closed
      [[`L`],[],[`envC`,`FST mpC`],[],
       [`((CL_Model_tgtClsD d Dc out c).ctorName (CL_Model_tgtClsM mc pp out c) j)`,`CL_Level_substFn psi
         cvI.levelParams (CL_Model_tgtMajor out c).lvls`,
        `CL_Semantics_consList (xs ++ fs) rho`,`CL_Semantics_consList xs rho`]]) ACCEPT_TAC) >>
  from (inst CL_Model_map_fieldBvars
    [[`L`],[],[`xs`,`fs`,`rho`,`CL_Model_tgtRP pp c`,`SND ctor`],[],[]]) assume_tac >>
  `CL_Semantics_interp L (CL_Semantics_consList (xs ++ fs) rho)
        (CL_Model_tgtMkAV pp out (FST mpC) envC psi c j) = (CL_Model_tgtClsD d Dc out c).inj (CL_Level_substFn
          psi cvI.levelParams (CL_Model_tgtMajor out c).lvls) (CL_Model_tgtClsM mc pp out c) j fs` by
    (qpat_x_assum `CL_Model_tgtMkAV _ _ _ _ _ _ _ = _`
       (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     qpat_x_assum `CL_Verify_denote _ _ _ _ (CL_Expr_mkAppN _ _) = _`
       (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
     fs [SF ETA_ss, CL_Option_getD_def, CL_Semantics_interp_mkAppN,
       CL_Semantics_foldl_app_map, MAP_APPEND]) >>
  (* Recover the tuple and use the fixed point equation for membership. *)
  `CL_Model_LfpClause L (FST mpC) (CL_Model_tgtClsD d Dc out c)` by
    (qpat_x_assum `CL_Model_EnvModel _ _ _ /\ CL_Model_EnvModelM _ _ _ _`
       (mp_tac o REWRITE_RULE [CL_Model_EnvModelM_def] o CONJUNCT2) >>
     strip_tac >> qpat_x_assum `!D. MEM D (SND mpC) ==> _`
       (mp_tac o Q.SPEC `CL_Model_tgtClsD d Dc out c`) >> simp []) >>
  `(CL_Model_tgtClsM mc pp out c) < (CL_Model_tgtClsD d Dc out c).N` by
    (qpat_x_assum `CL_Model_LfpClause _ _ _` (assume_tac o CONJUNCT1 o REWRITE_RULE [CL_Model_LfpClause_def]) >>
     metis_tac [LESS_LESS_EQ_TRANS]) >>
  `CL_Semantics_IdxOk L ((CL_Model_tgtClsD d Dc out c).u (CL_Model_tgtClsM mc pp out c) (CL_Level_substFn psi
    cvI.levelParams (CL_Model_tgtMajor out c).lvls)) (CL_Model_keyFrame L (CL_Model_tgtOutDsa (FST mpC) envC pp
    out psi c) (CL_Model_tgtRP pp c) (CL_Semantics_consList xs rho)) ((CL_Model_tgtClsD d Dc out c).ids
    (CL_Model_tgtClsM mc pp out c) (CL_Level_substFn psi cvI.levelParams (CL_Model_tgtMajor out c).lvls))` by
    (qpat_x_assum `CL_Model_LfpClause _ _ _` (fn th =>
      assume_tac th >>
      from (inst (CONJUNCT1 (CONJUNCT2 (REWRITE_RULE [CL_Model_LfpClause_def] th)))
        [[`CL_Level_substFn psi cvI.levelParams (CL_Model_tgtMajor out c).lvls`,
          `CL_Model_keyFrame L (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c)
            (CL_Model_tgtRP pp c) (CL_Semantics_consList xs rho)`],[],
         [`CL_Model_tgtClsM mc pp out c`],[]]) ACCEPT_TAC)) >>
  `L.Mem (CL_Semantics_tupW L ((CL_Model_tgtClsD d Dc out c).u (CL_Model_tgtClsM mc pp out c) (CL_Level_substFn
    psi cvI.levelParams (CL_Model_tgtMajor out c).lvls)) (MAP (\e. CL_Semantics_interp L (CL_Semantics_consList
    fs (CL_Semantics_consList xs rho)) (CL_Term_Term_substAV (CL_Model_instTau L envC mpC psi (CL_Model_tgtClsD
    d Dc out c) (CL_Model_tgtMajor out c).lvls (CL_Model_tgtRP pp c) (CL_Model_tgtMajor out c).ds) e (SND
    ctor))) ((CL_Model_tgtClsD d Dc out c).resIdx (CL_Level_substFn psi cvI.levelParams (CL_Model_tgtMajor out
    c).lvls) (CL_Model_tgtClsM mc pp out c) j))) (CL_Model_LfpDatum_idx L (CL_Model_tgtClsD d Dc out c)
    (CL_Level_substFn psi cvI.levelParams (CL_Model_tgtMajor out c).lvls) (CL_Model_keyFrame L
    (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c) (CL_Model_tgtRP pp c) (CL_Semantics_consList xs rho))
    (CL_Model_tgtClsM mc pp out c))` by
    (simp [CL_Model_LfpDatum_idx_def] >> irule CL_Semantics_tupW_mem >> simp []) >>
  `CL_Semantics_isOfW L ((CL_Model_tgtClsD d Dc out c).u (CL_Model_tgtClsM mc pp out c) (CL_Level_substFn psi
    cvI.levelParams (CL_Model_tgtMajor out c).lvls)) (CL_Model_tgtClsNIdx d pp out c) (CL_Semantics_tupW L
    ((CL_Model_tgtClsD d Dc out c).u (CL_Model_tgtClsM mc pp out c) (CL_Level_substFn psi cvI.levelParams
    (CL_Model_tgtMajor out c).lvls)) (MAP (\e. CL_Semantics_interp L (CL_Semantics_consList fs
    (CL_Semantics_consList xs rho)) (CL_Term_Term_substAV (CL_Model_instTau L envC mpC psi (CL_Model_tgtClsD d
    Dc out c) (CL_Model_tgtMajor out c).lvls (CL_Model_tgtRP pp c) (CL_Model_tgtMajor out c).ds) e (SND ctor)))
    ((CL_Model_tgtClsD d Dc out c).resIdx (CL_Level_substFn psi cvI.levelParams (CL_Model_tgtMajor out c).lvls)
    (CL_Model_tgtClsM mc pp out c) j))) = (MAP (\e. CL_Semantics_interp L (CL_Semantics_consList fs
    (CL_Semantics_consList xs rho)) (CL_Term_Term_substAV (CL_Model_instTau L envC mpC psi (CL_Model_tgtClsD d
    Dc out c) (CL_Model_tgtMajor out c).lvls (CL_Model_tgtRP pp c) (CL_Model_tgtMajor out c).ds) e (SND ctor)))
    ((CL_Model_tgtClsD d Dc out c).resIdx (CL_Level_substFn psi cvI.levelParams (CL_Model_tgtMajor out c).lvls)
    (CL_Model_tgtClsM mc pp out c) j))` by
    (`CL_Model_tgtClsNIdx d pp out c = LENGTH ((CL_Model_tgtClsD d Dc out c).ids (CL_Model_tgtClsM mc pp out c)
      (CL_Level_substFn psi cvI.levelParams (CL_Model_tgtMajor out c).lvls))` by simp [] >>
     pop_assum SUBST1_TAC >> irule CL_Semantics_isOfW_tupW >> simp [] >>
     qexists_tac `CL_Model_keyFrame L (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c)
        (CL_Model_tgtRP pp c) (CL_Semantics_consList xs rho)` >> simp []) >>
  qpat_x_assum `CL_Model_tgtClsNIdx _ _ _ _ = _` kall_tac >>
  conj_tac >- asm_simp_tac bool_ss [CL_Model_tgtClsFit_def, CL_Model_tgtClsTup_def, CL_Model_tgtClsU_def] >>
  conj_tac >- asm_simp_tac bool_ss [CL_Model_tgtClsTup_def, CL_Model_tgtClsU_def] >>
  conj_tac >- asm_simp_tac bool_ss [CL_Model_tgtClsTup_def, CL_Model_tgtClsU_def] >>
  conj_tac >- asm_simp_tac bool_ss [CL_Model_tgtClsInj_def] >>
  `(CL_Model_tgtClsD d Dc out c).Phi (CL_Level_substFn psi cvI.levelParams (CL_Model_tgtMajor out c).lvls)
    (CL_Model_keyFrame L (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c) (CL_Model_tgtRP pp c)
    (CL_Semantics_consList xs rho)) (CL_Model_LfpDatum_carrier L (CL_Model_tgtClsD d Dc out c) (CL_Level_substFn
    psi cvI.levelParams (CL_Model_tgtMajor out c).lvls) (CL_Model_keyFrame L (CL_Model_tgtOutDsa (FST mpC) envC
    pp out psi c) (CL_Model_tgtRP pp c) (CL_Semantics_consList xs rho))) (CL_Model_tgtClsM mc pp out c) =
      CL_Model_LfpDatum_carrier L (CL_Model_tgtClsD d Dc out c) (CL_Level_substFn psi cvI.levelParams
        (CL_Model_tgtMajor out c).lvls) (CL_Model_keyFrame L (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c)
        (CL_Model_tgtRP pp c) (CL_Semantics_consList xs rho)) (CL_Model_tgtClsM mc pp out c)` by
    (from (inst CL_Model_LfpClause_carrier_eq
      [[`L`],[],[`FST mpC`,`(CL_Model_tgtClsD d Dc out c)`],[],[`(CL_Level_substFn psi cvI.levelParams
        (CL_Model_tgtMajor out c).lvls)`,`(CL_Model_keyFrame L (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c)
        (CL_Model_tgtRP pp c) (CL_Semantics_consList xs rho))`],[],[`(CL_Model_tgtClsM mc pp out c)`],[]])
        ACCEPT_TAC) >>
  `CL_SetTheory_InTupleSpace L ((CL_Model_tgtClsD d Dc out c).w (CL_Level_substFn psi cvI.levelParams
    (CL_Model_tgtMajor out c).lvls)) (CL_Model_tgtClsD d Dc out c).N
      (CL_Model_LfpDatum_idx L (CL_Model_tgtClsD d Dc out c) (CL_Level_substFn psi cvI.levelParams
        (CL_Model_tgtMajor out c).lvls) (CL_Model_keyFrame L (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c)
        (CL_Model_tgtRP pp c) (CL_Semantics_consList xs rho))) (CL_Model_LfpDatum_carrier L (CL_Model_tgtClsD d
        Dc out c) (CL_Level_substFn psi cvI.levelParams (CL_Model_tgtMajor out c).lvls) (CL_Model_keyFrame L
        (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c) (CL_Model_tgtRP pp c) (CL_Semantics_consList xs rho)))`
        by
    (simp [CL_Model_LfpDatum_carrier_def, CL_SetTheory_lfpTuple_mem]) >>
  from (inst CL_Model_LfpClause_fibre_holes
    [[`L`],[],[`FST mpC`,`(CL_Model_tgtClsD d Dc out c)`],[],[`(CL_Level_substFn psi cvI.levelParams
      (CL_Model_tgtMajor out c).lvls)`,`(CL_Model_keyFrame L (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c)
      (CL_Model_tgtRP pp c) (CL_Semantics_consList xs rho))`],[],[`CL_Model_LfpDatum_carrier L (CL_Model_tgtClsD
      d Dc out c) (CL_Level_substFn psi cvI.levelParams (CL_Model_tgtMajor out c).lvls) (CL_Model_keyFrame L
      (CL_Model_tgtOutDsa (FST mpC) envC pp out psi c) (CL_Model_tgtRP pp c) (CL_Semantics_consList xs
      rho))`],[],
     [`(CL_Model_tgtClsM mc pp out c)`],[],[`(CL_Semantics_tupW L ((CL_Model_tgtClsD d Dc out c).u
       (CL_Model_tgtClsM mc pp out c) (CL_Level_substFn psi cvI.levelParams (CL_Model_tgtMajor out c).lvls))
       (MAP (\e. CL_Semantics_interp L (CL_Semantics_consList fs (CL_Semantics_consList xs rho))
       (CL_Term_Term_substAV (CL_Model_instTau L envC mpC psi (CL_Model_tgtClsD d Dc out c) (CL_Model_tgtMajor
       out c).lvls (CL_Model_tgtRP pp c) (CL_Model_tgtMajor out c).ds) e (SND ctor))) ((CL_Model_tgtClsD d Dc
       out c).resIdx (CL_Level_substFn psi cvI.levelParams (CL_Model_tgtMajor out c).lvls) (CL_Model_tgtClsM mc
       pp out c) j)))`],[],[`(CL_Model_tgtClsD d Dc out c).inj (CL_Level_substFn psi cvI.levelParams
       (CL_Model_tgtMajor out c).lvls) (CL_Model_tgtClsM mc pp out c) j fs`]]) mp_tac >>
  asm_simp_tac bool_ss [CL_Model_tgtClsInj_def, CL_Model_tgtClsTup_def, CL_Model_tgtClsU_def] >>
  metis_tac []
QED
end
