Theory CL3_Model_Inductives_BlockRecData_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_BlockShape
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Level CLT_Kernel_Name CLT_Model_Env_EnvModel
  CLT_Model_Env_Laws CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit CLT_Semantics_WellDenoted
  CLT_SetTheory_Core CLT_SetTheory_Derive_Pt CLT_Term_Subst CLT_Term_Syntax CLT_Verify_Denote
  CLT_Verify_Denote_Lemmas CLT_Verify_Denote_VClosed CLT_Verify_Level CLT3_Kernel_Env
  CLT3_Kernel_Inductives_StructParts CLT_Kernel_ExprOps CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS
  CL_T3Triple CL3_Model_Inductives_BlockRecLaw_1 CL3_Model_Inductives_BlockRecLaw_2
  CL3_Model_Inductives_BlockRecLaw_3 CL3_Model_Inductives_BlockRecLaw_4 CL3_Model_Inductives_BlockRecLaw_5
  CL3_Model_Inductives_BlockRecLaw_6 CL3_Model_Inductives_BlockRecLaw_7 CL3_Model_Inductives_BlockRecLaw_8
  CL3_Model_Inductives_BlockRecLaw_9 CL3_Model_Inductives_BlockRecLaw_10 CL3_Model_Inductives_BlockRecMem_1
  CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4
  CL3_Model_Inductives_BlockStageRec_1 CL3_Model_Inductives_BlockStageRec_2
  CL3_Model_Inductives_BlockStageRec_3 CL3_Model_Inductives_BlockStageRec_4
  CL3_Model_Inductives_BlockStageRec_5 CL3_Model_Inductives_BlockStageRec_6 CL3_Semantics_Tower_BlockRecTower_1
  CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4
  CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2
  CL3_Semantics_Tower_SumTower_3 CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5
  CL3_Semantics_Tower_SumTower_6 CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8
  CL3_Semantics_Tower_SumTower_9 CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11
  CL3_Semantics_Tower_SumTower_12 CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14
  CL3_Semantics_Tower_SumTower_15 CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17
  CL3_Semantics_Tower_SumTower_18 CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20
  CL3_Semantics_Tower_SumTower_21 CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23
  CL3_Semantics_Tower_SumTower_24 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2 CL3_Verify_Inductives_BlockWF_3
  CL3_Verify_Inductives_BlockWF_4 CL3_Kernel_TypeChecker_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_Inductives_BlockRecAssembly_1
  CL3_Model_Inductives_BlockRecAssembly_2 CL3_Model_Inductives_BlockRecAssembly_3
  CL3_Model_Inductives_BlockRecAssembly_4 CL3_Model_Inductives_BlockRecAssembly_6
  CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.BlockRuleFire  Model_Inductives_BlockRecData.lean:747 *)
Definition CL_Model_BlockRuleFire_def:
  (CL_Model_BlockRuleFire : 'V CL_SetTheory_ops -> (num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) -> CL_Env -> CL_BlockShape -> (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> CL_RecRule -> CL_Level list -> (CL_ConstantVal -> num -> CL_Level list -> (num -> 'V) -> CL_Term_Term list -> CL_Term_Term list -> bool) -> bool)
    (L:'V CL_SetTheory_ops)
    (R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list)
    (envC:CL_Env)
    (p:CL_BlockShape)
    (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list)
    (m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (j:num)
    (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)))
    (rl:CL_RecRule)
    (us:CL_Level list)
    (P:CL_ConstantVal -> num -> CL_Level list -> (num -> 'V) -> CL_Term_Term list -> CL_Term_Term list -> bool) <=>
    !(cvj:CL_ConstantVal) (cnP:num) (cnF:num) (iT:CL_Name).
      CL_Env_findQ (CL_consBlockRecsR R p 0 rs envC) rl.ctor =
        SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT) ==>
      (!(usj:CL_Level list) (rho:num -> 'V) (xs:CL_Term_Term list) (ys:CL_Term_Term list) (TVa:CL_Term_Term) (TVja:CL_Term_Term) (restR:CL_Term_Term) (restC:CL_Term_Term).
         LENGTH xs = CL_BlockShape_majorIdxAt p j ==>
         LENGTH ys = cnP + rl.nfields ==>
         LENGTH usj = LENGTH cvj.levelParams ==>
         CL_Level_substFn phi cvj.levelParams usj =
           CL_Level_substFn phi cvj.levelParams
             (FST
                (CL_recFireComparands rl cnP (FST r).levelParams us cvj.levelParams []
                   (CL_BlockShape_rulePrefixAt p j))) ==>
         (!(y:CL_Term_Term). MEM y ys ==> CL_Semantics_WellDenoted L rho y) ==>
         (CL_Semantics_interp L rho
            (CL_Term_Term_mkAppN (m3 rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys) =
            CL_SetTheory_pt L ==>
          CL_Model_IotaIndexPin L rho restC cnP (CL_BlockShape_majorIdxAt p j)
            (CL_BlockShape_rulePrefixAt p j)
            xs) ==>
         CL_Verify_denote m3 (CL_consBlockRecsR R p 0 rs envC) phi 0
           (CL_Expr_instantiateLevelParams (FST r).levelParams us (FST r).type) =
           SOME TVa ==>
         CL_Verify_denote m3 (CL_consBlockRecsR R p 0 rs envC) phi 0
           (CL_Expr_instantiateLevelParams cvj.levelParams usj cvj.type) =
           SOME TVja ==>
         CL_Model_TeleFitPA L rho TVa
           (xs ++ [CL_Term_Term_mkAppN (m3 rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys])
           restR ==>
         CL_Model_TeleFitPA L rho TVja ys restC ==>
         P cvj cnP usj rho xs ys)
End

(* Lean: ConLeche.Model.BlockRuleBase  Model_Inductives_BlockRecData.lean:787 *)
Definition CL_Model_BlockRuleBase_def:
  (CL_Model_BlockRuleBase : 'V CL_SetTheory_ops -> (num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) -> CL_Env -> CL_BlockShape -> (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> ((CL_Name -> num) -> num -> CL_Term_Term list) -> ((CL_Name -> num) -> num -> num -> CL_Term_Term list) -> ((CL_Name -> num) -> num -> num -> CL_Term_Term list) -> ((CL_Name -> num) -> num -> num -> CL_Term_Term list) -> ((CL_Name -> num) -> num -> num -> CL_Term_Term) -> ((CL_Name -> num) -> num -> num -> CL_Term_Term) -> ((CL_Name -> num) -> num -> CL_Term_Term) -> CL_Term_Term -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> num -> num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> CL_RecRule -> CL_Level list -> CL_ConstantVal -> num -> CL_Level list -> (num -> 'V) -> CL_Term_Term list -> CL_Term_Term list -> bool)
    (L:'V CL_SetTheory_ops)
    (R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list)
    (envC:CL_Env)
    (p:CL_BlockShape)
    (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list)
    (pdoms0:(CL_Name -> num) -> num -> CL_Term_Term list)
    (fdoms0:(CL_Name -> num) -> num -> num -> CL_Term_Term list)
    (es0:(CL_Name -> num) -> num -> num -> CL_Term_Term list)
    (ihs:(CL_Name -> num) -> num -> num -> CL_Term_Term list)
    (mk0:(CL_Name -> num) -> num -> num -> CL_Term_Term)
    (Rb0:(CL_Name -> num) -> num -> num -> CL_Term_Term)
    (leaf:(CL_Name -> num) -> num -> CL_Term_Term)
    (Ra:CL_Term_Term)
    (m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (j:num)
    (i:num)
    (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)))
    (rl:CL_RecRule)
    (us:CL_Level list)
    (cvj:CL_ConstantVal)
    (cnP:num)
    (usj:CL_Level list)
    (rho:num -> 'V)
    (xs:CL_Term_Term list)
    (ys:CL_Term_Term list) <=>
    (CL_Semantics_SpineFit L rho
       (pdoms0 (CL_Level_substFn phi (FST r).levelParams us) j ++
          fdoms0 (CL_Level_substFn phi (FST r).levelParams us) j i)
       (MAP (CL_Semantics_interp L rho) (TAKE (CL_BlockShape_rulePrefixAt p j) xs) ++
          MAP (CL_Semantics_interp L rho) (DROP cnP ys)) /\
     MAP
       (CL_Semantics_interp L
          (CL_Semantics_consList
             (MAP (CL_Semantics_interp L rho) (TAKE (CL_BlockShape_rulePrefixAt p j) xs) ++
                MAP (CL_Semantics_interp L rho) (DROP cnP ys))
             rho))
       (es0 (CL_Level_substFn phi (FST r).levelParams us) j i) =
       MAP (CL_Semantics_interp L rho) (DROP (CL_BlockShape_rulePrefixAt p j) xs) /\
     CL_Semantics_interp L
       (CL_Semantics_consList
          (MAP (CL_Semantics_interp L rho) (TAKE (CL_BlockShape_rulePrefixAt p j) xs) ++
             MAP (CL_Semantics_interp L rho) (DROP cnP ys))
          rho)
       (mk0 (CL_Level_substFn phi (FST r).levelParams us) j i) =
       CL_Semantics_interp L rho
         (CL_Term_Term_mkAppN (m3 rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys) /\
     (!(a:num -> 'V).
        (!(c':num).
           c' < LENGTH rs ==>
           CL_Semantics_interp L rho (leaf (CL_Level_substFn phi (FST r).levelParams us) c') = a c') ==>
        CL_Semantics_interp L rho
          (CL_Term_Term_mkAppN Ra (TAKE (CL_BlockShape_rulePrefixAt p j) xs ++ DROP cnP ys)) =
          CL_Semantics_interp L
            (CL_Semantics_consList
               (MAP
                  (CL_Semantics_interp L
                     (CL_Model_blockRuleFrame L (LENGTH rs) a rho (CL_BlockShape_rulePrefixAt p j) cnP xs ys))
                  (ihs (CL_Level_substFn phi (FST r).levelParams us) j i))
               (CL_Semantics_consList
                  (MAP (CL_Semantics_interp L rho) (TAKE (CL_BlockShape_rulePrefixAt p j) xs) ++
                     MAP (CL_Semantics_interp L rho) (DROP cnP ys))
                  rho))
            (Rb0 (CL_Level_substFn phi (FST r).levelParams us) j i)) \/
     CL_Semantics_interp L rho
       (CL_Term_Term_mkAppN (leaf (CL_Level_substFn phi (FST r).levelParams us) j)
          (xs ++ [CL_Term_Term_mkAppN (m3 rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys])) =
       CL_SetTheory_pt L /\
     CL_Semantics_interp L rho
       (CL_Term_Term_mkAppN Ra (TAKE (CL_BlockShape_rulePrefixAt p j) xs ++ DROP cnP ys)) =
       CL_SetTheory_pt L) /\
    ((!(a:CL_Term_Term). MEM a xs ==> CL_Semantics_WellDenoted L rho a) ==>
     (!(b:CL_Term_Term). MEM b ys ==> CL_Semantics_WellDenoted L rho b) ==>
     CL_Semantics_WellDenoted L rho
       (CL_Term_Term_mkAppN Ra (TAKE (CL_BlockShape_rulePrefixAt p j) xs ++ DROP cnP ys)))
End

(* Lean: ConLeche.Model.BlockRuleRhsOk  Model_Inductives_BlockRecData.lean:839 *)
Definition CL_Model_BlockRuleRhsOk_def:
  (CL_Model_BlockRuleRhsOk : 'V CL_SetTheory_ops -> (num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) -> CL_Env -> CL_BlockShape -> (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> ((CL_Name -> num) -> num -> CL_Term_Term list) -> ((CL_Name -> num) -> num -> num -> CL_Term_Term list) -> ((CL_Name -> num) -> num -> num -> CL_Term_Term list) -> ((CL_Name -> num) -> num -> num -> CL_Term_Term list) -> ((CL_Name -> num) -> num -> num -> CL_Term_Term) -> ((CL_Name -> num) -> num -> num -> CL_Term_Term) -> ((CL_Name -> num) -> num -> CL_Term_Term) -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> num -> num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> CL_RecRule -> bool)
    (L:'V CL_SetTheory_ops)
    (R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list)
    (envC:CL_Env)
    (p:CL_BlockShape)
    (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list)
    (pdoms0:(CL_Name -> num) -> num -> CL_Term_Term list)
    (fdoms0:(CL_Name -> num) -> num -> num -> CL_Term_Term list)
    (es0:(CL_Name -> num) -> num -> num -> CL_Term_Term list)
    (ihs:(CL_Name -> num) -> num -> num -> CL_Term_Term list)
    (mk0:(CL_Name -> num) -> num -> num -> CL_Term_Term)
    (Rb0:(CL_Name -> num) -> num -> num -> CL_Term_Term)
    (leaf:(CL_Name -> num) -> num -> CL_Term_Term)
    (m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (phi:CL_Name -> num)
    (j:num)
    (i:num)
    (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)))
    (rl:CL_RecRule) <=>
    !(us:CL_Level list).
      LENGTH us = LENGTH (FST r).levelParams ==>
      (?(Ra:CL_Term_Term).
         CL_Verify_denote m3 (CL_consBlockRecsR R p 0 rs envC) phi 0
           (CL_Expr_instantiateLevelParams (FST r).levelParams us rl.rhs) =
           SOME Ra /\
         (!(rho:num -> 'V). CL_Semantics_WellDenoted L rho Ra) /\
         CL_Model_BlockRuleFire L R envC p rs m3 phi j r rl us
           (\(cvj:CL_ConstantVal) (cnP:num) (usj:CL_Level list) (rho:num -> 'V) (xs:CL_Term_Term list) (ys:CL_Term_Term list).
              ((!(a:num -> 'V).
                  (!(c':num).
                     c' < LENGTH rs ==>
                     CL_Semantics_interp L rho (leaf (CL_Level_substFn phi (FST r).levelParams us) c') =
                       a c') ==>
                  CL_Model_BlockRuleDataAt L (LENGTH rs) a
                    (CL_Model_liftDomsK (LENGTH rs) 0
                       (pdoms0 (CL_Level_substFn phi (FST r).levelParams us) j))
                    (CL_Model_liftDomsK (LENGTH rs)
                       (LENGTH (pdoms0 (CL_Level_substFn phi (FST r).levelParams us) j))
                       (fdoms0 (CL_Level_substFn phi (FST r).levelParams us) j i))
                    (MAP
                       (\(e:CL_Term_Term).
                          CL_Term_Term_liftN (LENGTH rs) e
                            (LENGTH (pdoms0 (CL_Level_substFn phi (FST r).levelParams us) j) +
                               LENGTH (fdoms0 (CL_Level_substFn phi (FST r).levelParams us) j i)))
                       (es0 (CL_Level_substFn phi (FST r).levelParams us) j i))
                    (CL_Term_Term_liftN (LENGTH rs) (mk0 (CL_Level_substFn phi (FST r).levelParams us) j i)
                       (LENGTH (pdoms0 (CL_Level_substFn phi (FST r).levelParams us) j) +
                          LENGTH (fdoms0 (CL_Level_substFn phi (FST r).levelParams us) j i)))
                    (ihs (CL_Level_substFn phi (FST r).levelParams us) j i)
                    (CL_Term_Term_liftN (LENGTH rs) (Rb0 (CL_Level_substFn phi (FST r).levelParams us) j i)
                       (LENGTH (pdoms0 (CL_Level_substFn phi (FST r).levelParams us) j) +
                          LENGTH (fdoms0 (CL_Level_substFn phi (FST r).levelParams us) j i) +
                          LENGTH (ihs (CL_Level_substFn phi (FST r).levelParams us) j i)))
                    rho
                    (CL_BlockShape_rulePrefixAt p j)
                    cnP
                    xs
                    ys
                    (m3 rl.ctor (CL_Level_substFn phi cvj.levelParams usj))
                    Ra) \/
               CL_Semantics_interp L rho
                 (CL_Term_Term_mkAppN (leaf (CL_Level_substFn phi (FST r).levelParams us) j)
                    (xs ++ [CL_Term_Term_mkAppN (m3 rl.ctor (CL_Level_substFn phi cvj.levelParams usj)) ys])) =
                 CL_SetTheory_pt L /\
               CL_Semantics_interp L rho
                 (CL_Term_Term_mkAppN Ra (TAKE (CL_BlockShape_rulePrefixAt p j) xs ++ DROP cnP ys)) =
                 CL_SetTheory_pt L) /\
              ((!(a:CL_Term_Term). MEM a xs ==> CL_Semantics_WellDenoted L rho a) ==>
               (!(b:CL_Term_Term). MEM b ys ==> CL_Semantics_WellDenoted L rho b) ==>
               CL_Semantics_WellDenoted L rho
                 (CL_Term_Term_mkAppN Ra (TAKE (CL_BlockShape_rulePrefixAt p j) xs ++ DROP cnP ys)))))
End
