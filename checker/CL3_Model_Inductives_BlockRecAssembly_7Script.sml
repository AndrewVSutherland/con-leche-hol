Theory CL3_Model_Inductives_BlockRecAssembly_7
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_BlockShape CLT_Kernel_CoreDefs
  CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CLT_Term_Syntax
  CLT3_Kernel_Env CLT_Model_Env_EnvModel CLT_Semantics_WellDenoted CLT_SetTheory_Core CLT_Verify_Denote_VClosed
  CLT_Model_Env_Laws CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Verify_Inductives_NestedRead CLT_Semantics_Tower_TowerKit CL_Kernel_ExprOps_1 CLT_Kernel_Basis_Names
  CLT_Verify_EnvWF CLT_Verify_Denote CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2
  CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4 CL3_Semantics_Tower_BlockRecTower_1
  CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4
  CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6 CL3_Kernel_Inductives_BlockInstall_1
  CL3_Kernel_TypeChecker_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3
  CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7
  CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3
  CL3_Model_Env_EnvModelM_4 CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2
  CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Model_Inductives_DeclBlock_1
  CL3_Model_Inductives_DeclBlock_2 CL3_Model_Inductives_DeclBlock_3 CL3_Model_Inductives_DeclBlock_4
  CL3_Model_Inductives_DeclBlock_5 CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Model_Inductives_BlockStageRec_1 CL3_Model_Inductives_BlockStageRec_2
  CL3_Model_Inductives_BlockStageRec_3 CL3_Model_Inductives_BlockStageRec_4
  CL3_Model_Inductives_BlockStageRec_5 CL3_Model_Inductives_BlockStageRec_6 CL3_Model_Inductives_BlockRecLaw_1
  CL3_Model_Inductives_BlockRecLaw_2 CL3_Model_Inductives_BlockRecLaw_3 CL3_Model_Inductives_BlockRecLaw_4
  CL3_Model_Inductives_BlockRecLaw_5 CL3_Model_Inductives_BlockRecLaw_6 CL3_Model_Inductives_BlockRecLaw_7
  CL3_Model_Inductives_BlockRecLaw_8 CL3_Model_Inductives_BlockRecLaw_9 CL3_Model_Inductives_BlockRecLaw_10
  CL3_Model_Inductives_BlockRecAssembly_1 CL3_Model_Inductives_BlockRecAssembly_2
  CL3_Model_Inductives_BlockRecAssembly_3 CL3_Model_Inductives_BlockRecAssembly_4
  CL3_Model_Inductives_BlockRecAssembly_5 CL3_Model_Inductives_BlockRecAssembly_6
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.AtStreamRules  Model_Inductives_BlockRecAssembly.lean:239 *)
Definition CL_Model_AtStreamRules_def:
  (CL_Model_AtStreamRules : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list -> (num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) -> CL_BlockShape -> (CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list -> ((CL_Name -> num) -> num) -> ((CL_Name -> num) -> CL_Term_Term list) -> (num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> CL_RecRuleFire) -> ((CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> num -> CL_ConstantVal # num -> CL_Expr -> CL_RecRule -> bool) -> bool)
    (L:'V CL_SetTheory_ops)
    (envC:CL_Env)
    (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)
    (R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list)
    (p:CL_BlockShape)
    (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list)
    (s:(CL_Name -> num) -> num)
    (eqs:(CL_Name -> num) -> CL_Term_Term list)
    (fireOf:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> CL_RecRuleFire)
    (P:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> (CL_Name -> num) -> num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> num -> CL_ConstantVal # num -> CL_Expr -> CL_RecRule -> bool) <=>
    !(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
      CL_Model_EnvModel L (CL_consBlockRecsR R p 0 rs envC) m3 ==>
      m3 = CL_Model_blockRecAcv (FST mpC) envC rs s eqs ==>
      (!(phi:CL_Name -> num) (j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
         oEL j rs = SOME r ==>
         (!(i:num) (ctor:CL_ConstantVal # num) (rhs:CL_Expr).
            oEL i (SND (SND (SND r))) = SOME ctor ==>
            oEL i (FST (SND r)) = SOME rhs ==>
            P m3 phi j r i ctor rhs
              (<| ctor := (FST ctor).name ; nfields := SND ctor ; fire := fireOf j r ; rhs := rhs |> : CL_RecRule)))
End

(* Lean: ConLeche.Model.blockRecStaged_runR  Model_Inductives_BlockRecAssembly.lean:260 *)
fun exact_assumption (g as (_,w)) =
  (first_assum ACCEPT_TAC ORELSE (fn _ => raise Fail (term_to_string w))) g;

Theorem CL_Model_blockRecStaged_runR:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(p:CL_BlockShape)
         (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num)
         (s:(CL_Name -> num) -> num) (eqs:(CL_Name -> num) -> CL_Term_Term list).
          CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
          (!(rc:CL_RecShape). MEM rc p.recs ==> ~MEM rc.cvR.name CL_reservedBasisNames) ==>
          ALL_DISTINCT
            (MAP (\(x:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))). (FST x).name)
               rs) ==>
          (!(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list)
            (fireOf:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> CL_RecRuleFire).
             CL_RecRulesShape R rs fireOf ==>
             CL_Model_NestedFiresOk envC p rs fireOf ==>
             (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                MEM r rs ==>
                (!(ctor:CL_ConstantVal # num).
                   MEM ctor (SND (SND (SND r))) ==>
                   (?cvj cnP cnF iT.
                      CL_Env_findQ envC (FST ctor).name = SOME (CL_ConstantInfo_ctorInfo cvj cnP cnF iT)))) ==>
             CL_Model_BlockRecLeafOk L envC (FST mpC) rs s eqs ==>
             CL_Model_AtStreamRules L envC mpC R p rs s eqs fireOf
               (\(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (phi:CL_Name -> num) (j:num)
                 (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)))
                 (x1:num) (x2:CL_ConstantVal # num) (x3:CL_Expr) (rl:CL_RecRule).
                  CL_Model_RecRuleLaw L (CL_consBlockRecsR R p 0 rs envC) m3 phi (FST r).name (FST r)
                    (CL_BlockShape_majorIdxAt p j) (CL_BlockShape_rulePrefixAt p j) (FST (R j r)) rl) ==>
             CL_Model_BlockRecStagedAt L envC (CL_consBlockRecsR R p 0 rs envC) mpC)))
Proof
  rpt strip_tac >>
  `!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))). MEM r rs ==> CL_Env_findQ envC (FST r).name = NONE`
    by metis_tac [CL_recStage_cvFacts] >>
  `!(n:CL_Name). (!(r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))). MEM r rs ==> n <> (FST r).name) ==>
       CL_Model_blockRecAcv (FST (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)) envC rs s eqs n = FST mpC n`
    by simp [CL_Model_blockRecAcv_of_notin] >>
  `CL_EnvWF envC` by fs [CL_Model_EnvModel_def] >>
  sg `CL_EnvWF (CL_consBlockRecsR R p 0 rs envC)` >- (
    mp_tac (Q.SPECL [`CL_CheckMode_verified`, `FF`, `envC`, `p`, `rs`]
      CL_recStage_envWF_consR) >>
    impl_tac >- exact_assumption >>
    impl_tac >- exact_assumption >>
    disch_then (qspecl_then [`R`, `fireOf`] mp_tac) >>
    impl_tac >- exact_assumption >>
    impl_tac >- (
      PURE_REWRITE_TAC [CL_NestedRead_def, REFL_CLAUSE, AND_CLAUSES] >>
      BETA_TAC >>
      qpat_assum `CL_Model_NestedFiresOk _ _ _ _`
        (ACCEPT_TAC o PURE_REWRITE_RULE [CL_Model_NestedFiresOk_def])) >>
    disch_then ACCEPT_TAC) >>
  qpat_assum `CL_SetTheory L` (fn th =>
    mp_tac (Q.SPECL [`R`, `p`, `rs`, `envC`,
      `CL_Model_blockRecAcv (FST (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)) envC rs s eqs`, `mpC`]
      (MATCH_MP CL_Model_blockRecStaged_of th))) >>
  impl_tac >- (conj_tac >> exact_assumption) >>
  impl_tac >- exact_assumption >>
  impl_tac >- exact_assumption >>
  impl_tac >- metis_tac [CL_recStage_names] >>
  impl_tac >- metis_tac [CL_recStage_opName] >>
  impl_tac >- metis_tac [CL_recStage_facts, CL_recStage_reserved,
                         CL_litShapeAt_of_reservedRec] >>
  impl_tac >- exact_assumption >>
  qpat_assum `CL_SetTheory L` (fn th =>
    mp_tac (Q.SPECL [`envC`, `mpC`] (MATCH_MP CL_Model_BlockRecLeafOk_stored th))) >>
  impl_tac >- (conj_tac >> exact_assumption) >>
  disch_then (qspecl_then [`rs`, `s`, `eqs`] mp_tac) >>
  impl_tac >- exact_assumption >>
  impl_tac >- exact_assumption >>
  disch_tac >>
  impl_tac >- metis_tac [] >>
  impl_tac >- metis_tac [] >>
  impl_tac >- metis_tac [] >>
  impl_tac >- (
    qpat_assum `CL_SetTheory L` (fn th =>
      mp_tac (Q.SPECL [`envC`, `mpC`] (MATCH_MP CL_Model_hrd_of_pre th))) >>
    impl_tac >- (conj_tac >> exact_assumption) >>
    disch_then (qspecl_then [`p`, `rs`, `FF`,
      `CL_Model_blockRecAcv (FST (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)) envC rs s eqs`, `LENGTH rs`, `s`,
      `CL_Model_blockRecTyAV (FST (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)) envC rs`, `eqs`] mp_tac) >>
    impl_tac >- exact_assumption >>
    impl_tac >- REFL_TAC >>
    impl_tac >- (
      qpat_assum `CL_SetTheory L` (fn th =>
        mp_tac (Q.SPECL [`envC`, `mpC`] (MATCH_MP CL_Model_recStage_tyPis th))) >>
      impl_tac >- (conj_tac >> exact_assumption) >>
      disch_then (qspecl_then [`p`, `rs`, `FF`] mp_tac) >>
      simp [] >> metis_tac []) >>
    impl_tac >- metis_tac [CL_Model_blockRecAcv_at] >>
    impl_tac >- (
      qpat_assum `CL_Model_BlockRecLeafOk _ _ _ _ _ _`
        (ACCEPT_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
          PURE_REWRITE_RULE [CL_Model_BlockRecLeafOk_def])) >>
    disch_then ACCEPT_TAC) >>
  impl_tac >- metis_tac [CL_recStage_bareCons_envWF] >>
  impl_tac >- exact_assumption >>
  impl_tac >- exact_assumption >>
  disch_then (qspec_then `fireOf` mp_tac) >>
  impl_tac >- exact_assumption >>
  impl_tac >- (
    qpat_assum `CL_SetTheory L` (fn th =>
      mp_tac (Q.SPECL [`R`, `p`, `rs`, `envC`,
        `CL_Model_blockRecAcv (FST (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list)) envC rs s eqs`, `mpC`]
        (MATCH_MP CL_Model_hrecP_ofR th))) >>
    impl_tac >- (conj_tac >> exact_assumption) >>
    disch_then (qspec_then `fireOf` mp_tac) >>
    impl_tac >- exact_assumption >>
    impl_tac >- exact_assumption >>
    impl_tac >- exact_assumption >>
    impl_tac >- (
      qpat_assum `CL_Model_AtStreamRules _ _ _ _ _ _ _ _ _ _`
        (ACCEPT_TAC o BETA_RULE o PURE_REWRITE_RULE [CL_Model_AtStreamRules_def])) >>
    disch_then ACCEPT_TAC) >>
  impl_tac >- metis_tac [CL_recStage_reserved] >>
  rewrite_tac [CL_Model_BlockRecStagedAt_def] >> disch_then ACCEPT_TAC
QED
