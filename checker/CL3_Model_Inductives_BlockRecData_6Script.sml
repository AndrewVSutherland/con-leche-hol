Theory CL3_Model_Inductives_BlockRecData_6
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT3_Kernel_Inductives_BlockShape CLT_SetTheory_Derive_Pt CLT_Kernel_Expr CLT_Kernel_Name
  CLT_Semantics_Interp CLT_Model_Env_Laws CLT3_Kernel_Env CLT_Semantics_WellDenoted CLT_Kernel_CoreDefs
  CLT_Kernel_Level CLT_Term_Subst CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Verify_Level CLT_Verify_Denote
  CL3_Model_Inductives_BlockRecAssembly_1 CL3_Model_Inductives_BlockRecAssembly_2
  CL3_Model_Inductives_BlockRecAssembly_3 CL3_Model_Inductives_BlockRecAssembly_4
  CL3_Model_Inductives_BlockRecAssembly_5 CL3_Model_Inductives_BlockRecAssembly_6
  CL3_Model_Inductives_BlockRecAssembly_7 CL3_Model_Inductives_BlockRecLaw_1 CL3_Model_Inductives_BlockRecLaw_2
  CL3_Model_Inductives_BlockRecLaw_3 CL3_Model_Inductives_BlockRecLaw_4 CL3_Model_Inductives_BlockRecLaw_5
  CL3_Model_Inductives_BlockRecLaw_6 CL3_Model_Inductives_BlockRecLaw_7 CL3_Model_Inductives_BlockRecLaw_8
  CL3_Model_Inductives_BlockRecLaw_9 CL3_Model_Inductives_BlockRecLaw_10 CL3_Verify_Inductives_BlockWF_1
  CL3_Verify_Inductives_BlockWF_2 CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4
  CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3
  CL3_Model_Inductives_BlockRecMem_4 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Semantics_Tower_BlockRecTower_1
  CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4
  CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Model_Inductives_BlockRecData_1
  CL3_Model_Inductives_BlockRecData_2 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.blockRecRuleLaw_run  Model_Inductives_BlockRecData.lean:896 *)
Theorem CL_Model_blockRecRuleLaw_run:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (s:(CL_Name -> num) -> num) (nCt:num -> num) (pdoms0:(CL_Name -> num) -> num -> CL_Term_Term list) (fdoms0:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (es0:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (ihs:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (mk0:(CL_Name -> num) -> num -> num -> CL_Term_Term) (Rb0:(CL_Name -> num) -> num -> num -> CL_Term_Term) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(FF:num).
          CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
          ALL_DISTINCT
            (MAP (\(x:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))). (FST x).name)
               rs) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             CL_Semantics_BlockRecPre L (s psi) (LENGTH rs) (CL_Model_blockRecTyAV (FST mpC) envC rs psi)
               (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0 psi)
               rho) ==>
          (!(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
             CL_Model_EnvModel L (CL_consBlockRecsR R p 0 rs envC) m3 ==>
             m3 =
               CL_Model_blockRecAcv (FST mpC) envC rs s
                 (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0) ==>
             (!(phi:CL_Name -> num) (j:num) (i:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
                oEL j rs = SOME r ==>
                j < LENGTH rs ==>
                i < nCt j ==>
                (!(rl:CL_RecRule).
                   CL_Model_RecRulePinsOk L (CL_consBlockRecsR R p 0 rs envC) m3 phi (FST r)
                     (CL_BlockShape_rulePrefixAt p j)
                     rl ==>
                   (!(isK:bool).
                      CL_Model_RecRuleKWit L (CL_consBlockRecsR R p 0 rs envC) m3 phi (FST r).name (FST r)
                        (CL_BlockShape_majorIdxAt p j)
                        (CL_BlockShape_rulePrefixAt p j)
                        isK
                        rl ==>
                      CL_Model_RecRuleExtraNK L (CL_consBlockRecsR R p 0 rs envC) m3 phi (FST r).name
                        (FST r)
                        (CL_BlockShape_majorIdxAt p j)
                        (CL_BlockShape_rulePrefixAt p j)
                        isK
                        rl ==>
                      CL_Model_RecRuleFit L (CL_consBlockRecsR R p 0 rs envC) m3 phi (FST r)
                        (CL_BlockShape_majorIdxAt p j)
                        (CL_BlockShape_rulePrefixAt p j)
                        rl ==>
                      CL_Model_BlockRuleRhsOk L R envC p rs pdoms0 fdoms0 es0 ihs mk0 Rb0
                        (CL_Model_blockRecLeafAV (FST mpC) envC rs s
                           (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0))
                        m3
                        phi
                        j
                        i
                        r
                        rl ==>
                      CL_Model_RecRuleLaw L (CL_consBlockRecsR R p 0 rs envC) m3 phi (FST r).name (FST r)
                        (CL_BlockShape_majorIdxAt p j)
                        (CL_BlockShape_rulePrefixAt p j)
                        isK
                        rl))))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt strip_tac >>
  qabbrev_tac `LF = CL_Model_blockRecLeafAV (FST mpC) envC rs s
     (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0)` >>
  `CL_BlockShape_rulePrefixAt p j <= CL_BlockShape_majorIdxAt p j` by
    metis_tac[CL_Model_blockRecHrPle] >>
  `!psi. m3 (FST r).name psi = LF psi j` by
    (qunabbrev_tac `LF` >>
     first_assum (assume_tac o MATCH_MP CL_Model_blockRecHleaf) >>
     first_x_assum (qspecl_then [`R`,`envC`,`p`,`rs`,`s`,`nCt`,`pdoms0`,`fdoms0`,`es0`,`ihs`,`mk0`,`Rb0`,`mpC`] assume_tac) >>
     metis_tac[]) >>
  `!psi rho. CL_Model_BlockIotaAt L (LENGTH rs) j (LF psi)
      (CL_Model_liftDomsK (LENGTH rs) 0 (pdoms0 psi j))
      (CL_Model_liftDomsK (LENGTH rs) (LENGTH (pdoms0 psi j)) (fdoms0 psi j i))
      (MAP (\(e:CL_Term_Term). CL_Term_Term_liftN (LENGTH rs) e (LENGTH (pdoms0 psi j) + LENGTH (fdoms0 psi j i))) (es0 psi j i))
      (CL_Term_Term_liftN (LENGTH rs) (mk0 psi j i) (LENGTH (pdoms0 psi j) + LENGTH (fdoms0 psi j i)))
      (ihs psi j i)
      (CL_Term_Term_liftN (LENGTH rs) (Rb0 psi j i) (LENGTH (pdoms0 psi j) + LENGTH (fdoms0 psi j i) + LENGTH (ihs psi j i)))
      rho` by
    (qunabbrev_tac `LF` >>
     first_assum (mp_tac o MATCH_MP CL_Model_blockRecHiota) >> disch_then (qspecl_then [`envC`,`rs`,`s`,`nCt`,`pdoms0`,`fdoms0`,`es0`,`ihs`,`mk0`,`Rb0`,`mpC`] mp_tac) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     impl_tac >- (rpt strip_tac >> first_x_assum (qspecl_then [`psi`,`rho`] mp_tac) >> simp[]) >>
     disch_then (qspecl_then [`j`,`i`] mp_tac) >> gvs[]) >>
  first_assum (mp_tac o MATCH_MP CL_Model_blockRecRuleLaw_gen) >> disch_then (qspecl_then [`CL_consBlockRecsR R p 0 rs envC`,`m3`] mp_tac) >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`phi`,`(FST r).name`,`FST r`,`CL_BlockShape_majorIdxAt p j`,`CL_BlockShape_rulePrefixAt p j`,`isK`,`rl`,`LENGTH rs`,`j`,`LF`,
    `\psi. CL_Model_liftDomsK (LENGTH rs) 0 (pdoms0 psi j)`,
    `\psi. CL_Model_liftDomsK (LENGTH rs) (LENGTH (pdoms0 psi j)) (fdoms0 psi j i)`,
    `\psi. MAP (\(e:CL_Term_Term). CL_Term_Term_liftN (LENGTH rs) e (LENGTH (pdoms0 psi j) + LENGTH (fdoms0 psi j i))) (es0 psi j i)`,
    `\psi. ihs psi j i`,
    `\psi. CL_Term_Term_liftN (LENGTH rs) (mk0 psi j i) (LENGTH (pdoms0 psi j) + LENGTH (fdoms0 psi j i))`,
    `\psi. CL_Term_Term_liftN (LENGTH rs) (Rb0 psi j i) (LENGTH (pdoms0 psi j) + LENGTH (fdoms0 psi j i) + LENGTH (ihs psi j i))`] mp_tac) >>
  BETA_TAC >>
  rpt (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then irule >>
  rpt strip_tac >>
  qpat_x_assum `CL_Model_BlockRuleRhsOk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[CL_Model_BlockRuleRhsOk_def, CL_Model_BlockRuleFire_def]
QED

(* Lean: ConLeche.Model.blockRecHnew_of  Model_Inductives_BlockRecData.lean:930 *)
Theorem CL_Model_blockRecHnew_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (s:(CL_Name -> num) -> num) (nCt:num -> num) (pdoms0:(CL_Name -> num) -> num -> CL_Term_Term list) (fdoms0:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (es0:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (ihs:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (mk0:(CL_Name -> num) -> num -> num -> CL_Term_Term) (Rb0:(CL_Name -> num) -> num -> num -> CL_Term_Term) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(FF:num).
          CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
          ALL_DISTINCT
            (MAP (\(x:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))). (FST x).name)
               rs) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             CL_Semantics_BlockRecPre L (s psi) (LENGTH rs) (CL_Model_blockRecTyAV (FST mpC) envC rs psi)
               (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0 psi)
               rho) ==>
          (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL j rs = SOME r ==> LENGTH (SND (SND (SND r))) <= nCt j) ==>
          (!(fireOf:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> CL_RecRuleFire).
             CL_Model_AtStreamRules L envC mpC R p rs s
               (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0) fireOf
               (\(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (phi:CL_Name -> num) (j:num)
                 (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)))
                 (x1:num) (x2:CL_ConstantVal # num) (x3:CL_Expr) (rl:CL_RecRule).
                  CL_Model_RecRulePinsOk L (CL_consBlockRecsR R p 0 rs envC) m3 phi (FST r)
                    (CL_BlockShape_rulePrefixAt p j) rl) ==>
             CL_Model_AtStreamRules L envC mpC R p rs s
               (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0) fireOf
               (\(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (phi:CL_Name -> num) (j:num)
                 (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)))
                 (x1:num) (x2:CL_ConstantVal # num) (x3:CL_Expr) (rl:CL_RecRule).
                  CL_Model_RecRuleKWit L (CL_consBlockRecsR R p 0 rs envC) m3 phi (FST r).name (FST r)
                    (CL_BlockShape_majorIdxAt p j) (CL_BlockShape_rulePrefixAt p j) (FST (R j r)) rl /\
                  CL_Model_RecRuleExtraNK L (CL_consBlockRecsR R p 0 rs envC) m3 phi (FST r).name (FST r)
                    (CL_BlockShape_majorIdxAt p j) (CL_BlockShape_rulePrefixAt p j) (FST (R j r)) rl) ==>
             CL_Model_AtStreamRules L envC mpC R p rs s
               (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0) fireOf
               (\(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (phi:CL_Name -> num) (j:num)
                 (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)))
                 (x1:num) (x2:CL_ConstantVal # num) (x3:CL_Expr) (rl:CL_RecRule).
                  CL_Model_RecRuleFit L (CL_consBlockRecsR R p 0 rs envC) m3 phi (FST r)
                    (CL_BlockShape_majorIdxAt p j) (CL_BlockShape_rulePrefixAt p j) rl) ==>
             CL_Model_AtStreamRules L envC mpC R p rs s
               (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0) fireOf
               (\(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (phi:CL_Name -> num) (j:num)
                 (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)))
                 (i:num) (x2:CL_ConstantVal # num) (x3:CL_Expr) (rl:CL_RecRule).
                  CL_Model_BlockRuleRhsOk L R envC p rs pdoms0 fdoms0 es0 ihs mk0 Rb0
                    (CL_Model_blockRecLeafAV (FST mpC) envC rs s
                       (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0))
                    m3 phi j i r rl) ==>
             CL_Model_AtStreamRules L envC mpC R p rs s
               (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0) fireOf
               (\(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (phi:CL_Name -> num) (j:num)
                 (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)))
                 (x1:num) (x2:CL_ConstantVal # num) (x3:CL_Expr) (rl:CL_RecRule).
                  CL_Model_RecRuleLaw L (CL_consBlockRecsR R p 0 rs envC) m3 phi (FST r).name (FST r)
                    (CL_BlockShape_majorIdxAt p j) (CL_BlockShape_rulePrefixAt p j) (FST (R j r)) rl))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> rpt gen_tac >> rpt strip_tac >>
  first_assum (assume_tac o MATCH_MP CL_Model_blockRecRuleLaw_run) >>
  pop_assum (fn run =>
  pop_assum (fn hrhs => pop_assum (fn hfit => pop_assum (fn hextra => pop_assum (fn hpins =>
  let val rw = REWRITE_RULE [CL_Model_AtStreamRules_def] in
    PURE_REWRITE_TAC [CL_Model_AtStreamRules_def] >> BETA_TAC >> rpt (gen_tac ORELSE disch_tac) >>
    `j < LENGTH rs` by gvs[oEL_EQ_EL] >>
    `i < nCt j` by
      (`i < LENGTH (SND (SND (SND r)))` by gvs[oEL_EQ_EL] >>
       qpat_x_assum `!j r. oEL j rs = SOME r ==> _` (drule_then assume_tac) >> gvs[]) >>
    metis_tac[run, rw hrhs, rw hfit, rw hextra, rw hpins]
  end))))) 
QED
