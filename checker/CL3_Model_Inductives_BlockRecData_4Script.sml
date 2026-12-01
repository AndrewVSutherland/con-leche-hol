Theory CL3_Model_Inductives_BlockRecData_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT3_Kernel_Inductives_BlockShape CLT_Term_Subst CLT3_Kernel_Env CL3_Model_Inductives_BlockRecAssembly_1
  CL3_Model_Inductives_BlockRecAssembly_2 CL3_Model_Inductives_BlockRecAssembly_3
  CL3_Model_Inductives_BlockRecAssembly_4 CL3_Model_Inductives_BlockRecAssembly_5
  CL3_Model_Inductives_BlockRecAssembly_6 CL3_Verify_Inductives_BlockWF_1 CL3_Verify_Inductives_BlockWF_2
  CL3_Verify_Inductives_BlockWF_3 CL3_Verify_Inductives_BlockWF_4 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Model_Inductives_BlockRecLaw_1 CL3_Model_Inductives_BlockRecLaw_2 CL3_Model_Inductives_BlockRecLaw_3
  CL3_Model_Inductives_BlockRecLaw_4 CL3_Model_Inductives_BlockRecLaw_5 CL3_Model_Inductives_BlockRecLaw_6
  CL3_Model_Inductives_BlockRecLaw_7 CL3_Model_Inductives_BlockRecLaw_8 CL3_Model_Inductives_BlockRecLaw_9
  CL3_Model_Inductives_BlockRecLaw_10 CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2
  CL3_Model_Inductives_BlockRecMem_3 CL3_Model_Inductives_BlockRecMem_4 CL3_Semantics_Tower_BlockRecTower_1
  CL3_Semantics_Tower_BlockRecTower_2 CL3_Semantics_Tower_BlockRecTower_3 CL3_Semantics_Tower_BlockRecTower_4
  CL3_Semantics_Tower_BlockRecTower_5 CL3_Semantics_Tower_BlockRecTower_6 CL3_Verify_Inductives_RecStage_1
  CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3 CL3_Verify_Inductives_BlockRecRun_1
  CL3_Verify_Inductives_BlockRecRun_2 CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem blockRecData_oEL_map:
  !xs i f. oEL i (MAP f xs) = OPTION_MAP f (oEL i xs)
Proof
  Induct >> Cases_on `i` >> simp [oEL_def]
QED

(* Lean: ConLeche.Model.blockRecHleaf  Model_Inductives_BlockRecData.lean:698 *)
Theorem CL_Model_blockRecHleaf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(R:num -> CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list)) -> bool # CL_RecRule list) (envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (s:(CL_Name -> num) -> num) (nCt:num -> num) (pdoms0:(CL_Name -> num) -> num -> CL_Term_Term list) (fdoms0:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (es0:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (ihs:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (mk0:(CL_Name -> num) -> num -> num -> CL_Term_Term) (Rb0:(CL_Name -> num) -> num -> num -> CL_Term_Term) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(m3:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L (CL_consBlockRecsR R p 0 rs envC) m3 ==>
          m3 =
            CL_Model_blockRecAcv (FST mpC) envC rs s
              (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0) ==>
          ALL_DISTINCT
            (MAP (\(x:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))). (FST x).name)
               rs) ==>
          (!(j:num) (r:CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))).
             oEL j rs = SOME r ==>
             (!(psi:CL_Name -> num).
                m3 (FST r).name psi =
                  CL_Model_blockRecLeafAV (FST mpC) envC rs s
                    (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0)
                    psi
                    j))))
Proof
  rpt strip_tac >> gvs [CL_Model_blockRecAcv_def] >>
  qspecl_then
    [`FST mpC`, `MAP (\x. (FST x).name) rs`,
     `CL_Model_blockRecLeafAV (FST mpC) envC rs s
        (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0)`]
    mp_tac CL_Model_blockRecAcvOf_at >>
  impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (qspecl_then [`j`, `(FST r).name`] mp_tac) >>
  simp [blockRecData_oEL_map] >>
  disch_then (fn th => simp [th])
QED

(* Lean: ConLeche.Model.blockRecHiota  Model_Inductives_BlockRecData.lean:714 *)
Theorem CL_Model_blockRecHiota:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (s:(CL_Name -> num) -> num) (nCt:num -> num) (pdoms0:(CL_Name -> num) -> num -> CL_Term_Term list) (fdoms0:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (es0:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (ihs:(CL_Name -> num) -> num -> num -> CL_Term_Term list) (mk0:(CL_Name -> num) -> num -> num -> CL_Term_Term) (Rb0:(CL_Name -> num) -> num -> num -> CL_Term_Term) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(psi:CL_Name -> num) (rho:num -> 'V).
          CL_Semantics_BlockRecPre L (s psi) (LENGTH rs) (CL_Model_blockRecTyAV (FST mpC) envC rs psi)
            (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0 psi)
            rho) ==>
       (!(j:num) (i:num).
          j < LENGTH rs ==>
          i < nCt j ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             CL_Model_BlockIotaAt L (LENGTH rs) j
               (CL_Model_blockRecLeafAV (FST mpC) envC rs s
                  (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0)
                  psi)
               (CL_Model_liftDomsK (LENGTH rs) 0 (pdoms0 psi j))
               (CL_Model_liftDomsK (LENGTH rs) (LENGTH (pdoms0 psi j)) (fdoms0 psi j i))
               (MAP
                  (\(e:CL_Term_Term).
                     CL_Term_Term_liftN (LENGTH rs) e (LENGTH (pdoms0 psi j) + LENGTH (fdoms0 psi j i)))
                  (es0 psi j i))
               (CL_Term_Term_liftN (LENGTH rs) (mk0 psi j i)
                  (LENGTH (pdoms0 psi j) + LENGTH (fdoms0 psi j i)))
               (ihs psi j i)
               (CL_Term_Term_liftN (LENGTH rs) (Rb0 psi j i)
                  (LENGTH (pdoms0 psi j) + LENGTH (fdoms0 psi j i) + LENGTH (ihs psi j i)))
               rho)))
Proof
  rpt strip_tac >>
  qpat_x_assum `!psi rho. CL_Semantics_BlockRecPre _ _ _ _ _ _`
    (qspecl_then [`psi`, `rho`] assume_tac) >>
  `CL_Model_blockRecLeafAV (FST mpC) envC rs s
     (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0) psi =
   CL_Semantics_blockRecAV (s psi) (LENGTH rs)
     (CL_Model_blockRecTyAV (FST mpC) envC rs psi)
     (CL_Model_blockRecEqs nCt rs pdoms0 fdoms0 es0 ihs mk0 Rb0 psi)`
    by simp [FUN_EQ_THM, CL_Model_blockRecLeafAV_def] >>
  qpat_x_assum `CL_SetTheory L` (fn st => qspecl_then
    [`s psi`, `LENGTH rs`, `j`, `i`,
     `CL_Model_blockRecTyAV (FST mpC) envC rs psi`, `nCt`,
     `\c. CL_Model_liftDomsK (LENGTH rs) 0 (pdoms0 psi c)`,
     `\c k. CL_Model_liftDomsK (LENGTH rs) (LENGTH (pdoms0 psi c)) (fdoms0 psi c k)`,
     `\c k. MAP (\e. CL_Term_Term_liftN (LENGTH rs) e
                       (LENGTH (pdoms0 psi c) + LENGTH (fdoms0 psi c k))) (es0 psi c k)`,
     `\c k. CL_Term_Term_liftN (LENGTH rs) (mk0 psi c k)
              (LENGTH (pdoms0 psi c) + LENGTH (fdoms0 psi c k))`,
     `ihs psi`,
     `\c k. CL_Term_Term_liftN (LENGTH rs) (Rb0 psi c k)
              (LENGTH (pdoms0 psi c) + LENGTH (fdoms0 psi c k) + LENGTH (ihs psi c k))`,
     `rho`] mp_tac (MATCH_MP CL_Model_blockIotaAt_of_pre st)) >>
  fs [CL_Model_blockRecEqs_def, CL_Model_blockIotaEqsAV_def]
QED

(* Lean: ConLeche.Model.blockRecHrPle  Model_Inductives_BlockRecData.lean:737 *)
Theorem CL_Model_blockRecHrPle:
  !(envC:CL_Env) (p:CL_BlockShape) (rs:(CL_ConstantVal # (CL_Expr list # (num # (CL_ConstantVal # num) list))) list) (FF:num).
    CL_RecStageG CL_CheckMode_verified FF envC p rs ==>
    (!(j:num). j < LENGTH rs ==> CL_BlockShape_rulePrefixAt p j <= CL_BlockShape_majorIdxAt p j)
Proof
  rpt strip_tac >> drule CL_recStageG_recNames >> strip_tac >>
  qpat_x_assum `!i. i < LENGTH p.recs ==> _` (qspec_then `j` mp_tac) >>
  impl_tac >- simp [] >> strip_tac >> simp []
QED
