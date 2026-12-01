Theory CL3_Model_Inductives_GenRecPre_10
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT3_Kernel_Inductives_StructParts CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Env
  CLT3_Kernel_Inductives_RecCheck CLT_Kernel_Level CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT3_Kernel_Inductives_BlockShape CLT_Term_Syntax CLT3_Kernel_Inductives_GenRec
  CLT3_Kernel_Inductives_ClassRead CL3_Model_Inductives_BlockRecPreRun_1 CL3_Model_Inductives_BlockRecPreRun_2
  CL3_Model_Inductives_BlockRecPreRun_3 CL3_Model_Inductives_BlockRecPreRun_4
  CL3_Model_Inductives_BlockRecPreRun_5 CL3_Model_Inductives_BlockRecPreRun_6
  CL3_Model_Inductives_BlockRecPreRun_7 CL3_Model_Inductives_BlockRecPreRun_8
  CL3_Model_Inductives_BlockRecPreRun_9 CL3_Model_Inductives_BlockRecPreRun_10
  CL3_Model_Inductives_BlockRecPreRun_11 CL3_Model_Inductives_BlockRecPreRun_12
  CL3_Model_Inductives_BlockRecPreRun_13 CL3_Model_Inductives_BlockRecPreRun_14
  CL3_Model_Inductives_BlockRecPreRun_15 CL3_Model_Inductives_BlockRecPreRun_16
  CL3_Model_Inductives_BlockRecPreRun_17 CL3_Model_Inductives_TargetClasses_1
  CL3_Model_Inductives_TargetClasses_2 CL3_Model_Inductives_TargetClasses_3
  CL3_Model_Inductives_TargetClasses_4 CL3_Model_Inductives_TargetClasses_5
  CL3_Model_Inductives_TargetClasses_6 CL3_Model_Inductives_TargetClasses_7
  CL3_Model_Inductives_TargetClasses_8 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Verify_Inductives_RecStage_1 CL3_Verify_Inductives_RecStage_2 CL3_Verify_Inductives_RecStage_3
  CL3_Model_Inductives_BlockRecMem_1 CL3_Model_Inductives_BlockRecMem_2 CL3_Model_Inductives_BlockRecMem_3
  CL3_Model_Inductives_BlockRecMem_4 CL3_Kernel_Inductives_RecCheck_1 CL3_Model_Inductives_ClassGenUniq_1
  CL3_Model_Inductives_BlockRecGraph_1 CL3_SetModel_UnionRec_1 CL3_Model_Inductives_ClassRecKit_1
  CL3_Model_Inductives_ClassRecKit_2 CL3_Model_Inductives_ClassRecKit_3 CL3_Model_Inductives_ClassRecKit_4
  CL3_Model_Inductives_ClassRecKit_5 CL3_Model_Inductives_GenRecAssembly_1 CL3_Model_Inductives_TargetIhData_1
  CL3_Model_Inductives_TargetIhData_2 CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_2
  CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4 CL3_Model_Inductives_BlockRecData_5
  CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8 CL3_Model_Inductives_BlockRecData_9
  CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_12 CL3_Model_Inductives_BlockRecData_13
  CL3_Model_Inductives_BlockRecData_14 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_BlockRecData_17 CL3_Model_Inductives_GenRecPre_1
  CL3_Model_Inductives_GenRecPre_2 CL3_Model_Inductives_GenRecPre_3 CL3_Model_Inductives_GenRecPre_4
  CL3_Model_Inductives_GenRecPre_5 CL3_Model_Inductives_GenRecPre_6 CL3_Model_Inductives_GenRecPre_7
  CL3_Model_Inductives_GenRecPre_8 CL3_Model_Inductives_GenRecPre_9
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genRow_huniq  Model_Inductives_GenRecPre.lean:961 *)
Theorem CL_Model_genRow_huniq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(FF:num) (envC:CL_Env) (pp:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal).
          CL_RecStageG CL_CheckMode_verified FF envC pp (CL_tgtRs out) ==>
          (!(psi:CL_Name -> num) (rho:num -> 'V).
             CL_Model_GenClsBack L envC pp out mpC d Dc mc cvc psi rho ==>
             (!(c:num). c < LENGTH (CL_tgtRs out) ==> MEM (CL_Model_tgtClsD d Dc out c) (SND mpC)) ==>
             (!(c:num).
                c < LENGTH (CL_tgtRs out) ==> CL_Model_tgtClsM mc pp out c < (CL_Model_tgtClsD d Dc out c).N) ==>
             (CL_Level_eval psi (CL_structElimLevel pp.elim pp.large) <> 0 ==>
              (!(xs:'V list) (c:num).
                 c < LENGTH (CL_tgtRs out) ==>
                 (CL_Model_tgtClsD d Dc out c).w (CL_Model_tgtClspsi cvc out psi c) = 0 ==>
                 (!(t:'V).
                    L.Mem t (CL_Model_tgtClsIs L d Dc mc cvc (FST mpC) envC pp out psi rho xs c) ==>
                    (!(j:num) (fs:'V list) (j':num) (fs':'V list).
                       CL_Model_tgtClsFit L d Dc mc cvc (FST mpC) envC pp out psi rho xs c t j fs ==>
                       CL_Model_tgtClsFit L d Dc mc cvc (FST mpC) envC pp out psi rho xs c t j' fs' ==>
                       j = j' /\ fs = fs')))) ==>
             (!(xs:'V list) (u:'V).
                L.Mem u
                  (CL_SetTheory_unionSet L (LENGTH (CL_tgtRs out))
                     (CL_Model_tgtClsIs L d Dc mc cvc (FST mpC) envC pp out psi rho xs)
                     (CL_Model_tgtClsCr L d Dc mc cvc (FST mpC) envC pp out psi rho xs)) ==>
                (!(e:num # (num # 'V list)) (e':num # (num # 'V list)).
                   CL_Model_graphDecG L (CL_Model_tgtClsIs L d Dc mc cvc (FST mpC) envC pp out psi rho)
                     (CL_Model_tgtClsInj d Dc mc cvc pp out psi)
                     (CL_Model_blockRecNCt (CL_tgtRs out))
                     (LENGTH (CL_tgtRs out))
                     (CL_Model_tgtClsFit L d Dc mc cvc (FST mpC) envC pp out psi rho)
                     xs
                     u
                     e ==>
                   CL_Model_graphDecG L (CL_Model_tgtClsIs L d Dc mc cvc (FST mpC) envC pp out psi rho)
                     (CL_Model_tgtClsInj d Dc mc cvc pp out psi)
                     (CL_Model_blockRecNCt (CL_tgtRs out))
                     (LENGTH (CL_tgtRs out))
                     (CL_Model_tgtClsFit L d Dc mc cvc (FST mpC) envC pp out psi rho)
                     xs
                     u
                     e' ==>
                   e = e' \/
                   (!(v:'V) (v':'V).
                      L.Mem v
                        (CL_Model_blockRecMot L (LENGTH (CL_tgtRs out))
                           (CL_Model_blockRecConclAV (FST mpC) envC pp (CL_tgtRs out) psi)
                           (CL_Model_tgtClsU d Dc mc cvc pp out psi)
                           (CL_Model_tgtClsNIdx d pp out)
                           rho
                           xs
                           u) ==>
                      L.Mem v'
                        (CL_Model_blockRecMot L (LENGTH (CL_tgtRs out))
                           (CL_Model_blockRecConclAV (FST mpC) envC pp (CL_tgtRs out) psi)
                           (CL_Model_tgtClsU d Dc mc cvc pp out psi)
                           (CL_Model_tgtClsNIdx d pp out)
                           rho
                           xs
                           u) ==>
                      v = v'))))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  disch_tac >> disch_tac >> disch_tac >> disch_tac >> gen_tac >>
  qspec_then `L` mp_tac CL_Model_genUniq >>
  impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (qspecl_then
    [`FST mpC`, `LENGTH (CL_tgtRs out)`, `CL_Model_blockRecNCt (CL_tgtRs out)`,
     `CL_Model_tgtClsIs L d Dc mc cvc (FST mpC) envC pp out psi rho`,
     `CL_Model_tgtClsCr L d Dc mc cvc (FST mpC) envC pp out psi rho`,
     `CL_Model_tgtClsInj d Dc mc cvc pp out psi`,
     `CL_Model_tgtClsFit L d Dc mc cvc (FST mpC) envC pp out psi rho`,
     `xs`, `CL_Model_tgtClsD d Dc out`, `CL_Model_tgtClspsi cvc out psi`,
     `CL_Model_tgtClsFr L d (FST mpC) envC pp out psi rho xs`,
     `CL_Model_tgtClsM mc pp out`] mp_tac) >>
  impl_tac >-
    (rpt strip_tac >>
     qspec_then `L` mp_tac CL_Model_EnvModelM_lfpClause_of_mem >>
     impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
     disch_then (qspecl_then [`envC`, `mpC`] mp_tac) >>
     impl_tac >- (conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
     disch_then irule >> res_tac) >>
  impl_tac >- (rpt strip_tac >> res_tac) >>
  impl_tac >- simp [CL_Model_tgtClsInj_def] >>
  impl_tac >- simp [CL_Model_tgtClsFit_def] >>
  disch_then (qspecl_then
    [`CL_Level_eval psi (CL_structElimLevel pp.elim pp.large)`,
     `CL_Model_blockRecConclAV (FST mpC) envC pp (CL_tgtRs out) psi`,
     `CL_Model_tgtClsU d Dc mc cvc pp out psi`, `CL_Model_tgtClsNIdx d pp out`,
     `rho`] mp_tac) >>
  impl_tac >-
    (qspec_then `L` mp_tac CL_Model_genRow_hconclTy >>
     impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
     disch_then (qspecl_then [`FF`, `envC`, `pp`, `out`, `mpC`] mp_tac) >>
     impl_tac >- (conj_tac >> FIRST_ASSUM ACCEPT_TAC) >>
     disch_then (qspecl_then [`d`, `Dc`, `mc`, `cvc`] mp_tac) >>
     impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
     disch_then (qspecl_then [`psi`, `rho`] mp_tac) >>
     impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
     disch_then (qspec_then `xs` ACCEPT_TAC)) >>
  impl_tac >-
    disch_then (fn h =>
      first_assum (fn th => qspec_then `xs` ACCEPT_TAC (MP th h))) >>
  disch_then ACCEPT_TAC
QED

(* Lean: ConLeche.Model.genIhsAV_eq  Model_Inductives_GenRecPre.lean:1012 *)
Theorem CL_Model_genIhsAV_eq:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (pp:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(g:CL_ClassGen) (rd:CL_ClassRead) (psi:CL_Name -> num) (c:num) (j:num).
          LENGTH g.pre = LENGTH (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) ==>
          (CL_Model_genCtorAt g rd c j).nF = LENGTH (CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j) ==>
          (!(KK:num) (fl:num).
             fl = LENGTH (CL_Model_tgtFdomsAV pp out (FST mpC) envC psi c j) ==>
             CL_Model_genIhsAV (FST mpC) envC KK g rd psi c j =
               MAP
                 (CL_Model_genIhAV KK
                    (LENGTH (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c))
                    (LENGTH (CL_Model_blockRulePdomsAV (FST mpC) envC pp (CL_tgtRs out) psi c) + fl))
                 (CL_Model_genIhdAV (FST mpC) envC g rd psi c j))))
Proof
  rw [CL_Model_genIhsAV_def]
QED
