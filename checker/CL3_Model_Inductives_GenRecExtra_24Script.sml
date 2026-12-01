Theory CL3_Model_Inductives_GenRecExtra_24
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_PropWhen CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_CoreDefs
  CLT3_Kernel_Inductives_StructParts CLT3_Kernel_Inductives_RecCheck CLT_Kernel_ExprOps CLT_SetTheory_Core
  CLT3_Kernel_Inductives_BlockShape CLT_Term_Syntax CLT_SetTheory_Derive_Pt CLT_Semantics_Interp
  CLT_SetTheory_Derive_Univ CLT_SetTheory_Derive_Graphs CLT_Semantics_WellDenoted CLT_Model_Env_Laws
  CL_SetTheory_Basic_1 CLT_Model_Env_EnvModel CLT_Verify_Denote CL3_Model_Inductives_TargetClasses_1
  CL3_Model_Inductives_TargetClasses_2 CL3_Model_Inductives_TargetClasses_3
  CL3_Model_Inductives_TargetClasses_4 CL3_Model_Inductives_TargetClasses_5
  CL3_Model_Inductives_TargetClasses_6 CL3_Model_Inductives_TargetClasses_7
  CL3_Model_Inductives_TargetClasses_8 CL3_Model_Inductives_BlockRep_1 CL3_Model_Inductives_BlockRep_2
  CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4 CL3_Model_Inductives_BlockRep_5
  CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4
  CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8
  CL3_Model_Inductives_TargetRuleData_1 CL3_Model_Inductives_GenClsSem_1 CL3_Model_Inductives_GenClsSem_2
  CL3_Model_Inductives_GenClsSem_3 CL3_Model_Inductives_GenClsSem_4 CL3_Model_Inductives_GenClsSem_5
  CL3_Model_Inductives_GenClsSem_6 CL3_Model_Inductives_GenClsSem_7 CL3_Model_Inductives_GenClsSem_8
  CL3_Model_Inductives_GenClsSem_9 CL3_Model_Inductives_GenClsSem_10 CL3_Model_Inductives_GenClsSem_11
  CL3_Model_Inductives_GenClsSem_12 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
  CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7
  CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10
  CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13
  CL3_Semantics_Tower_TowerKit_14 CL3_Model_Cover_1 CL3_Model_Cover_2 CL3_Model_Cover_3 CL3_Model_Cover_4
  CL3_Model_Cover_5 CL3_Model_Inductives_GenRecExtra_1 CL3_Model_Inductives_GenRecExtra_2
  CL3_Model_Inductives_GenRecExtra_3 CL3_Model_Inductives_GenRecExtra_4 CL3_Model_Inductives_GenRecExtra_7
  CL3_Model_Inductives_GenRecExtra_9 CL3_Model_Inductives_GenRecExtra_14 CL3_Model_Inductives_GenRecExtra_16
  CL3_Model_Inductives_GenRecExtra_17 CL3_Model_Inductives_GenRecExtra_18 CL3_Model_Inductives_GenRecExtra_19
  CL3_Model_Inductives_GenRecExtra_20 CL3_Model_Inductives_GenRecExtra_21
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genOut_wCongr  Model_Inductives_GenRecExtra.lean:2287 *)
Theorem CL_Model_genOut_wCongr:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (pp:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal) (j:num) (cvI:CL_ConstantVal).
          CL_Model_GenClsRd L envC mpC d Dc mc cvc pp out j cvI ==>
          (!(i:num) (ctor:CL_ConstantVal # num).
             oEL i (CL_Model_tgtMajor out j).ctors = SOME ctor ==>
             (!(psij:CL_Name -> num) (psic:CL_Name -> num).
                (!(p:CL_Name). MEM p (FST ctor).levelParams ==> psij p = psic p) ==>
                (CL_Model_tgtClsD d Dc out j).w psij = (CL_Model_tgtClsD d Dc out j).w psic))))
Proof
  rpt strip_tac >>
  qpat_x_assum `CL_Model_GenClsRd _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [CL_Model_GenClsRd_def]) >>
  `(FST ctor).levelParams = cvI.levelParams` by
    (qpat_x_assum `!k c. oEL k _ = SOME c ==> _`
       (mp_tac o Q.SPECL [`i`, `ctor`]) >> simp []) >>
  `CL_Env_findQ envC
      (CL_Model_LfpDatum_member (CL_Model_tgtClsD d Dc out j)
        (CL_Model_tgtClsM mc pp out j)) = SOME (CL_ConstantInfo_indInfo cvI caps)` by
    simp [] >>
  mp_tac (Q.SPEC `L` CL_Model_lfpW_congr) >>
  impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (mp_tac o Q.SPECL [`envC`, `mpC`]) >>
  impl_tac >- simp [] >>
  disch_then (mp_tac o Q.SPEC `CL_Model_tgtClsD d Dc out j`) >>
  impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (mp_tac o Q.SPEC `CL_Model_tgtClsM mc pp out j`) >>
  impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (mp_tac o Q.SPECL [`cvI`, `caps`]) >>
  impl_tac >- (FIRST_ASSUM ACCEPT_TAC) >>
  disch_then (match_mp_tac o Q.SPECL [`psij`, `psic`]) >>
  metis_tac []
QED

val genOutTypedFixed =
  let val th0 = CL_Model_genOut_typed
      val c0 = Parse.Term [QUOTE "CL_Model_GenClsRd"]
      fun fix v = let val (_, ty) = dest_var v
                  in v |-> inst (match_type (type_of c0) ty) c0 end
  in INST (map fix (filter (fn v => #1 (dest_var v) = "CL_Model_GenClsRd")
                           (free_vars (concl th0)))) th0 end;

(* Lean: ConLeche.Model.genOut_P  Model_Inductives_GenRecExtra.lean:2299 *)
Theorem CL_Model_genOut_P:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (pp:CL_BlockShape) (out:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) (mpC:(CL_Name -> (CL_Name -> num) -> CL_Term_Term) # 'V CL_Model_LfpDatum list).
       CL_Model_EnvModel L envC (FST mpC) /\ CL_Model_EnvModelM L envC (FST mpC) (SND mpC) ==>
       (!(d:'V CL_Model_BlockData) (Dc:num -> 'V CL_Model_LfpDatum) (mc:num -> num) (cvc:num -> CL_ConstantVal).
          CL_Model_LfpCover L envC (SND mpC) [] ==>
          (!(j:num) (cvI:CL_ConstantVal).
             CL_Model_GenClsRd L envC mpC d Dc mc cvc pp out j cvI ==>
             (!(i:num) (ctor:CL_ConstantVal # num).
                oEL i (CL_Model_tgtMajor out j).ctors = SOME ctor ==>
                (!(psij:CL_Name -> num) (psic:CL_Name -> num).
                   (!(p:CL_Name). MEM p (FST ctor).levelParams ==> psij p = psic p) ==>
                   (CL_Model_tgtClsD d Dc out j).w psic = 0 ==>
                   (!(TVja:CL_Term_Term).
                      CL_Verify_denote (FST mpC) envC psij 0 (FST ctor).type = SOME TVja ==>
                      (!(rho:num -> 'V) (ys:CL_Term_Term list) (restC:CL_Term_Term).
                         LENGTH ys = (CL_Model_tgtMajor out j).nPc + SND ctor ==>
                         CL_Model_TeleFitPA L rho TVja ys restC ==>
                         (!(y:CL_Term_Term). MEM y ys ==> CL_Semantics_WellDenoted L rho y) ==>
                         CL_Semantics_interp L rho (CL_Term_Term_mkAppN (FST mpC (FST ctor).name psij) ys) =
                           CL_SetTheory_pt L)))))))
Proof
  rpt strip_tac >>
  mp_tac (Q.SPEC `L` genOutTypedFixed) >> simp [] >>
  disch_then (mp_tac o Q.SPECL [`envC`, `pp`, `out`, `mpC`]) >> simp [] >>
  disch_then (mp_tac o Q.SPECL [`d`, `Dc`, `mc`, `cvc`]) >> simp [] >>
  disch_then (mp_tac o Q.SPECL [`j`, `cvI`]) >> simp [] >>
  disch_then (mp_tac o Q.SPECL [`i`, `ctor`]) >> simp [] >>
  disch_then (mp_tac o Q.SPECL [`psij`, `TVja`]) >> simp [] >>
  disch_then (mp_tac o Q.SPECL [`rho`, `ys`, `restC`]) >> simp [] >>
  strip_tac >>
  mp_tac (Q.SPEC `L` CL_Model_genOut_wCongr) >> simp [] >>
  disch_then (mp_tac o Q.SPECL [`envC`, `pp`, `out`, `mpC`]) >> simp [] >>
  disch_then (mp_tac o Q.SPECL [`d`, `Dc`, `mc`, `cvc`, `j`, `cvI`]) >> simp [] >>
  disch_then (mp_tac o Q.SPECL [`i`, `ctor`]) >> simp [] >>
  disch_then (mp_tac o Q.SPECL [`psij`, `psic`]) >> simp [] >>
  strip_tac >>
  gvs [] >>
  metis_tac [CL_SetTheory_mem_univ_zero]
QED
