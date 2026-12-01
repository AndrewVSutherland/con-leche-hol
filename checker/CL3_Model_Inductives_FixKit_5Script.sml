Theory CL3_Model_Inductives_FixKit_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_SetModel_Ops
  CL_Semantics_Interp_1 CL_SetModel_Ops_2 CLT_Term_Syntax CLT_SetTheory_Derive_Pt CLT_Semantics_Interp
  CLT_SetTheory_Derive_Graphs CLT_Semantics_WellDenoted CL_SetTheory_Derive_Graphs_1 CLT_SetTheory_Core
  CL_Semantics_WellDenoted_1 CLT_Kernel_Name CL_Kernel_Name_1 CLT_Kernel_Env CLT_SetTheory_Derive_Univ
  CL3_Term_Syntax_1 CL3_Term_Syntax_2 CL3_Kernel_Inductives_FieldTele_1 CL3_Kernel_Inductives_FieldTele_2
  CL3_Kernel_Inductives_FieldTele_3 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Model_Inductives_SumKit_1 CL3_Model_Inductives_SumKit_2 CL3_Model_Inductives_SumKit_3
  CL3_Model_Inductives_SumKit_4 CL3_Model_Inductives_SumKit_5 CL3_Model_Inductives_SumKit_6
  CL3_Model_Inductives_SumKit_7 CL3_Model_Inductives_SumKit_8 CL3_Model_Inductives_SumKit_9
  CL3_Model_Inductives_FixKit_1 CL3_Model_Inductives_FixKit_2 CL3_Model_Inductives_FixKit_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.mkAppN_wellDenoted_of_pt  Model_Inductives_FixKit.lean:478 *)
Theorem CL_Model_mkAppN_wellDenoted_of_pt:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(f:CL_Term_Term) (args:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_WellDenoted L rho f ==>
       CL_Semantics_interp L rho f = CL_SetTheory_pt L ==>
       (!(a:CL_Term_Term). MEM a args ==> CL_Semantics_WellDenoted L rho a) ==>
       CL_Semantics_WellDenoted L rho (CL_Term_Term_mkAppN f args))
Proof
  gen_tac >> strip_tac >> Induct_on `args` >>
  simp [CL_Term_Term_mkAppN_def] >>
  rpt gen_tac >> rpt strip_tac >>
  qpat_x_assum `!f rho. _` irule >>
  simp [CL_Semantics_WellDenoted_app, CL_Semantics_interp_app,
        CL_SetTheory_app_pt, CL_SetModel_appliesTo_pt] >> metis_tac []
QED

(* Lean: ConLeche.Model.fssOfR  Model_Inductives_FixKit.lean:510 *)
Definition CL_Model_fssOfR_def:
  (CL_Model_fssOfR : num -> (CL_Name # (num # (CL_Term_Term list # (CL_Term_Term list # (num list # (CL_Term_Term list list # CL_Term_Term list list)))))) list -> CL_Term_Term list list)
    (nP:num)
    (cds:(CL_Name # (num # (CL_Term_Term list # (CL_Term_Term list # (num list # (CL_Term_Term list list # CL_Term_Term list list)))))) list) =
    MAP
      (\(cd:CL_Name # (num # (CL_Term_Term list # (CL_Term_Term list # (num list # (CL_Term_Term list list # CL_Term_Term list list)))))).
         DROP nP (FST (SND (SND cd))))
      cds
End

(* Lean: ConLeche.Model.essOfR  Model_Inductives_FixKit.lean:514 *)
Definition CL_Model_essOfR_def:
  (CL_Model_essOfR : (CL_Name # (num # (CL_Term_Term list # (CL_Term_Term list # (num list # (CL_Term_Term list list # CL_Term_Term list list)))))) list -> CL_Term_Term list list)
    (cds:(CL_Name # (num # (CL_Term_Term list # (CL_Term_Term list # (num list # (CL_Term_Term list list # CL_Term_Term list list)))))) list) =
    MAP
      (\(cd:CL_Name # (num # (CL_Term_Term list # (CL_Term_Term list # (num list # (CL_Term_Term list list # CL_Term_Term list list)))))).
         FST (SND (SND (SND cd))))
      cds
End

(* Lean: ConLeche.Model.fssOfR_getElem?  Model_Inductives_FixKit.lean:519 *)
Theorem CL_Model_fssOfR_getElemQ:
  !(nP:num) (cds:(CL_Name # (num # (CL_Term_Term list # (CL_Term_Term list # (num list # (CL_Term_Term list list # CL_Term_Term list list)))))) list) (j:num).
    oEL j (CL_Model_fssOfR nP cds) =
      OPTION_MAP
        (\(cd:CL_Name # (num # (CL_Term_Term list # (CL_Term_Term list # (num list # (CL_Term_Term list list # CL_Term_Term list list)))))).
           DROP nP (FST (SND (SND cd))))
        (oEL j cds)
Proof
  simp [CL_Model_fssOfR_def, oEL_THM, EL_MAP] >> rw [] >> simp [EL_MAP]
QED

(* Lean: ConLeche.Model.essOfR_getElem?  Model_Inductives_FixKit.lean:524 *)
Theorem CL_Model_essOfR_getElemQ:
  !(cds:(CL_Name # (num # (CL_Term_Term list # (CL_Term_Term list # (num list # (CL_Term_Term list list # CL_Term_Term list list)))))) list) (j:num).
    oEL j (CL_Model_essOfR cds) =
      OPTION_MAP
        (\(cd:CL_Name # (num # (CL_Term_Term list # (CL_Term_Term list # (num list # (CL_Term_Term list list # CL_Term_Term list list)))))).
           FST (SND (SND (SND cd))))
        (oEL j cds)
Proof
  simp [CL_Model_essOfR_def, oEL_THM, EL_MAP] >> rw [] >> simp [EL_MAP]
QED

(* Lean: ConLeche.Model.fssOfR_length  Model_Inductives_FixKit.lean:529 *)
Theorem CL_Model_fssOfR_length:
  !(nP:num) (cds:(CL_Name # (num # (CL_Term_Term list # (CL_Term_Term list # (num list # (CL_Term_Term list list # CL_Term_Term list list)))))) list).
    LENGTH (CL_Model_fssOfR nP cds) = LENGTH cds
Proof
  simp [CL_Model_fssOfR_def]
QED

(* Lean: ConLeche.Model.essOfR_length  Model_Inductives_FixKit.lean:533 *)
Theorem CL_Model_essOfR_length:
  !(cds:(CL_Name # (num # (CL_Term_Term list # (CL_Term_Term list # (num list # (CL_Term_Term list list # CL_Term_Term list list)))))) list).
    LENGTH (CL_Model_essOfR cds) = LENGTH cds
Proof
  simp [CL_Model_essOfR_def]
QED

(* Lean: ConLeche.Model.restrictΨ  Model_Inductives_FixKit.lean:537 *)
Definition CL_Model_restrictPsi_def:
  (CL_Model_restrictPsi : CL_Name list -> (CL_Name -> num) -> CL_Name -> num) (lps:CL_Name list)
    (psi:CL_Name -> num)
    (q:CL_Name) =
    if MEM q lps then psi q else 0
End

(* Lean: ConLeche.Model.restrictΨ_agree  Model_Inductives_FixKit.lean:542 *)
Theorem CL_Model_restrictPsi_agree:
  !(lps:CL_Name list) (psi:CL_Name -> num) (q:CL_Name). MEM q lps ==> CL_Model_restrictPsi lps psi q = psi q
Proof
  simp [CL_Model_restrictPsi_def]
QED

(* Lean: ConLeche.Model.restrictΨ_congr  Model_Inductives_FixKit.lean:548 *)
Theorem CL_Model_restrictPsi_congr:
  !(lps:CL_Name list) (psi1:CL_Name -> num) (psi2:CL_Name -> num).
    (!(q:CL_Name). MEM q lps ==> psi1 q = psi2 q) ==>
    CL_Model_restrictPsi lps psi1 = CL_Model_restrictPsi lps psi2
Proof
  rw [FUN_EQ_THM, CL_Model_restrictPsi_def]
QED

(* Lean: ConLeche.Model.fixCtorDataList_congr  Model_Inductives_FixKit.lean:559 *)
Theorem CL_Model_fixCtorDataList_congr:
  !(dsF1:num -> (CL_Name -> num) -> CL_Term_Term list) (dsF2:num -> (CL_Name -> num) -> CL_Term_Term list) (esF1:num -> (CL_Name -> num) -> CL_Term_Term list) (esF2:num -> (CL_Name -> num) -> CL_Term_Term list) (ksF:num -> CL_RecFieldKind list) (eissF1:num -> (CL_Name -> num) -> CL_Term_Term list list) (eissF2:num -> (CL_Name -> num) -> CL_Term_Term list list) (tssF1:num -> (CL_Name -> num) -> CL_Term_Term list list) (tssF2:num -> (CL_Name -> num) -> CL_Term_Term list list) (psi1:CL_Name -> num) (psi2:CL_Name -> num) (cs:(CL_ConstantVal # num) list) (j:num).
    (!(i:num).
       i < LENGTH cs ==>
       dsF1 (j + i) psi1 = dsF2 (j + i) psi2 /\
       esF1 (j + i) psi1 = esF2 (j + i) psi2 /\
       eissF1 (j + i) psi1 = eissF2 (j + i) psi2 /\
       tssF1 (j + i) psi1 = tssF2 (j + i) psi2) ==>
    CL_Model_fixCtorDataList dsF1 esF1 ksF eissF1 tssF1 psi1 cs j =
      CL_Model_fixCtorDataList dsF2 esF2 ksF eissF2 tssF2 psi2 cs j
Proof
  NTAC 11 gen_tac >> Induct_on `cs` >- simp [CL_Model_fixCtorDataList_def] >>
  rpt gen_tac >> disch_then (fn agree =>
    simp_tac (srw_ss ()) [CL_Model_fixCtorDataList_def] >> conj_tac
    >- ACCEPT_TAC (SIMP_RULE (srw_ss ()) [] (Q.SPEC `0` agree)) >>
    first_x_assum irule >> gen_tac >> strip_tac >>
    `j + SUC i = (j + 1) + i` by decide_tac >>
    mp_tac (Q.SPEC `SUC i` agree) >>
    asm_rewrite_tac [LENGTH, LESS_MONO_EQ])
QED

(* Lean: ConLeche.Model.fieldsBoundSrc_at  Model_Inductives_FixKit.lean:579 *)
Theorem CL_Model_fieldsBoundSrc_at:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (Fs:CL_Term_Term list) (srcs:num option list) (i:num) (fs:'V list).
       CL_Model_FieldsBoundSrc L rho Fs srcs ==>
       oEL i srcs = SOME NONE ==>
       CL_Semantics_SpineFit L rho (TAKE i Fs) fs ==>
       i < LENGTH Fs ==>
       L.Mem
         (CL_Semantics_interp L (CL_Semantics_consList fs rho) (CL_List_getD Fs i CL_Term_instInhabitedTerm))
         (CL_SetTheory_univ L 0))
Proof
  gen_tac >> strip_tac >> Induct_on `i` >> rpt gen_tac >>
  Cases_on `Fs` >> Cases_on `srcs` >> Cases_on `fs` >>
  fs [CL_Model_FieldsBoundSrc_def, CL_Semantics_SpineFit_def,
      CL_Semantics_consList_def, CL_List_getD_def, CL_Option_getD_def, oEL_def, TAKE] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.fssOfR_fixCtorDataList  Model_Inductives_FixKit.lean:605 *)
Theorem CL_Model_fssOfR_fixCtorDataList:
  !(nP:num) (dsF:num -> (CL_Name -> num) -> CL_Term_Term list) (esF:num -> (CL_Name -> num) -> CL_Term_Term list) (ksF:num -> CL_RecFieldKind list) (eissF:num -> (CL_Name -> num) -> CL_Term_Term list list) (tssF:num -> (CL_Name -> num) -> CL_Term_Term list list) (psi:CL_Name -> num) (cs:(CL_ConstantVal # num) list) (k:num).
    CL_Model_fssOfR nP (CL_Model_fixCtorDataList dsF esF ksF eissF tssF psi cs k) =
      CL_Model_fssOf nP (CL_Model_ctorDataList dsF esF psi cs k)
Proof
  Induct_on `cs` >>
  fs [CL_Model_fssOfR_def, CL_Model_fssOf_def,
        CL_Model_fixCtorDataList_def, CL_Model_ctorDataList_def]
QED

(* Lean: ConLeche.Model.essOfR_fixCtorDataList  Model_Inductives_FixKit.lean:619 *)
Theorem CL_Model_essOfR_fixCtorDataList:
  !(dsF:num -> (CL_Name -> num) -> CL_Term_Term list) (esF:num -> (CL_Name -> num) -> CL_Term_Term list) (ksF:num -> CL_RecFieldKind list) (eissF:num -> (CL_Name -> num) -> CL_Term_Term list list) (tssF:num -> (CL_Name -> num) -> CL_Term_Term list list) (psi:CL_Name -> num) (cs:(CL_ConstantVal # num) list) (k:num).
    CL_Model_essOfR (CL_Model_fixCtorDataList dsF esF ksF eissF tssF psi cs k) =
      CL_Model_essOf (CL_Model_ctorDataList dsF esF psi cs k)
Proof
  Induct_on `cs` >>
  fs [CL_Model_essOfR_def, CL_Model_essOf_def,
        CL_Model_fixCtorDataList_def, CL_Model_ctorDataList_def]
QED

Theorem fixCtorDataList_oEL[local]:
  !(dsF:num -> (CL_Name -> num) -> CL_Term_Term list) (esF:num -> (CL_Name -> num) -> CL_Term_Term list) (ksF:num -> CL_RecFieldKind list) (eissF:num -> (CL_Name -> num) -> CL_Term_Term list list) (tssF:num -> (CL_Name -> num) -> CL_Term_Term list list) (psi:CL_Name -> num) (cs:(CL_ConstantVal # num) list) (j:num) (i:num).
    oEL i (CL_Model_fixCtorDataList dsF esF ksF eissF tssF psi cs j) =
      OPTION_MAP
        (\(c:CL_ConstantVal # num).
           ((FST c).name,
            (SND c,
             (dsF (j + i) psi,
              (esF (j + i) psi, (CL_recIdxOf (ksF (j + i)), (eissF (j + i) psi, tssF (j + i) psi)))))))
        (oEL i cs)
Proof
  NTAC 6 gen_tac >> Induct_on `cs` >> rpt gen_tac
  >- simp [CL_Model_fixCtorDataList_def, oEL_def] >>
  Cases_on `i` >- simp [CL_Model_fixCtorDataList_def, oEL_def] >>
  simp_tac (srw_ss ()) [CL_Model_fixCtorDataList_def, oEL_def] >>
  first_x_assum (qspecl_then [`j + 1`, `n`] SUBST1_TAC) >>
  `j + SUC n = j + 1 + n` by decide_tac >> asm_rewrite_tac []
QED

(* Lean: ConLeche.Model.fssOfR_fixCtorDataList_getD  Model_Inductives_FixKit.lean:636 *)
Theorem CL_Model_fssOfR_fixCtorDataList_getD:
  !(nP:num) (dsF:num -> (CL_Name -> num) -> CL_Term_Term list) (esF:num -> (CL_Name -> num) -> CL_Term_Term list) (ksF:num -> CL_RecFieldKind list) (eissF:num -> (CL_Name -> num) -> CL_Term_Term list list) (tssF:num -> (CL_Name -> num) -> CL_Term_Term list list) (psi:CL_Name -> num) (cs:(CL_ConstantVal # num) list) (j:num) (ctor:CL_ConstantVal # num).
    oEL j cs = SOME ctor ==>
    CL_List_getD (CL_Model_fssOfR nP (CL_Model_fixCtorDataList dsF esF ksF eissF tssF psi cs 0)) j [] =
      DROP nP (dsF j psi)
Proof
  rw [CL_List_getD_def, CL_Model_fssOfR_getElemQ,
      fixCtorDataList_oEL, CL_Option_getD_def]
QED

(* Lean: ConLeche.Model.essOfR_fixCtorDataList_getD  Model_Inductives_FixKit.lean:646 *)
Theorem CL_Model_essOfR_fixCtorDataList_getD:
  !(dsF:num -> (CL_Name -> num) -> CL_Term_Term list) (esF:num -> (CL_Name -> num) -> CL_Term_Term list) (ksF:num -> CL_RecFieldKind list) (eissF:num -> (CL_Name -> num) -> CL_Term_Term list list) (tssF:num -> (CL_Name -> num) -> CL_Term_Term list list) (psi:CL_Name -> num) (cs:(CL_ConstantVal # num) list) (j:num) (ctor:CL_ConstantVal # num).
    oEL j cs = SOME ctor ==>
    CL_List_getD (CL_Model_essOfR (CL_Model_fixCtorDataList dsF esF ksF eissF tssF psi cs 0)) j [] =
      esF j psi
Proof
  rw [CL_List_getD_def, CL_Model_essOfR_getElemQ,
      fixCtorDataList_oEL, CL_Option_getD_def]
QED
