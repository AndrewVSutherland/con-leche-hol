Theory CL3_Semantics_Tower_TowerKit_5
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CLT_Semantics_WellDenoted CLT_SetTheory_Core
  CLT_SetTheory_Derive_TypeU CL_SetTheory_Derive_Pt_2 CLT_SetTheory_Derive_Pt CL_SetModel_Ops_1 CL_SetModel_Ops_2
  CLT_SetModel_Ops CLT_SetModel_Value CLT_SetTheory_Derive_Empty CL_SetTheory_Derive_Empty_1 CL_SetTheory_Derive_Univ_1
  CL3_SetTheory_Derive_Univ_1 CL3_SetModel_Ops_1 CL3_SetModel_Ops_2 CL3_Semantics_Tower_TowerKit_1
  CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Semantics.towerBodyAVPos  Semantics_Tower_TowerKit.lean:301 *)
Definition CL_Semantics_towerBodyAVPos_def:
  (CL_Semantics_towerBodyAVPos : num -> CL_Term_Term list -> CL_Term_Term) (w:num) [] =
    CL_Term_Term_const CL_Term_BConst_punit [w] /\
  (CL_Semantics_towerBodyAVPos : num -> CL_Term_Term list -> CL_Term_Term) (w:num)
    ((FF:CL_Term_Term) :: (Fs:CL_Term_Term list)) =
    CL_Term_Term_app (CL_Term_Term_app (CL_Term_Term_const CL_Term_BConst_psigma [w; w]) FF)
      (CL_Term_Term_lam FF (CL_Semantics_towerBodyAVPos w Fs))
End

(* Lean: ConLeche.Semantics.negAV  Semantics_Tower_TowerKit.lean:310 *)
Definition CL_Semantics_negAV_def:
  (CL_Semantics_negAV : CL_Term_Term -> CL_Term_Term) (P:CL_Term_Term) =
    CL_Term_Term_pi P (CL_Term_Term_const CL_Term_BConst_empty [0])
End

(* Lean: ConLeche.Semantics.sqBodyAV  Semantics_Tower_TowerKit.lean:314 *)
Definition CL_Semantics_sqBodyAV_def:
  (CL_Semantics_sqBodyAV : CL_Term_Term list -> CL_Term_Term) [] =
    CL_Term_Term_const CL_Term_BConst_punit [0] /\
  (CL_Semantics_sqBodyAV : CL_Term_Term list -> CL_Term_Term) ((FF:CL_Term_Term) :: (Fs:CL_Term_Term list)) =
    CL_Semantics_negAV (CL_Term_Term_pi FF (CL_Semantics_negAV (CL_Semantics_sqBodyAV Fs)))
End

(* Lean: ConLeche.Semantics.towerBodyAV  Semantics_Tower_TowerKit.lean:326 *)
Definition CL_Semantics_towerBodyAV_def:
  (CL_Semantics_towerBodyAV : num -> CL_Term_Term list -> CL_Term_Term) (w:num) (Fs:CL_Term_Term list) =
    if w = 0 then CL_Semantics_sqBodyAV Fs else CL_Semantics_towerBodyAVPos w Fs
End

(* Lean: ConLeche.Semantics.towerBodyAV_zero  Semantics_Tower_TowerKit.lean:331 *)
Theorem CL_Semantics_towerBodyAV_zero:
  !(Fs:CL_Term_Term list). CL_Semantics_towerBodyAV 0 Fs = CL_Semantics_sqBodyAV Fs
Proof
  simp [CL_Semantics_towerBodyAV_def]
QED

(* Lean: ConLeche.Semantics.towerBodyAV_pos  Semantics_Tower_TowerKit.lean:334 *)
Theorem CL_Semantics_towerBodyAV_pos:
  !(w:num).
    w <> 0 ==> (!(Fs:CL_Term_Term list). CL_Semantics_towerBodyAV w Fs = CL_Semantics_towerBodyAVPos w Fs)
Proof
  simp [CL_Semantics_towerBodyAV_def]
QED

(* Lean: ConLeche.Semantics.FieldsOkB  Semantics_Tower_TowerKit.lean:337 *)
Definition CL_Semantics_FieldsOkB_def:
  ((CL_Semantics_FieldsOkB : 'V CL_SetTheory_ops -> num -> (num -> 'V) -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (w:num)
     (rho:num -> 'V)
     [] <=>
     T) /\
  ((CL_Semantics_FieldsOkB : 'V CL_SetTheory_ops -> num -> (num -> 'V) -> CL_Term_Term list -> bool)
     (L:'V CL_SetTheory_ops)
     (w:num)
     (rho:num -> 'V)
     ((FF:CL_Term_Term) :: (Fs:CL_Term_Term list)) <=>
     CL_Semantics_WellDenoted L rho FF /\
     CL_SetTheory_IsTy L (CL_Semantics_interp L rho FF) /\
     (w <> 0 ==> L.Mem (CL_Semantics_interp L rho FF) (CL_SetTheory_univ L w)) /\
     (!(a:'V).
        L.Mem a (CL_Semantics_interp L rho FF) ==> CL_Semantics_FieldsOkB L w (CL_Semantics_cons a rho) Fs))
End

(* Lean: ConLeche.Semantics.FieldsOkB.toBound  Semantics_Tower_TowerKit.lean:349 *)
Theorem CL_Semantics_FieldsOkB_toBound:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num).
       w <> 0 ==>
       (!(Fs:CL_Term_Term list) (rho:num -> 'V).
          CL_Semantics_FieldsOkB L w rho Fs ==> CL_Semantics_FieldsBound L w rho Fs))
Proof
  rpt gen_tac >> disch_tac >> gen_tac >> disch_tac >>
  Induct >> simp [CL_Semantics_FieldsOkB_def, CL_Semantics_FieldsBound_def] >>
  metis_tac []
QED

(* Lean: ConLeche.Semantics.exists_mem_truthVal  Semantics_Tower_TowerKit.lean:358 *)
Theorem CL_Semantics_exists_mem_truthVal:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(p:bool). (?(y:'V). L.Mem y (CL_SetTheory_truthVal L p)) <=> p)
Proof
  simp [CL_SetTheory_mem_truthVal]
QED

(* Lean: ConLeche.Semantics.interp_negAV  Semantics_Tower_TowerKit.lean:362 *)
Theorem CL_Semantics_interp_negAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(rho:num -> 'V) (P:CL_Term_Term).
       CL_Semantics_interp L rho (CL_Semantics_negAV P) =
         CL_SetTheory_truthVal L (~(?(x:'V). L.Mem x (CL_Semantics_interp L rho P))))
Proof
  gen_tac >> disch_tac >>
  `L.Mem (CL_SetTheory_empty L) (CL_SetTheory_univZero L)` by
    (`L.Mem (CL_SetTheory_truthVal L F) (CL_SetTheory_univZero L)` by
       simp [CL_SetTheory_truthVal_mem_univZero] >>
     fs [CL_SetTheory_truthVal_def]) >>
  `!A. CL_SetModel_propN L A (\x. CL_SetTheory_empty L) = 0` by
    simp [CL_SetModel_propN_eq_zero] >>
  simp [CL_Semantics_negAV_def, CL_Semantics_interp_def, CL_SetModel_bval_def,
        CL_SetModel_piV_def, CL_SetModel_piR_zero, CL_SetTheory_not_mem_empty,
        NOT_EXISTS_THM]
QED
