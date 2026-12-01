Theory CL3_Model_Env_EnvModelM_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Kernel_Name CLT_SetTheory_Core CLT_Term_Syntax CLT3_Kernel_CoreDefs CLT_Semantics_Interp
  CLT_Semantics_Tower_TowerKit CLT_Verify_Denote CLT_Kernel_Expr CLT3_Kernel_Inductives_Positivity
  CLT_Semantics_Sat CLT_Kernel_ExprOps CLT_Kernel_PropWhen CLT_Kernel_CoreDefs
  CLT3_Kernel_Inductives_StructParts CLT_SetTheory_Derive_Graphs CL_SetModel_Ops_3 CL_SetModel_Ops_2 CLT_SetModel_Ops
  CL_Semantics_Interp_1 CL_SetModel_Ops_1 CLT_SetTheory_Derive_Pt CL_Semantics_WellDenoted_1
  CLT_Semantics_WellDenoted CLT_SetTheory_Derive_TypeU CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Kernel_Inductives_Positivity_1
  CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_SetModel_Ops_1 CL3_SetModel_Ops_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.LfpStored  Model_Env_EnvModelM.lean:61 *)
Definition CL_Model_LfpStored_def:
  (CL_Model_LfpStored : 'V CL_SetTheory_ops -> CL_Env -> 'V CL_Model_LfpDatum -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (D:'V CL_Model_LfpDatum) <=>
    (!(mm:num).
       mm < D.k ==>
       (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
          CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps))) /\
    (!(c:num).
       c < D.N ==>
       (!(j:num).
          j < D.nctors c ==>
          (?(cv:CL_ConstantVal) (nP:num) (nF:num) (iT:CL_Name).
             CL_Env_findQ env (D.ctorName c j) = SOME (CL_ConstantInfo_ctorInfo cv nP nF iT))))
End

(* Lean: ConLeche.Model.LfpReads  Model_Env_EnvModelM.lean:70 *)
Definition CL_Model_LfpReads_def:
  (CL_Model_LfpReads : 'V CL_SetTheory_ops -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> 'V CL_Model_LfpDatum -> bool)
    (L:'V CL_SetTheory_ops)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (env:CL_Env)
    (D:'V CL_Model_LfpDatum) <=>
    !(mm:num).
      mm < D.k ==>
      (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
         CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) /\
         (~CL_formerDefHeaded cv ==>
          (!(psi:CL_Name -> num).
             ?(ab:CL_Term_Term list) (u:num).
               CL_Verify_denote acval env psi 0 cv.type =
                 SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_sort u)) /\
               LENGTH ab = caps.nparams + caps.nIdx)) /\
         (!(psi:CL_Name -> num).
            ?(ta:CL_Term_Term).
              CL_Verify_denote acval env psi 0 cv.type = SOME ta /\
              (!(rho:num -> 'V).
                 CL_Semantics_interp L rho ta =
                   CL_Semantics_interp L rho
                     (CL_Semantics_mkPisAV (D.pars mm psi ++ D.ids mm psi) (CL_Term_Term_sort (D.w psi))))) /\
         (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
            (!(q:CL_Name). MEM q cv.levelParams ==> psi1 q = psi2 q) ==> D.w psi1 = D.w psi2))
End

(* Lean: ConLeche.Model.canonParams  Model_Env_EnvModelM.lean:101 *)
Definition CL_Model_canonParams_def:
  (CL_Model_canonParams : num -> CL_Expr list) (nP:num) = CL_nestPhs nP
End

(* Lean: ConLeche.Model.CanonOf  Model_Env_EnvModelM.lean:104 *)
Definition CL_Model_CanonOf_def:
  (CL_Model_CanonOf : CL_Expr -> CL_Expr -> bool) (ty:CL_Expr) (A:CL_Expr) <=>
    ?(names:CL_Name list) (us:CL_Level list) (n:num). CL_nestCanonCrest names us n ty = SOME A
End

(* Lean: ConLeche.Model.LfpCtorReads  Model_Env_EnvModelM.lean:109 *)
Definition CL_Model_LfpCtorReads_def:
  (CL_Model_LfpCtorReads : 'V CL_SetTheory_ops -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> 'V CL_Model_LfpDatum -> bool)
    (L:'V CL_SetTheory_ops)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (env:CL_Env)
    (D:'V CL_Model_LfpDatum) <=>
    LENGTH D.names = D.k /\
    (!(c:num).
       c < D.k ==>
       (!(j:num).
          j < D.nctors c ==>
          (?(cv:CL_ConstantVal) (nPc:num) (nF:num) (iT:CL_Name).
             CL_Env_findQ env (D.ctorName c j) = SOME (CL_ConstantInfo_ctorInfo cv nPc nF iT) /\
             ~CL_Expr_hasFvar cv.type /\
             (!(mm:num).
                mm < D.k ==>
                (?(cvm:CL_ConstantVal) (caps:CL_IndCaps).
                   CL_Env_findQ env (CL_Model_LfpDatum_member D mm) =
                     SOME (CL_ConstantInfo_indInfo cvm caps) /\
                   cvm.levelParams = cv.levelParams)) /\
             (!(psi:CL_Name -> num) (dsC:CL_Term_Term list) (bodyC:CL_Term_Term).
                CL_Verify_denote acval env psi 0 cv.type = SOME (CL_Semantics_mkPisAV dsC bodyC) ==>
                nPc <= LENGTH dsC ==>
                (!(rho:num -> 'V).
                   CL_Semantics_Sat L (REVERSE (D.params psi)) rho ==>
                   CL_Semantics_Sat L (REVERSE (TAKE nPc dsC)) rho)) /\
             (?(A:CL_Expr).
                CL_nestCanonCrest D.names (MAP CL_Level_param cv.levelParams) nPc cv.type = SOME A /\
                ~CL_Expr_nestOcc D.names 0 0 A /\
                (!(psi:CL_Name -> num).
                   LENGTH (D.params psi) = nPc /\
                   LENGTH (D.fields psi c j) = nF /\
                   (?(ab:CL_Term_Term list).
                      CL_Verify_denote acval env psi (nPc + D.k) A =
                        SOME
                          (CL_Semantics_mkPisAV ab
                             (CL_Term_Term_mkAppN (CL_Term_Term_bvar (nF + (D.k - 1 - c))) (D.resIdx psi c j))) /\
                      LENGTH ab = nF /\
                      CL_Semantics_FieldsEqOn L (REVERSE (D.params psi ++ CL_Model_LfpDatum_holeTys D psi))
                        ab
                        (D.fields psi c j)))))))
End

(* Lean: ConLeche.Model.LfpCaps  Model_Env_EnvModelM.lean:154 *)
Definition CL_Model_LfpCaps_def:
  (CL_Model_LfpCaps : 'V CL_SetTheory_ops -> CL_Env -> 'V CL_Model_LfpDatum -> bool) (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (D:'V CL_Model_LfpDatum) <=>
    (!(mm:num).
       mm < D.k ==>
       (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
          CL_Env_findQ env (CL_Model_LfpDatum_member D mm) = SOME (CL_ConstantInfo_indInfo cv caps) /\
          (!(psi:CL_Name -> num). D.w psi = 0 ==> CL_PropWhen_holds psi (CL_formerZ cv)) /\
          (!(psi:CL_Name -> num). LENGTH (D.pars mm psi ++ D.ids mm psi) = caps.nparams + caps.nIdx))) /\
    (!(c:num).
       c < D.k ==>
       (!(j:num).
          j < D.nctors c ==>
          (?(cv:CL_ConstantVal) (nPc:num) (nF:num) (iT:CL_Name).
             CL_Env_findQ env (D.ctorName c j) = SOME (CL_ConstantInfo_ctorInfo cv nPc nF iT) /\
             (?(bs:CL_Expr list) (es:CL_Expr list).
                CL_Expr_stripPis (nPc + nF) cv.type =
                  SOME
                    (bs,
                     CL_Expr_mkAppN
                       (CL_Expr_const (CL_Model_LfpDatum_member D c) (MAP CL_Level_param cv.levelParams))
                       (CL_structPsAt nF nPc ++ es))))))
End

(* Lean: ConLeche.Model.foldl_app_mem_mkPisAV  Model_Env_EnvModelM.lean:179 *)
Theorem CL_Model_foldl_app_mem_mkPisAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(B:CL_Term_Term) (tl:CL_Term_Term list) (rho:num -> 'V) (bs:'V list) (f:'V).
       CL_Semantics_SpineFit L rho tl bs ==>
       L.Mem f (CL_Semantics_interp L rho (CL_Semantics_mkPisAV tl B)) ==>
       L.Mem (FOLDL (CL_SetTheory_app L) f bs) (CL_Semantics_interp L (CL_Semantics_consList bs rho) B))
Proof
  gen_tac >> disch_tac >> gen_tac >>
  Induct_on `tl` >> rpt gen_tac >> Cases_on `bs` >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def,
        CL_Semantics_mkPisAV_def, CL_Semantics_interp_pi] >>
  rpt strip_tac >> first_x_assum irule >> simp [] >>
  qspecl_then [`L`, `CL_Semantics_interp L rho h`, `f`, `h'`,
    `\x. CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Semantics_mkPisAV tl B)`]
    mp_tac CL_SetModel_app_mem_piV >> simp []
QED

(* Lean: ConLeche.Model.mkPisAV_mem_univZero  Model_Env_EnvModelM.lean:196 *)
Theorem CL_Model_mkPisAV_mem_univZero:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(B:CL_Term_Term) (tl:CL_Term_Term list) (rho:num -> 'V).
       (!(bs:'V list).
          CL_Semantics_SpineFit L rho tl bs ==>
          L.Mem (CL_Semantics_interp L (CL_Semantics_consList bs rho) B) (CL_SetTheory_univZero L)) ==>
       L.Mem (CL_Semantics_interp L rho (CL_Semantics_mkPisAV tl B)) (CL_SetTheory_univZero L))
Proof
  gen_tac >> disch_tac >> gen_tac >>
  Induct_on `tl` >-
    (rpt strip_tac >> first_x_assum (qspec_then `[]` mp_tac) >>
     simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def, CL_Semantics_mkPisAV_def]) >>
  rpt strip_tac >> simp [CL_Semantics_mkPisAV_def, CL_Semantics_interp_pi, CL_SetModel_piV_def] >>
  `CL_SetModel_propN L (CL_Semantics_interp L rho h)
     (\x. CL_Semantics_interp L (CL_Semantics_cons x rho) (CL_Semantics_mkPisAV tl B)) = 0` by
    (simp [CL_SetModel_propN_eq_zero] >> rpt strip_tac >>
     first_x_assum irule >> rpt strip_tac >>
     qpat_x_assum `!bs. _` (qspec_then `x::bs` mp_tac) >>
     simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def]) >>
  simp [CL_SetModel_piR_zero_mem_univZero]
QED

(* Lean: ConLeche.Model.isTy_of_wd_mkPisAV  Model_Env_EnvModelM.lean:210 *)
Theorem CL_Model_isTy_of_wd_mkPisAV:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(B:CL_Term_Term) (tl:CL_Term_Term list) (rho:num -> 'V) (bs:'V list).
       tl <> [] ==>
       CL_Semantics_WellDenoted L rho (CL_Semantics_mkPisAV tl B) ==>
       CL_Semantics_SpineFit L rho tl bs ==>
       CL_SetTheory_IsTy L (CL_Semantics_interp L (CL_Semantics_consList bs rho) B))
Proof
  gen_tac >> disch_tac >> gen_tac >>
  Induct_on `tl` >- simp [] >>
  rpt gen_tac >> Cases_on `bs` >>
  simp [CL_Semantics_SpineFit_def, CL_Semantics_consList_def,
        CL_Semantics_mkPisAV_def, CL_Semantics_WellDenoted_pi] >>
  rpt strip_tac >> Cases_on `tl` >-
    (Cases_on `t` >>
     fs [CL_Semantics_SpineFit_def, CL_Semantics_consList_def, CL_Semantics_mkPisAV_def] >>
     metis_tac []) >>
  first_x_assum irule >> simp [] >> metis_tac []
QED
