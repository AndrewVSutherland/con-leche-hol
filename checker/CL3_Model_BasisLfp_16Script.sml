Theory CL3_Model_BasisLfp_16
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Name CLT3_Kernel_CoreDefs CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit
  CLT_SetTheory_Core CLT_Verify_Denote CLT_Kernel_Expr CL_Semantics_Sat_1 CLT_Semantics_Sat CLT_Kernel_ExprOps
  CLT_Kernel_PropWhen CLT_Kernel_CoreDefs CLT3_Kernel_Inductives_StructParts CL3_Model_Env_BlockLfp_1
  CL3_Model_Env_BlockLfp_2 CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5
  CL3_Model_Env_BlockLfp_6 CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1
  CL3_Model_Env_EnvModelM_2 CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4
  CL3_Kernel_Inductives_Positivity_1 CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Verify_EnvWF_1
  CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3 CL3_Model_BasisLfp_1 CL3_Model_BasisLfp_2 CL3_Model_BasisLfp_3
  CL3_Model_BasisLfp_4 CL3_Model_BasisLfp_5 CL3_Model_BasisLfp_6 CL3_Model_BasisLfp_7 CL3_Model_BasisLfp_8
  CL3_Model_BasisLfp_9 CL3_Model_BasisLfp_10 CL3_Model_BasisLfp_11 CL3_Model_BasisLfp_12 CL3_Model_BasisLfp_13
  CL3_Model_BasisLfp_14 CL3_Model_BasisLfp_15
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem lfp0_lt_one[local]:
  (i:num) < 1 <=> i = 0
Proof
  decide_tac
QED

(* Lean: ConLeche.Model.lfp0_reads  Model_BasisLfp.lean:641 *)
Theorem CL_Model_lfp0_reads:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (cv:CL_ConstantVal) (caps:CL_IndCaps) (nm:CL_Name) (w:(CL_Name -> num) -> num) (FF:'V -> 'V) (inj:num -> 'V list -> 'V) (n:num) (cn:num -> CL_Name) (flds:num -> CL_Term_Term list).
       CL_Env_findQ env nm = SOME (CL_ConstantInfo_indInfo cv caps) ==>
       caps.nparams + caps.nIdx = 0 ==>
       (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
          (!(q:CL_Name). MEM q cv.levelParams ==> psi1 q = psi2 q) ==> w psi1 = w psi2) ==>
       (!(psi:CL_Name -> num). CL_Verify_denote acval env psi 0 cv.type = SOME (CL_Term_Term_sort (w psi))) ==>
       CL_Model_LfpReads L acval env (CL_Model_lfp0 L nm w FF inj n cn flds))
Proof
  simp [CL_Model_LfpReads_def, CL_Model_lfp0_def, CL_Model_LfpDatum_member_def,
        CL_List_getD_def, CL_Option_getD_def, oEL_def, lfp0_lt_one,
        CL_Semantics_mkPisAV_def] >>
  rpt strip_tac >> qexistsl_tac [`cv`, `caps`] >> simp [] >>
  rpt strip_tac >> qexistsl_tac [`[]`, `w psi`] >> simp [CL_Semantics_mkPisAV_def]
QED

Theorem lfp0_fields_refl[local]:
  !xs Delta. CL_Semantics_FieldsEqOn L Delta xs xs
Proof
  Induct >> simp [CL_Semantics_FieldsEqOn_def]
QED

(* Lean: ConLeche.Model.lfp0_ctorReads  Model_BasisLfp.lean:655 *)
Theorem CL_Model_lfp0_ctorReads:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (nm:CL_Name) (w:(CL_Name -> num) -> num) (FF:'V -> 'V) (inj:num -> 'V list -> 'V) (n:num) (cn:num -> CL_Name) (flds:num -> CL_Term_Term list).
       (!(j:num).
          j < n ==>
          (?(cv:CL_ConstantVal) (nF:num) (iT:CL_Name).
             CL_Env_findQ env (cn j) = SOME (CL_ConstantInfo_ctorInfo cv 0 nF iT) /\
             ~CL_Expr_hasFvar cv.type /\
             (?(cvm:CL_ConstantVal) (caps:CL_IndCaps).
                CL_Env_findQ env nm = SOME (CL_ConstantInfo_indInfo cvm caps) /\
                cvm.levelParams = cv.levelParams) /\
             (?(A:CL_Expr).
                CL_nestCanonCrest [nm] (MAP CL_Level_param cv.levelParams) 0 cv.type = SOME A /\
                ~CL_Expr_nestOcc [nm] 0 0 A /\
                (!(psi:CL_Name -> num).
                   LENGTH (flds j) = nF /\
                   (?(ab:CL_Term_Term list).
                      CL_Verify_denote acval env psi 1 A =
                        SOME (CL_Semantics_mkPisAV ab (CL_Term_Term_bvar nF)) /\
                      ab = flds j))))) ==>
       CL_Model_LfpCtorReads L acval env (CL_Model_lfp0 L nm w FF inj n cn flds))
Proof
  simp [CL_Model_LfpCtorReads_def, CL_Model_lfp0_def,
        CL_Model_LfpDatum_member_def, CL_List_getD_def, CL_Option_getD_def,
        oEL_def, lfp0_lt_one, CL_Term_Term_mkAppN_def,
        CL_Semantics_Sat_nil] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> disch_tac >>
  rpt gen_tac >> disch_tac >> first_x_assum (drule_then strip_assume_tac) >>
  qexistsl_tac [`cv`, `0`, `nF`, `iT`] >>
  simp [CL_Semantics_Sat_nil] >>
  gen_tac >> qexists_tac `flds j` >> simp [lfp0_fields_refl]
QED

(* Lean: ConLeche.Model.lfp0_caps  Model_BasisLfp.lean:686 *)
Theorem CL_Model_lfp0_caps:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (cv:CL_ConstantVal) (caps:CL_IndCaps) (nm:CL_Name) (w:(CL_Name -> num) -> num) (FF:'V -> 'V) (inj:num -> 'V list -> 'V) (n:num) (cn:num -> CL_Name) (flds:num -> CL_Term_Term list).
       CL_Env_findQ env nm = SOME (CL_ConstantInfo_indInfo cv caps) ==>
       (!(psi:CL_Name -> num). w psi = 0 ==> CL_PropWhen_holds psi (CL_formerZ cv)) ==>
       caps.nparams + caps.nIdx = 0 ==>
       (!(j:num).
          j < n ==>
          (?(cv':CL_ConstantVal) (nPc:num) (nF:num) (iT:CL_Name).
             CL_Env_findQ env (cn j) = SOME (CL_ConstantInfo_ctorInfo cv' nPc nF iT) /\
             (?(bs:CL_Expr list) (es:CL_Expr list).
                CL_Expr_stripPis (nPc + nF) cv'.type =
                  SOME
                    (bs,
                     CL_Expr_mkAppN (CL_Expr_const nm (MAP CL_Level_param cv'.levelParams))
                       (CL_structPsAt nF nPc ++ es))))) ==>
       CL_Model_LfpCaps L env (CL_Model_lfp0 L nm w FF inj n cn flds))
Proof
  simp [CL_Model_LfpCaps_def, CL_Model_lfp0_def, CL_Model_LfpDatum_member_def,
        CL_List_getD_def, CL_Option_getD_def, oEL_def, lfp0_lt_one] >>
  rpt strip_tac >> qexistsl_tac [`cv`, `caps`] >> simp []
QED

(* Lean: ConLeche.Model.lfp0_stored  Model_BasisLfp.lean:707 *)
Theorem CL_Model_lfp0_stored:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (cv:CL_ConstantVal) (caps:CL_IndCaps) (w:(CL_Name -> num) -> num) (FF:'V -> 'V) (inj:num -> 'V list -> 'V) (cn:num -> CL_Name) (flds:num -> CL_Term_Term list).
       CL_Model_LfpStored L
         <| consts := (CL_ConstantInfo_indInfo cv caps :: env.consts) ; tables := env.tables |>
         (CL_Model_lfp0 L cv.name w FF inj 0 cn flds))
Proof
  simp [CL_Model_LfpStored_def, CL_Model_lfp0_def, CL_Model_LfpDatum_member_def,
        CL_List_getD_def, CL_Option_getD_def, oEL_def, lfp0_lt_one,
        CL_Env_findQ_def, FIND_thm, CL_ConstantInfo_name_def,
        CL_ConstantInfo_toConstantVal_def]
QED

(* Lean: ConLeche.Model.lfp0_stored_of  Model_BasisLfp.lean:720 *)
Theorem CL_Model_lfp0_stored_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (nm:CL_Name) (w:(CL_Name -> num) -> num) (FF:'V -> 'V) (inj:num -> 'V list -> 'V) (n:num) (cn:num -> CL_Name) (flds:num -> CL_Term_Term list).
       (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
          CL_Env_findQ env nm = SOME (CL_ConstantInfo_indInfo cv caps)) ==>
       (!(j:num).
          j < n ==>
          (?(cv:CL_ConstantVal) (nP:num) (nF:num) (iT:CL_Name).
             CL_Env_findQ env (cn j) = SOME (CL_ConstantInfo_ctorInfo cv nP nF iT))) ==>
       CL_Model_LfpStored L env (CL_Model_lfp0 L nm w FF inj n cn flds))
Proof
  simp [CL_Model_LfpStored_def, CL_Model_lfp0_def, CL_Model_LfpDatum_member_def,
        CL_List_getD_def, CL_Option_getD_def, oEL_def, lfp0_lt_one]
QED
