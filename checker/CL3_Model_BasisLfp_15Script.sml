Theory CL3_Model_BasisLfp_15
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Env
  CLT_Term_Syntax CLT_Kernel_Name CLT3_Kernel_CoreDefs CLT_Semantics_Interp CLT_Semantics_Tower_TowerKit
  CLT_SetTheory_Core CLT_Verify_Denote CLT_Kernel_PropWhen CLT_Kernel_Expr CLT_Kernel_CoreDefs
  CLT3_Kernel_Inductives_StructParts CLT_Kernel_ExprOps CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Env_EnvModelM_1 CL3_Model_Env_EnvModelM_2
  CL3_Model_Env_EnvModelM_3 CL3_Model_Env_EnvModelM_4 CL3_Model_BasisLfp_1 CL3_Model_BasisLfp_2
  CL3_Model_BasisLfp_3 CL3_Model_BasisLfp_4 CL3_Model_BasisLfp_5 CL3_Model_BasisLfp_6 CL3_Model_BasisLfp_7
  CL3_Model_BasisLfp_8 CL3_Model_BasisLfp_9 CL3_Model_BasisLfp_10 CL3_Model_BasisLfp_11 CL3_Model_BasisLfp_12
  CL3_Model_BasisLfp_13 CL3_Model_BasisLfp_14
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.eqLfp_reads  Model_BasisLfp.lean:598 *)
Theorem CL_Model_eqLfp_reads:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(nm:CL_Name) (cn:CL_Name) (lv:(CL_Name -> num) -> num) (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (cv:CL_ConstantVal) (caps:CL_IndCaps).
       CL_Env_findQ env nm = SOME (CL_ConstantInfo_indInfo cv caps) ==>
       caps.nparams + caps.nIdx = 3 ==>
       (!(psi:CL_Name -> num).
          CL_Verify_denote acval env psi 0 cv.type =
            SOME
              (CL_Term_Term_pi (CL_Term_Term_sort (lv psi))
                 (CL_Term_Term_pi (CL_Term_Term_bvar 0)
                    (CL_Term_Term_pi (CL_Term_Term_bvar 1) (CL_Term_Term_sort 0))))) ==>
       CL_Model_LfpReads L acval env (CL_Model_eqLfp L nm cn lv))
Proof
  simp [CL_Model_LfpReads_def, CL_Model_eqLfp_def,
        CL_Model_LfpDatum_member_def, CL_List_getD_def, CL_Option_getD_def, oEL_THM,
        CL_Semantics_mkPisAV_def, DECIDE ``!n:num. n < 1 <=> n = 0``] >>
  rpt strip_tac >>
  qexists_tac `[CL_Term_Term_sort (lv psi); CL_Term_Term_bvar 0; CL_Term_Term_bvar 1]` >>
  qexists_tac `0` >> simp [CL_Semantics_mkPisAV_def]
QED

(* Lean: ConLeche.Model.eqLfp_caps  Model_BasisLfp.lean:609 *)
Theorem CL_Model_eqLfp_caps:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(nm:CL_Name) (cn:CL_Name) (lv:(CL_Name -> num) -> num) (env:CL_Env) (cv:CL_ConstantVal) (caps:CL_IndCaps).
       CL_Env_findQ env nm = SOME (CL_ConstantInfo_indInfo cv caps) ==>
       (!(psi:CL_Name -> num). CL_PropWhen_holds psi (CL_formerZ cv)) ==>
       caps.nparams + caps.nIdx = 3 ==>
       (?(cv':CL_ConstantVal) (nPc:num) (nF:num) (iT:CL_Name).
          CL_Env_findQ env cn = SOME (CL_ConstantInfo_ctorInfo cv' nPc nF iT) /\
          (?(bs:CL_Expr list) (es:CL_Expr list).
             CL_Expr_stripPis (nPc + nF) cv'.type =
               SOME
                 (bs,
                  CL_Expr_mkAppN (CL_Expr_const nm (MAP CL_Level_param cv'.levelParams))
                    (CL_structPsAt nF nPc ++ es)))) ==>
       CL_Model_LfpCaps L env (CL_Model_eqLfp L nm cn lv))
Proof
  simp [CL_Model_LfpCaps_def, CL_Model_eqLfp_def,
        CL_Model_LfpDatum_member_def, CL_List_getD_def, CL_Option_getD_def, oEL_THM,
        DECIDE ``!n:num. n < 1 <=> n = 0``] >>
  metis_tac []
QED

(* Lean: ConLeche.Model.eqLfp_stored  Model_BasisLfp.lean:628 *)
Theorem CL_Model_eqLfp_stored:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(nm:CL_Name) (cn:CL_Name) (lv:(CL_Name -> num) -> num) (env:CL_Env).
       (?(cv:CL_ConstantVal) (caps:CL_IndCaps).
          CL_Env_findQ env nm = SOME (CL_ConstantInfo_indInfo cv caps)) ==>
       (?(cv:CL_ConstantVal) (nP:num) (nF:num) (iT:CL_Name).
          CL_Env_findQ env cn = SOME (CL_ConstantInfo_ctorInfo cv nP nF iT)) ==>
       CL_Model_LfpStored L env (CL_Model_eqLfp L nm cn lv))
Proof
  simp [CL_Model_LfpStored_def, CL_Model_eqLfp_def,
        CL_Model_LfpDatum_member_def, CL_List_getD_def, CL_Option_getD_def, oEL_THM,
        DECIDE ``!n:num. n < 1 <=> n = 0``]
QED
