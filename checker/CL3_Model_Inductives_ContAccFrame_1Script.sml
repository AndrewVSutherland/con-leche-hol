Theory CL3_Model_Inductives_ContAccFrame_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Prelude CLT_Semantics_Interp CLT_SetTheory_Derive_Univ CL_Semantics_Sat_1 CLT_Semantics_Sat CLT_SetTheory_Core
  CLT_Kernel_Expr CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_ExprOps
  CLT_Semantics_Tower_TowerKit CLT_Kernel_Env CLT_Model_Env_EnvModel CLT_Verify_Shift CLT_Verify_Denote
  CL3_Semantics_Inductives_FieldsEqOn_1 CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2
  CL3_Semantics_Tower_TowerKit_3 CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5
  CL3_Semantics_Tower_TowerKit_6 CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8
  CL3_Semantics_Tower_TowerKit_9 CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11
  CL3_Semantics_Tower_TowerKit_12 CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14
  CL3_Kernel_Inductives_Positivity_1 CL3_Model_Inductives_NestPosAcc_1 CL3_Model_Inductives_NestPosAcc_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.ParamPos  Model_Inductives_ContAccFrame.lean:49 *)
Definition CL_Model_ParamPos_def:
  (CL_Model_ParamPos : num -> num -> num -> bool) (b:num) (nP:num) (p:num) <=> p < b /\ b - 1 - p < nP
End

(* Lean: ConLeche.Model.FieldsBound.of_eqOn  Model_Inductives_ContAccFrame.lean:53 *)
Theorem CL_Model_FieldsBound_of_eqOn:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(w:num) (Delta:CL_Term_Term list) (As:CL_Term_Term list) (Bs:CL_Term_Term list) (rho:num -> 'V).
       CL_Semantics_FieldsEqOn L Delta As Bs ==>
       CL_Semantics_Sat L Delta rho ==>
       CL_Semantics_FieldsBound L w rho As ==>
       CL_Semantics_FieldsBound L w rho Bs)
Proof
  rpt gen_tac >> strip_tac >> gen_tac >>
  qid_spec_tac `As` >> Induct_on `As` >> rpt gen_tac >> Cases_on `Bs` >>
  simp [CL_Semantics_FieldsEqOn_def, CL_Semantics_FieldsBound_def] >>
  rpt strip_tac >> metis_tac [CL_Semantics_Sat_cons]
QED

(* Lean: ConLeche.Model.outTele_list  Model_Inductives_ContAccFrame.lean:67 *)
Theorem CL_Model_outTele_list:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (ctx:CL_NestCtx) (prog:CL_NestHole list) (ks:CL_NestFieldKind list) (nds:CL_Expr list) (d:num) (Delta:CL_Term_Term list) (abD:CL_Term_Term list) (B:CL_Term_Term).
          LENGTH abD = LENGTH nds ==>
          CL_Model_OutTele L env m phi ctx prog ks nds d Delta (CL_Semantics_mkPisAV abD B) ==>
          (?(N:CL_Term_Term list).
             LENGTH N = LENGTH nds /\
             CL_Semantics_FieldsEqOn L Delta abD N /\
             (!(i:num) (nd:CL_Expr).
                oEL i nds = SOME nd ==>
                (?(na:CL_Term_Term).
                   oEL i N = SOME na /\
                   CL_Verify_denote m env phi (d + i) nd = SOME na /\
                   CL_Expr_looseBVarsBounded 0 nd /\
                   CL_Expr_WScoped (d + i) nd /\
                   (CL_List_getD ks i CL_NestFieldKind_ordinary = CL_NestFieldKind_ordinary ==>
                    ~CL_Expr_nestOcc ctx.names ctx.nP (CL_NestCtx_hiAt ctx (LENGTH prog)) nd))))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >>
  qid_spec_tac `B` >> qid_spec_tac `abD` >> qid_spec_tac `Delta` >>
  qid_spec_tac `d` >> qid_spec_tac `ks` >> qid_spec_tac `nds` >>
  Induct_on `nds` >> rpt gen_tac >> Cases_on `ks` >> Cases_on `abD` >>
  simp [CL_Semantics_mkPisAV_def, CL_Model_OutTele_def, CL_Semantics_FieldsEqOn_def, oEL_def] >>
  rpt strip_tac >>
  fs [CL_Model_OutOk_def] >>
  first_x_assum (qspecl_then [`t`, `d + 1`, `h''::Delta`, `t'`, `B`] mp_tac) >>
  simp [] >> strip_tac >>
  qexists_tac `na::N` >>
  simp [CL_Semantics_FieldsEqOn_def] >>
  TRY (conj_tac >- metis_tac []) >>
  rpt gen_tac >> Cases_on `i` >>
  simp [oEL_def, CL_List_getD_def, CL_Option_getD_def, ADD_CLAUSES] >>
  strip_tac
  >- gvs [] >>
  qpat_x_assum `!i nd. oEL i nds = SOME nd ==> _`
    (qspecl_then [`n`, `nd`] mp_tac) >>
  simp [CL_List_getD_def, CL_Option_getD_def, GSYM ADD1, ADD_CLAUSES]
QED
