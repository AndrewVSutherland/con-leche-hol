Theory CL3_Model_IsModelBridge_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_SetTheory_Derive_Univ CLT_SetModel_Ops CLT_SetTheory_Core CLT_SetTheory_Derive_Pt CLT_Kernel_Env
  CLT_Kernel_Name CLT3_IsModel CLT_SetTheory_Derive_Empty CLT_Kernel_Basis_Names CLT_Kernel_Expr
  CLT_Kernel_Level CLT_Verify_Level CLT_Kernel_CoreDefs CLT_SetTheory_Derive_Graphs CL_SetModel_Ops_2
  CL3_Denotes_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.eqRel  Model_IsModelBridge.lean:47 *)
Definition CL_eqRel_def:
  (CL_eqRel : 'V CL_SetTheory_ops -> num -> 'V) (L:'V CL_SetTheory_ops) (k:num) =
    CL_SetModel_lamV L (CL_SetTheory_univ L k)
      (\(A:'V). CL_SetModel_lamV L A (\(a:'V). CL_SetModel_lamV L A (\(b:'V). CL_SetTheory_eqv L a b)))
End

(* Lean: ConLeche.posModel  Model_IsModelBridge.lean:51 *)
Definition CL_posModel_def:
  (CL_posModel : 'V CL_SetTheory_ops -> (CL_Name -> (CL_Name -> num) -> 'V) -> CL_Env -> CL_Name -> num list -> 'V)
    (L:'V CL_SetTheory_ops)
    (cval:CL_Name -> (CL_Name -> num) -> 'V)
    (env:CL_Env)
    (n:CL_Name)
    (vals:num list) =
    case CL_Env_findQ env n of
      SOME (ci:CL_ConstantInfo) =>
          cval n (CL_Level_assign (CL_ConstantInfo_toConstantVal ci).levelParams vals)
    | NONE => (if n = CL_eqName then CL_eqRel L (CL_List_headD vals 0) else CL_SetTheory_empty L)
End

(* Lean: ConLeche.CvalLocal  Model_IsModelBridge.lean:66 *)
Definition CL_CvalLocal_def:
  (CL_CvalLocal : (CL_Name -> (CL_Name -> num) -> 'V) -> CL_Env -> bool)
    (cval:CL_Name -> (CL_Name -> num) -> 'V)
    (env:CL_Env) <=>
    !(n:CL_Name) (ci:CL_ConstantInfo).
      CL_Env_findQ env n = SOME ci ==>
      (!(psi1:CL_Name -> num) (psi2:CL_Name -> num).
         (!(p:CL_Name). MEM p (CL_ConstantInfo_toConstantVal ci).levelParams ==> psi1 p = psi2 p) ==>
         cval n psi1 = cval n psi2)
End

(* Lean: ConLeche.assign_map_eval  Model_IsModelBridge.lean:71 *)
Theorem CL_assign_map_eval:
  !(phi:CL_Name -> num) (ps:CL_Name list) (us:CL_Level list).
    LENGTH us = LENGTH ps ==>
    (!(p:CL_Name).
       MEM p ps ==> CL_Level_assign ps (MAP (CL_Level_eval phi) us) p = CL_Level_substFn phi ps us p)
Proof
  gen_tac >> Induct >> simp [] >> Cases_on `us` >>
  simp [CL_Level_assign_def, CL_Level_substFn_def] >> metis_tac []
QED

(* Lean: ConLeche.eval_natLitToConstructor  Model_IsModelBridge.lean:85 *)
Theorem CL_eval_natLitToConstructor:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(model:CL_Name -> num list -> 'V) (phi:CL_Name -> num) (rho:num -> 'V) (n:num).
       CL_Expr_eval L model phi rho (CL_natLitToConstructor n) =
         CL_Expr_eval L model phi rho (CL_Expr_lit (CL_Literal_natVal n)))
Proof
  rpt gen_tac >> disch_tac >> rpt gen_tac >> Cases_on `n` >>
  simp [CL_natLitToConstructor_def, CL_Expr_eval_def, CL_natLitVal_def]
QED

(* Lean: ConLeche.eval_strLitToConstructor  Model_IsModelBridge.lean:91 *)
Theorem CL_eval_strLitToConstructor:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(model:CL_Name -> num list -> 'V) (phi:CL_Name -> num) (rho:num -> 'V) (s:CL_String).
       CL_Expr_eval L model phi rho (CL_strLitToConstructor s) =
         CL_Expr_eval L model phi rho (CL_Expr_lit (CL_Literal_strVal s)))
Proof
  rpt gen_tac >> disch_tac >> ntac 3 gen_tac >>
  simp [CL_strLitToConstructor_def, CL_Expr_eval_def, CL_strLitVal_def] >>
  gen_tac >> AP_TERM_TAC >> Induct_on `s` >> simp [CL_Expr_eval_def, CL_Level_eval_def]
QED

(* Lean: ConLeche.AgreesOn  Model_IsModelBridge.lean:105 *)
Definition CL_AgreesOn_def:
  (CL_AgreesOn : 'V CL_SetTheory_ops -> (CL_Name -> num list -> 'V) -> (CL_Name -> (CL_Name -> num) -> 'V) -> CL_Env -> bool)
    (L:'V CL_SetTheory_ops)
    (model:CL_Name -> num list -> 'V)
    (cval:CL_Name -> (CL_Name -> num) -> 'V)
    (env:CL_Env) <=>
    !(n:CL_Name) (ci:CL_ConstantInfo). CL_Env_findQ env n = SOME ci ==> model n = CL_posModel L cval env n
End

(* Lean: ConLeche.agreesOn_posModel  Model_IsModelBridge.lean:111 *)
Theorem CL_agreesOn_posModel:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env).
       CL_AgreesOn L (CL_posModel L cval env) cval env)
Proof
  simp [CL_AgreesOn_def]
QED

(* Lean: ConLeche.eval_of_Denotes  Model_IsModelBridge.lean:114 *)
Theorem CL_eval_of_Denotes:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env).
       CL_CvalLocal cval env ==>
       (!(model:CL_Name -> num list -> 'V).
          CL_AgreesOn L model cval env ==>
          (!(phi:CL_Name -> num) (rho:num -> 'V) (e:CL_Expr) (v:'V).
             CL_Denotes L cval env phi rho e v ==> CL_Expr_eval L model phi rho e = v)))
Proof
  gen_tac >> disch_tac >> ntac 2 gen_tac >> disch_tac >>
  gen_tac >> disch_tac >> gen_tac >>
  ho_match_mp_tac CL_Denotes_ind >> rpt conj_tac >> rpt strip_tac >>
  simp [GSYM CL_eval_natLitToConstructor, GSYM CL_eval_strLitToConstructor] >>
  fs [CL_Expr_eval_def]
  >- (rename1 `model n (MAP (CL_Level_eval phi) us) = _` >>
      `model n = CL_posModel L cval env n` by metis_tac [CL_AgreesOn_def] >>
      simp [CL_posModel_def] >>
      qpat_x_assum `CL_CvalLocal _ _` mp_tac >>
      simp [CL_CvalLocal_def] >> disch_then (drule_then irule) >>
      simp [CL_assign_map_eval])
  >- (irule CL_SetModel_lamV_congr >> simp [])
  >- (irule CL_SetModel_piV_congr >> simp [])
QED
