Theory CL3_Model_Denotes_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CL_Semantics_Kit_1
  CLT_Verify_Denote_VClosed CLT3_IsModel CLT_SetModel_TupleTower CLT_SetTheory_Derive_Sigma CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Verify_Level CLT_Verify_Denote CL_Semantics_Interp_1 CLT_Kernel_Basis_Names
  CLT_Kernel_CoreDefs CLT_SetTheory_Derive_Graphs CL_Verify_EnvGuards_1 CL_Verify_EnvGuards_2 CLT_Verify_Shift
  CLT_Kernel_ExprOps CL3_Denotes_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.cvalOf  Model_Denotes.lean:47 *)
Definition CL_Model_cvalOf_def:
  (CL_Model_cvalOf : 'V CL_SetTheory_ops -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Name -> (CL_Name -> num) -> 'V)
    (L:'V CL_SetTheory_ops)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (n:CL_Name)
    (psi:CL_Name -> num) =
    CL_Semantics_interp L (\(x:num). CL_SetTheory_empty L) (acval n psi)
End

(* Lean: ConLeche.Model.interp_cvalOf  Model_Denotes.lean:62 *)
Theorem CL_Model_interp_cvalOf:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       (!(n:CL_Name) (psi:CL_Name -> num). CL_Term_Term_Closed (acval n psi)) ==>
       (!(n:CL_Name) (psi:CL_Name -> num) (rho:num -> 'V).
          CL_Semantics_interp L rho (acval n psi) = CL_Model_cvalOf L acval n psi))
Proof
  rpt strip_tac >>
  simp [CL_Model_cvalOf_def] >>
  irule CL_Semantics_interp_closed >>
  fs [CL_Term_Term_Closed_def]
QED

(* Lean: ConLeche.Model.push_eq_cons  Model_Denotes.lean:69 *)
Theorem CL_Model_push_eq_cons:
  !(x:'V) (rho:num -> 'V). CL_push x rho = CL_Semantics_cons x rho
Proof
  rw [FUN_EQ_THM] >> Cases_on `x'` >> simp [CL_push_def, CL_Semantics_cons_def]
QED

(* Lean: ConLeche.Model.field_eq_projS  Model_Denotes.lean:72 *)
Theorem CL_Model_field_eq_projS:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==> (!(i:num) (p:'V). CL_field L i p = CL_SetTheory_Tower_projS L i p)
Proof
  rpt gen_tac >> strip_tac >> Induct >>
  simp [CL_field_def, CL_SetTheory_Tower_projS_def]
QED

(* Lean: ConLeche.Model.Denotes_const_nil  Model_Denotes.lean:78 *)
Theorem CL_Model_Denotes_const_nil:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (rho:num -> 'V) (n:CL_Name) (ci:CL_ConstantInfo).
       CL_Env_findQ env n = SOME ci ==>
       (CL_ConstantInfo_toConstantVal ci).levelParams = [] ==>
       CL_Denotes L cval env phi rho (CL_Expr_const n []) (cval n (CL_Level_substFn phi [] [])))
Proof
  rpt strip_tac >>
  qspecl_then [`L`, `cval`, `env`, `phi`, `rho`, `n`, `[]`, `ci`] mp_tac
    CL_Denotes_const >> simp []
QED

(* Lean: ConLeche.Model.Denotes_const_one  Model_Denotes.lean:88 *)
Theorem CL_Model_Denotes_const_one:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(cval:CL_Name -> (CL_Name -> num) -> 'V) (env:CL_Env) (phi:CL_Name -> num) (rho:num -> 'V) (n:CL_Name) (ci:CL_ConstantInfo) (p:CL_Name).
       CL_Env_findQ env n = SOME ci ==>
       (CL_ConstantInfo_toConstantVal ci).levelParams = [p] ==>
       CL_Denotes L cval env phi rho (CL_Expr_const n [CL_Level_zero])
         (cval n (CL_Level_substFn phi (CL_Verify_levelParamsAt env n) [CL_Level_zero])))
Proof
  rpt strip_tac >>
  simp [CL_Verify_levelParamsAt_def] >>
  qspecl_then [`L`, `cval`, `env`, `phi`, `rho`, `n`, `[CL_Level_zero]`, `ci`]
    mp_tac CL_Denotes_const >> simp []
QED

(* Lean: ConLeche.Model.Denotes_natLitToConstructor  Model_Denotes.lean:101 *)
Theorem CL_Model_Denotes_natLitToConstructor:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       (!(n:CL_Name) (psi:CL_Name -> num). CL_Term_Term_Closed (acval n psi)) ==>
       (!(env:CL_Env) (phi:CL_Name -> num).
          CL_natLitSupported env ==>
          (!(rho:num -> 'V) (k:num).
             CL_Denotes L (CL_Model_cvalOf L acval) env phi rho (CL_natLitToConstructor k)
               (CL_Semantics_interp L rho
                  (CL_Verify_natLitT (acval CL_natZeroName (CL_Level_substFn phi [] []))
                     (acval CL_natSuccName (CL_Level_substFn phi [] []))
                     k)))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> disch_tac >> gen_tac >>
  drule_then (qspec_then `acval` (drule_then assume_tac)) CL_Model_interp_cvalOf >>
  drule CL_natLitSupported_inv >> strip_tac >>
  `CL_Denotes L (CL_Model_cvalOf L acval) env phi rho
     (CL_Expr_const CL_natZeroName [])
     (CL_Model_cvalOf L acval CL_natZeroName (CL_Level_substFn phi [] []))` by
    (qspecl_then [`L`, `CL_Model_cvalOf L acval`, `env`, `phi`, `rho`,
                  `CL_natZeroName`, `[]`, `CL_ConstantInfo_ctorInfo cv0 i0 j0 T0`]
       mp_tac CL_Denotes_const >> simp [CL_ConstantInfo_toConstantVal_def]) >>
  `CL_Denotes L (CL_Model_cvalOf L acval) env phi rho
     (CL_Expr_const CL_natSuccName [])
     (CL_Model_cvalOf L acval CL_natSuccName (CL_Level_substFn phi [] []))` by
    (qspecl_then [`L`, `CL_Model_cvalOf L acval`, `env`, `phi`, `rho`,
                  `CL_natSuccName`, `[]`, `CL_ConstantInfo_ctorInfo cv1 i1 j1 T1`]
       mp_tac CL_Denotes_const >> simp [CL_ConstantInfo_toConstantVal_def]) >>
  Induct >> simp [CL_natLitToConstructor_def, CL_Verify_natLitT_def,
                  CL_Semantics_interp_app] >>
  irule CL_Denotes_app >> simp [] >> irule CL_Denotes_natLit >> simp []
QED

(* Lean: ConLeche.Model.Denotes_charList  Model_Denotes.lean:120 *)
Theorem CL_Model_Denotes_charList:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       (!(n:CL_Name) (psi:CL_Name -> num). CL_Term_Term_Closed (acval n psi)) ==>
       (!(env:CL_Env) (phi:CL_Name -> num).
          CL_strLitSupported env ==>
          (!(rho:num -> 'V) (l:CL_Char list).
             CL_Denotes L (CL_Model_cvalOf L acval) env phi rho
               (FOLDR
                  (\(c:CL_Char) (e:CL_Expr).
                     CL_Expr_app
                       (CL_Expr_app
                          (CL_Expr_app (CL_Expr_const CL_listConsName [CL_Level_zero])
                             (CL_Expr_const CL_charName []))
                          (CL_Expr_app (CL_Expr_const CL_charOfNatName [])
                             (CL_Expr_lit (CL_Literal_natVal (CL_Char_toNat c)))))
                       e)
                  (CL_Expr_app (CL_Expr_const CL_listNilName [CL_Level_zero]) (CL_Expr_const CL_charName []))
                  l)
               (CL_Semantics_interp L rho
                  (CL_Verify_charListT
                     (CL_Term_Term_app
                        (acval CL_listNilName
                           (CL_Level_substFn phi (CL_Verify_levelParamsAt env CL_listNilName) [CL_Level_zero]))
                        (acval CL_charName (CL_Level_substFn phi [] [])))
                     (CL_Term_Term_app
                        (acval CL_listConsName
                           (CL_Level_substFn phi (CL_Verify_levelParamsAt env CL_listConsName)
                              [CL_Level_zero]))
                        (acval CL_charName (CL_Level_substFn phi [] [])))
                     (acval CL_charOfNatName (CL_Level_substFn phi [] []))
                     (acval CL_natZeroName (CL_Level_substFn phi [] []))
                     (acval CL_natSuccName (CL_Level_substFn phi [] []))
                     l)))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> disch_tac >> gen_tac >>
  drule_then (qspec_then `acval` (drule_then assume_tac)) CL_Model_interp_cvalOf >>
  drule_then (qspec_then `acval` (drule_then assume_tac))
    CL_Model_Denotes_natLitToConstructor >>
  drule CL_strLitSupported_inv >> strip_tac >>
  drule_then (fn h =>
    let fun add n ci p =
      qspecl_then [`CL_Model_cvalOf L acval`, `env`, `phi`, `rho`, n, ci, p] mp_tac h >>
      simp [] >> strip_tac
    in add `CL_listNilName` `ciN` `pN` >> add `CL_listConsName` `ciC` `pC` end)
    CL_Model_Denotes_const_one >>
  drule_then (fn h =>
    let fun add n ci =
      qspecl_then [`CL_Model_cvalOf L acval`, `env`, `phi`, `rho`, n, ci] mp_tac h >>
      simp [] >> strip_tac
    in add `CL_charName` `ciH` >> add `CL_charOfNatName` `ciF` end)
    CL_Model_Denotes_const_nil >>
  Induct >> rpt gen_tac >> simp [CL_Verify_charListT_def, CL_Semantics_interp_app] >>
  rpt (irule CL_Denotes_app >> conj_tac) >> simp [] >>
  irule CL_Denotes_natLit >> simp []
QED

(* Lean: ConLeche.Model.Denotes_strLitToConstructor  Model_Denotes.lean:159 *)
Theorem CL_Model_Denotes_strLitToConstructor:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       (!(n:CL_Name) (psi:CL_Name -> num). CL_Term_Term_Closed (acval n psi)) ==>
       (!(env:CL_Env) (phi:CL_Name -> num).
          CL_strLitSupported env ==>
          (!(rho:num -> 'V) (s:CL_String).
             CL_Denotes L (CL_Model_cvalOf L acval) env phi rho (CL_strLitToConstructor s)
               (CL_Semantics_interp L rho
                  (CL_Term_Term_app (acval CL_stringOfListName (CL_Level_substFn phi [] []))
                     (CL_Verify_charListT
                        (CL_Term_Term_app
                           (acval CL_listNilName
                              (CL_Level_substFn phi (CL_Verify_levelParamsAt env CL_listNilName)
                                 [CL_Level_zero]))
                           (acval CL_charName (CL_Level_substFn phi [] [])))
                        (CL_Term_Term_app
                           (acval CL_listConsName
                              (CL_Level_substFn phi (CL_Verify_levelParamsAt env CL_listConsName)
                                 [CL_Level_zero]))
                           (acval CL_charName (CL_Level_substFn phi [] [])))
                        (acval CL_charOfNatName (CL_Level_substFn phi [] []))
                        (acval CL_natZeroName (CL_Level_substFn phi [] []))
                        (acval CL_natSuccName (CL_Level_substFn phi [] []))
                        s))))))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> disch_tac >> rpt gen_tac >>
  drule_then (qspec_then `acval` (drule_then assume_tac)) CL_Model_interp_cvalOf >>
  drule_then (qspec_then `acval` (drule_then assume_tac)) CL_Model_Denotes_charList >>
  drule CL_strLitSupported_inv >> strip_tac >>
  simp [CL_strLitToConstructor_def, CL_Semantics_interp_app] >>
  irule CL_Denotes_app >> simp [] >>
  drule_then (qspecl_then [`CL_Model_cvalOf L acval`, `env`, `phi`, `rho`,
                           `CL_stringOfListName`, `ciO`] mp_tac)
    CL_Model_Denotes_const_nil >> simp []
QED

(* Lean: ConLeche.Model.fvarsBelow_zero_of_not_hasFvar  Model_Denotes.lean:185 *)
Theorem CL_Model_fvarsBelow_zero_of_not_hasFvar:
  !(e:CL_Expr). ~CL_Expr_hasFvar e ==> CL_Expr_fvarsBelow 0 e
Proof
  Induct >> simp [CL_Expr_fvarsBelow_def, CL_Expr_hasFvar_def] >> metis_tac []
QED
