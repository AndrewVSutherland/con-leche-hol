Theory CL3_Verify_Inductives_GenK53Rename_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple
  CLT_Kernel_CoreDefs CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_ExprOps CL_Kernel_ExprOps_1 CL_Verify_Subst_1
  CLT_Verify_Shift CL3_Kernel_Inductives_RecCheck_1 CL3_Verify_SubstFvars_1 CL3_Verify_SubstFvars_2
  CL3_Verify_SubstFvars_3 CL3_Verify_Inductives_ClassMatchRun_1 CL3_Verify_Inductives_ClassMatchRun_2
  CL3_Kernel_Inductives_FieldTele_1 CL3_Kernel_Inductives_FieldTele_2 CL3_Kernel_Inductives_FieldTele_3
  CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_NestCallSyn_1 CL3_Verify_Inductives_NestCallSyn_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.openPisAtFvars_targetPiDomsWith  Verify_Inductives_GenK53Rename.lean:35 *)
Theorem CL_openPisAtFvars_targetPiDomsWith:
  !(n:num) (TT:CL_Expr) (d:num) (fvs:CL_Expr list) (oo:CL_Expr).
    CL_openPisAtFvars n TT d = SOME (fvs, oo) ==>
    CL_targetPiDomsWith fvs TT = SOME (MAP CL_Expr_fvarTypeD fvs)
Proof
Induct_on `n` >- simp [CL_openPisAtFvars_def, CL_targetPiDomsWith_def] >>
  Cases_on `TT` >> rw [CL_openPisAtFvars_def, AllCaseEqs()] >>
  simp [CL_targetPiDomsWith_def, CL_Expr_fvarTypeD_def] >>
  metis_tac []
QED

(* Lean: ConLeche.targetPiDomsWith_substFvars  Verify_Inductives_GenK53Rename.lean:60 *)
Theorem CL_targetPiDomsWith_substFvars:
  !(b:num) (D:num) (s:num -> CL_Expr).
    (!(v:num). v < b ==> CL_Expr_looseBVarsBounded 0 (s v)) ==>
    (!(fvs:CL_Expr list) (TT:CL_Expr) (ws:CL_Expr list).
       CL_targetPiDomsWith fvs TT = SOME ws ==>
       CL_targetPiDomsWith (MAP (CL_Expr_substFvars b D s) fvs) (CL_Expr_substFvars b D s TT) =
         SOME (MAP (CL_Expr_substFvars b D s) ws))
Proof
rpt gen_tac >> strip_tac >>
  drule_then strip_assume_tac CL_Expr_substFvars_instantiate1 >>
  Induct_on `fvs` >- simp [CL_targetPiDomsWith_def] >>
  Cases_on `TT` >> rw [CL_targetPiDomsWith_def, CL_Expr_substFvars_def, OPTION_MAP_EQ_SOME] >>
  first_x_assum drule >> simp []
QED

(* Lean: ConLeche.targetPiDomsWith_erasedEq  Verify_Inductives_GenK53Rename.lean:83 *)
Theorem CL_targetPiDomsWith_erasedEq:
  !(fvs:CL_Expr list) (fvs':CL_Expr list) (TT:CL_Expr) (T':CL_Expr) (ws:CL_Expr list).
    CL_ErasedEqs fvs fvs' ==>
    CL_Expr_ErasedEq TT T' ==>
    CL_targetPiDomsWith fvs TT = SOME ws ==>
    (?(ws':CL_Expr list). CL_targetPiDomsWith fvs' T' = SOME ws' /\ CL_ErasedEqs ws ws')
Proof
Induct_on `fvs` >> Cases_on `fvs'` >>
  simp [CL_ErasedEqs_def, CL_targetPiDomsWith_def] >>
  Cases_on `TT` >> simp [CL_targetPiDomsWith_def] >>
  Cases_on `T'` >> rw [CL_Expr_ErasedEq_def, CL_targetPiDomsWith_def, OPTION_MAP_EQ_SOME]
  >> `CL_Expr_ErasedEq (CL_Expr_instantiate1 C0 h' 0) (CL_Expr_instantiate1 C0' h 0)`
       by (irule CL_Expr_ErasedEq_instantiate1 >> simp []) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  simp [CL_ErasedEqs_def]
QED

(* Lean: ConLeche.stripPis_substFvars  Verify_Inductives_GenK53Rename.lean:115 *)
Theorem CL_stripPis_substFvars:
  !(b:num) (D:num) (s:num -> CL_Expr).
    (!(v:num). v < b ==> (?(ty:CL_Expr). s v = CL_Expr_fvar v ty)) ==>
    (!(n:num) (e:CL_Expr).
       CL_Expr_stripPis n (CL_Expr_substFvars b D s e) =
         OPTION_MAP
           (\(q:CL_Expr list # CL_Expr).
              (MAP (CL_Expr_substFvars b D s) (FST q), CL_Expr_substFvars b D s (SND q)))
           (CL_Expr_stripPis n e))
Proof
rpt gen_tac >> strip_tac >> Induct_on `n` >- simp [CL_Expr_stripPis_def] >>
  Cases_on `e` >> simp [CL_Expr_substFvars_def, CL_Expr_stripPis_def]
  >- (IF_CASES_TAC >> simp [CL_Expr_stripPis_def] >>
      first_x_assum drule >> strip_tac >> simp [CL_Expr_stripPis_def]) >>
  Cases_on `CL_Expr_stripPis n C0` >> simp [] >>
  PairCases_on `x` >> simp []
QED

(* Lean: ConLeche.stripPis_erasedEq  Verify_Inductives_GenK53Rename.lean:138 *)
Theorem CL_stripPis_erasedEq:
  !(n:num) (A:CL_Expr) (B:CL_Expr) (tA:CL_Expr list) (lA:CL_Expr).
    CL_Expr_ErasedEq A B ==>
    CL_Expr_stripPis n A = SOME (tA, lA) ==>
    (?(tB:CL_Expr list) (lB:CL_Expr).
       CL_Expr_stripPis n B = SOME (tB, lB) /\
       LENGTH tA = LENGTH tB /\
       (!(l:num) (q:CL_Expr) (q':CL_Expr).
          oEL l tA = SOME q ==> oEL l tB = SOME q' ==> CL_Expr_ErasedEq q q') /\
       CL_Expr_ErasedEq lA lB)
Proof
Induct_on `n` >- (rw [CL_Expr_stripPis_def, oEL_def] >> simp []) >>
  Cases_on `A` >> simp [CL_Expr_stripPis_def] >>
  Cases_on `B` >> rw [CL_Expr_ErasedEq_def, CL_Expr_stripPis_def, OPTION_MAP_EQ_SOME, EXISTS_PROD] >>
  first_x_assum (drule_all_then (qx_choose_then `ds` (qx_choose_then `res` strip_assume_tac))) >>
  qexistsl_tac [`C'::ds`, `res`] >> simp [] >>
  Cases_on `l` >> simp [oEL_def] >> metis_tac []
QED

(* Lean: ConLeche.substFvars_erasedEq_self  Verify_Inductives_GenK53Rename.lean:175 *)
Theorem CL_substFvars_erasedEq_self:
  !(b:num) (D:num) (s:num -> CL_Expr).
    (!(v:num). v < b ==> (?(ty:CL_Expr). s v = CL_Expr_fvar v ty)) ==>
    (!(e:CL_Expr). CL_Expr_fvarsBelow b e ==> CL_Expr_ErasedEq (CL_Expr_substFvars b D s e) e)
Proof
rpt gen_tac >> strip_tac >> Induct >>
  simp [CL_Expr_substFvars_def, CL_Expr_ErasedEq_def, CL_Expr_fvarsBelow_def] >>
  rw [] >> first_x_assum drule >> strip_tac >> simp [CL_Expr_ErasedEq_def]
QED

(* Lean: ConLeche.gk_erase_mkAppN  Verify_Inductives_GenK53Rename.lean:200 *)
Theorem CL_gk_erase_mkAppN:
  !(ass:CL_Expr list) (f:CL_Expr).
    CL_Expr_eraseFVarTys (CL_Expr_mkAppN f ass) =
      CL_Expr_mkAppN (CL_Expr_eraseFVarTys f) (MAP CL_Expr_eraseFVarTys ass)
Proof
Induct_on `ass` >> simp [CL_Expr_mkAppN_def] >> rpt gen_tac >>
  first_x_assum (qspec_then `CL_Expr_app f h` SUBST1_TAC) >>
  simp [CL_Expr_eraseFVarTys_def, CL_Expr_replaceFVars_def]
QED

(* Lean: ConLeche.gk_erase_mkPisOf  Verify_Inductives_GenK53Rename.lean:207 *)
Theorem CL_gk_erase_mkPisOf:
  !(bs:CL_Expr list) (b:CL_Expr).
    CL_Expr_eraseFVarTys (CL_Expr_mkPisOf bs b) =
      CL_Expr_mkPisOf (MAP CL_Expr_eraseFVarTys bs) (CL_Expr_eraseFVarTys b)
Proof
Induct_on `bs` >> simp [CL_Expr_mkPisOf_def] >>
  fs [CL_Expr_eraseFVarTys_def, CL_Expr_replaceFVars_def]
QED

(* Lean: ConLeche.gk_stripPis_eq_mkPisOf  Verify_Inductives_GenK53Rename.lean:215 *)
Theorem CL_gk_stripPis_eq_mkPisOf:
  !(n:num) (e:CL_Expr) (r:CL_Expr) (bs:CL_Expr list).
    CL_Expr_stripPis n e = SOME (bs, r) ==> e = CL_Expr_mkPisOf bs r
Proof
Induct_on `n` >- simp [CL_Expr_stripPis_def, CL_Expr_mkPisOf_def] >>
  Cases_on `e` >> rw [CL_Expr_stripPis_def, OPTION_MAP_EQ_SOME, EXISTS_PROD, CL_Expr_mkPisOf_def]
  >> first_x_assum drule >> simp [CL_Expr_mkPisOf_def]
QED

(* Lean: ConLeche.gk_erase_getAppFn  Verify_Inductives_GenK53Rename.lean:230 *)
Theorem CL_gk_erase_getAppFn:
  !(x:CL_Expr). CL_Expr_getAppFn (CL_Expr_eraseFVarTys x) = CL_Expr_eraseFVarTys (CL_Expr_getAppFn x)
Proof
Induct >> fs [CL_Expr_getAppFn_def, CL_Expr_eraseFVarTys_def,
                CL_Expr_replaceFVars_def, CLT_PreludeTheory.CL_Option_getD_def]
QED

(* Lean: ConLeche.gk_erase_getAppArgs  Verify_Inductives_GenK53Rename.lean:237 *)
Theorem CL_gk_erase_getAppArgs:
  !(x:CL_Expr).
    CL_Expr_getAppArgs (CL_Expr_eraseFVarTys x) = MAP CL_Expr_eraseFVarTys (CL_Expr_getAppArgs x)
Proof
Induct >> fs [CL_Expr_getAppArgs_def, CL_Expr_eraseFVarTys_def,
                CL_Expr_replaceFVars_def, CLT_PreludeTheory.CL_Option_getD_def]
QED

(* Lean: ConLeche.gk_erase_erase  Verify_Inductives_GenK53Rename.lean:246 *)
Theorem CL_gk_erase_erase:
  !(x:CL_Expr). CL_Expr_eraseFVarTys (CL_Expr_eraseFVarTys x) = CL_Expr_eraseFVarTys x
Proof
Induct >> fs [CL_Expr_eraseFVarTys_def, CL_Expr_replaceFVars_def, CLT_PreludeTheory.CL_Option_getD_def]
QED

(* Lean: ConLeche.gk_erase_eq_const  Verify_Inductives_GenK53Rename.lean:250 *)
Theorem CL_gk_erase_eq_const:
  !(x:CL_Expr) (II:CL_Name) (us:CL_Level list).
    CL_Expr_eraseFVarTys x = CL_Expr_const II us ==> x = CL_Expr_const II us
Proof
Cases >> simp [CL_Expr_eraseFVarTys_def, CL_Expr_replaceFVars_def, CLT_PreludeTheory.CL_Option_getD_def]
QED

(* Lean: ConLeche.gk_erasedEqs_iff  Verify_Inductives_GenK53Rename.lean:254 *)
Theorem CL_gk_erasedEqs_iff:
  !(ass:CL_Expr list) (bs:CL_Expr list).
    CL_ErasedEqs ass bs <=> MAP CL_Expr_eraseFVarTys ass = MAP CL_Expr_eraseFVarTys bs
Proof
Induct_on `ass` >> Cases_on `bs` >> simp [CL_ErasedEqs_def, CL_Expr_eraseFVarTys_eq_iff]
QED
