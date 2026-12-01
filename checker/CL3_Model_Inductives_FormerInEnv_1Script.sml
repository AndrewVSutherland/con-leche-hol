Theory CL3_Model_Inductives_FormerInEnv_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT3_Kernel_CoreDefs CLT_Semantics_Interp CLT3_Kernel_Inductives_BlockTail CLT_Kernel_ExprOps
  CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_SetTheory_Core CLT_Model_Env_EnvModel CLT_Kernel_Level
  CLT_Model_Currency CLT_Verify_Denote CLT_Semantics_WellDenoted CLT_Kernel_Expr CLT_Semantics_Tower_TowerKit
  CLT_SetTheory_Derive_TypeU CL3_Verify_EnvWF_1 CL3_Verify_EnvWF_2 CL3_Verify_EnvWF_3
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_StructFrameKit_1
  CL3_Model_Inductives_StructFrameKit_2 CL3_Model_Inductives_StructFrameKit_3
  CL3_Model_Inductives_StructFrameKit_4 CL3_Model_Inductives_StructFrameKit_5
  CL3_Model_Inductives_StructFrameKit_6 CL3_Model_Inductives_StructFrameKit_7
  CL3_Model_Inductives_StructFrameKit_8 CL3_Model_Inductives_StructFrameKit_9
  CL3_Model_Inductives_StructFrameKit_10 CL3_Verify_Denote_ConstsBound_1 CL3_Verify_Denote_ConstsBound_2
  CL3_Model_Install_1 CL3_Model_Install_2 CL3_Model_Install_3 CL3_Model_Install_4 CL3_Model_Install_5
  CL3_Model_Install_6 CL3_Verify_Denote_Install_1 CL3_Verify_Denote_Install_2
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.FormerDeclared  Model_Inductives_FormerInEnv.lean:27 *)
Definition CL_Model_FormerDeclared_def:
  CL_Model_FormerDeclared (L:'V CL_SetTheory_ops) (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (cvS:CL_ConstantVal)
    (cvTa:CL_ConstantVal) <=>
    cvS.name = cvTa.name /\
    cvS.levelParams = cvTa.levelParams /\
    ~CL_Expr_hasFvar cvS.type /\
    CL_Expr_allLevelParamsDefined cvS.levelParams cvS.type /\
    CL_Expr_looseBVarsBounded 0 cvS.type /\
    CL_Expr_constsResolve env cvS.type /\
    CL_LitShapeAt cvS /\
    (!(psi:CL_Name -> num).
       ?(Ts:CL_Term_Term) (Tr:CL_Term_Term).
         CL_Verify_denote m env psi 0 cvS.type = SOME Ts /\
         CL_Verify_denote m env psi 0 cvTa.type = SOME Tr /\
         (!(rho:num -> 'V).
            CL_Semantics_interp L rho Ts = CL_Semantics_interp L rho Tr /\ CL_Model_WellDenotedTy L rho Ts)) /\
    ~CL_Expr_hasFvar cvTa.type /\
    CL_Expr_allLevelParamsDefined cvTa.levelParams cvTa.type /\
    CL_Expr_looseBVarsBounded 0 cvTa.type /\
    CL_Expr_constsResolve env cvTa.type /\
    (CL_formerDefHeaded cvS /\ ~MEM cvS.name CL_declinedAtDefinition \/ cvS = cvTa)
End

(* Lean: ConLeche.Model.FormerDeclared.refl  Model_Inductives_FormerInEnv.lean:50 *)
Theorem CL_Model_FormerDeclared_refl:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(cv:CL_ConstantVal) (nP:num) (resSort:CL_Level) (pps:(CL_Name -> num) -> CL_Term_Term list).
          CL_Model_FormerData L env m cv nP resSort pps ==>
          ~CL_Expr_hasFvar cv.type ==>
          CL_Expr_allLevelParamsDefined cv.levelParams cv.type ==>
          CL_Expr_looseBVarsBounded 0 cv.type ==>
          CL_Expr_constsResolve env cv.type ==>
          CL_LitShapeAt cv ==>
          CL_Model_FormerDeclared L env m cv cv))
Proof
  rpt strip_tac >> fs [CL_Model_FormerData_def] >>
  simp [CL_Model_FormerDeclared_def, CL_Model_WellDenotedTy_def,
        CL_Semantics_IsTy_mkPisAV_sort]
QED

Theorem formerDeclared_transport[local]:
  CL_Model_FormerDeclared L env m cvS cvTa /\
  (!e. CL_Expr_constsResolve env e ==> CL_Expr_constsResolve env' e) /\
  (!e psi tm. CL_Expr_constsResolve env e /\
      CL_Verify_denote m env psi 0 e = SOME tm ==>
      CL_Verify_denote m' env' psi 0 e = SOME tm) ==>
  CL_Model_FormerDeclared L env' m' cvS cvTa
Proof
  rpt strip_tac >> fs [CL_Model_FormerDeclared_def] >>
  rpt conj_tac >> TRY (first_x_assum irule >> simp [] >> NO_TAC) >> gen_tac >>
  qpat_x_assum `!p. ?Ts Tr. _` (qspec_then `psi` strip_assume_tac) >>
  qexistsl_tac [`Ts`, `Tr`] >> metis_tac []
QED

(* Lean: ConLeche.Model.FormerDeclared.cross  Model_Inductives_FormerInEnv.lean:60 *)
Theorem CL_Model_FormerDeclared_cross:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(cvS:CL_ConstantVal) (cvTa:CL_ConstantVal).
          CL_Model_FormerDeclared L env m cvS cvTa ==>
          (!(c0:CL_ConstantInfo).
             CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
             (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
                CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 ==>
                (!(A:(CL_Name -> num) -> CL_Term_Term).
                   m2 = CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A ==>
                   CL_Model_FormerDeclared L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2
                     cvS
                     cvTa)))))
Proof
  rpt strip_tac >> irule formerDeclared_transport >>
  qexistsl_tac [`env`, `m`] >>
  metis_tac [CL_Expr_constsResolve_mono, CL_Model_denote_cons_mono,
             CL_Verify_constsBound_of_constsResolve]
QED

(* Lean: ConLeche.Model.FormerDeclared.pushTable  Model_Inductives_FormerInEnv.lean:74 *)
Theorem CL_Model_FormerDeclared_pushTable:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(cvS:CL_ConstantVal) (cvTa:CL_ConstantVal).
          CL_Model_FormerDeclared L env m cvS cvTa ==>
          (!(t:CL_ProjTable).
             CL_Env_findTableQ env t.structName = NONE ==>
             (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
                CL_Model_EnvModel L <| consts := env.consts ; tables := (t :: env.tables) |> m2 ==>
                m2 = m ==>
                CL_Model_FormerDeclared L <| consts := env.consts ; tables := (t :: env.tables) |> m2 cvS
                  cvTa))))
Proof
  rpt strip_tac >> irule formerDeclared_transport >>
  qexistsl_tac [`env`, `m`] >>
  metis_tac [CL_Expr_constsResolve_of_find, CL_Env_findQ_pushTable,
             CL_Model_denote_pushTable_mono, CL_Verify_constsBound_of_constsResolve]
QED

(* Lean: ConLeche.Model.FormerInEnv  Model_Inductives_FormerInEnv.lean:89 *)
Definition CL_Model_FormerInEnv_def:
  (CL_Model_FormerInEnv : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_ConstantVal -> CL_IndCaps -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (cvTa:CL_ConstantVal)
    (caps:CL_IndCaps) <=>
    ?(cvS:CL_ConstantVal).
      CL_Env_findQ env cvTa.name = SOME (CL_ConstantInfo_indInfo cvS caps) /\
      CL_Model_FormerDeclared L env m cvS cvTa
End

(* Lean: ConLeche.Model.FormerInEnv.cross  Model_Inductives_FormerInEnv.lean:94 *)
Theorem CL_Model_FormerInEnv_cross:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(cvTa:CL_ConstantVal) (caps:CL_IndCaps).
          CL_Model_FormerInEnv L env m cvTa caps ==>
          (!(c0:CL_ConstantInfo).
             CL_Env_findQ env (CL_ConstantInfo_name c0) = NONE ==>
             (!(m2:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
                CL_Model_EnvModel L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 ==>
                (!(A:(CL_Name -> num) -> CL_Term_Term).
                   m2 = CL_Verify_acvalWith m (CL_ConstantInfo_name c0) A ==>
                   CL_Model_FormerInEnv L <| consts := (c0 :: env.consts) ; tables := env.tables |> m2 cvTa
                     caps)))))
Proof
  rpt strip_tac >> fs [CL_Model_FormerInEnv_def] >>
  qexists_tac `cvS` >> conj_tac
  >- metis_tac [CL_Env_findQ_cons_of_fresh]
  >> metis_tac [CL_Model_FormerDeclared_cross]
QED

(* Lean: ConLeche.Model.FormerInEnv.of_ext  Model_Inductives_FormerInEnv.lean:103 *)
Theorem CL_Model_FormerInEnv_of_ext:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envC:CL_Env) (envR:CL_Env) (mC:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envC mC ==>
       (!(mR:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
          CL_Model_EnvModel L envR mR ==>
          (!(cvTa:CL_ConstantVal) (caps:CL_IndCaps).
             CL_Model_FormerInEnv L envC mC cvTa caps ==>
             (!(n:CL_Name) (c:CL_ConstantInfo).
                CL_Env_findQ envC n = SOME c ==> CL_Env_findQ envR n = SOME c) ==>
             (!(psi:CL_Name -> num) (dd:num) (e:CL_Expr).
                CL_Verify_ConstsBound envC e ==>
                CL_Verify_denote mR envR psi dd e = CL_Verify_denote mC envC psi dd e) ==>
             CL_Model_FormerInEnv L envR mR cvTa caps)))
Proof
  rpt strip_tac >> fs [CL_Model_FormerInEnv_def] >>
  qexists_tac `cvS` >> conj_tac >- metis_tac [] >>
  irule formerDeclared_transport >> qexistsl_tac [`envC`, `mC`] >>
  metis_tac [CL_Expr_constsResolve_of_find, IS_SOME_EXISTS,
             CL_Verify_constsBound_of_constsResolve]
QED

(* Lean: ConLeche.Model.formerInEnv_of  Model_Inductives_FormerInEnv.lean:124 *)
Theorem CL_Model_formerInEnv_of:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(envI:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L envI m ==>
       (!(dcl:CL_ConstantVal list) (formers:CL_ConstantVal list) (caps:num -> CL_IndCaps) (L1:num -> CL_ConstantVal -> bool).
          LENGTH dcl = LENGTH formers ==>
          (!(j:num) (cvS:CL_ConstantVal) (cvTa:CL_ConstantVal).
             oEL j dcl = SOME cvS ==>
             oEL j formers = SOME cvTa ==>
             CL_Model_FormerDeclared L envI m cvS cvTa) ==>
          (!(j:num) (cvS:CL_ConstantVal) (cvTa:CL_ConstantVal).
             oEL j dcl = SOME cvS ==>
             oEL j formers = SOME cvTa ==>
             CL_Env_findQ envI cvTa.name = SOME (CL_ConstantInfo_indInfo cvS (caps j)) /\ L1 j cvTa) ==>
          (!(j:num) (cvTa:CL_ConstantVal).
             oEL j formers = SOME cvTa ==> CL_Model_FormerInEnv L envI m cvTa (caps j) /\ L1 j cvTa)))
Proof
  rpt strip_tac >>
  `j < LENGTH dcl` by fs [oEL_EQ_EL] >>
  `oEL j dcl = SOME (EL j dcl)` by simp [oEL_EQ_EL] >>
  metis_tac [CL_Model_FormerInEnv_def]
QED

(* Lean: ConLeche.Model.formers_closed  Model_Inductives_FormerInEnv.lean:138 *)
Theorem CL_Model_formers_closed:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(formers:CL_ConstantVal list) (caps:num -> CL_IndCaps) (X:num -> CL_ConstantVal -> bool).
          (!(c:num) (cvTb:CL_ConstantVal).
             oEL c formers = SOME cvTb ==> CL_Model_FormerInEnv L env m cvTb (caps c) /\ X c cvTb) ==>
          (!(cv:CL_ConstantVal). MEM cv formers ==> ~CL_Expr_hasFvar cv.type)))
Proof
  rpt strip_tac >>
  `?j. oEL j formers = SOME cv` by metis_tac [MEM_EL, oEL_EQ_EL] >>
  metis_tac [CL_Model_FormerInEnv_def, CL_Model_FormerDeclared_def]
QED
