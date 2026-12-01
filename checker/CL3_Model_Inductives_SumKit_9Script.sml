Theory CL3_Model_Inductives_SumKit_9
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Name CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_CoreDefs CLT_SetTheory_Core CLT_Model_Env_EnvModel
  CLT_Kernel_Level CL3_Semantics_Tower_SumTower_1 CL3_Semantics_Tower_SumTower_2 CL3_Semantics_Tower_SumTower_3
  CL3_Semantics_Tower_SumTower_4 CL3_Semantics_Tower_SumTower_5 CL3_Semantics_Tower_SumTower_6
  CL3_Semantics_Tower_SumTower_7 CL3_Semantics_Tower_SumTower_8 CL3_Semantics_Tower_SumTower_9
  CL3_Semantics_Tower_SumTower_10 CL3_Semantics_Tower_SumTower_11 CL3_Semantics_Tower_SumTower_12
  CL3_Semantics_Tower_SumTower_13 CL3_Semantics_Tower_SumTower_14 CL3_Semantics_Tower_SumTower_15
  CL3_Semantics_Tower_SumTower_16 CL3_Semantics_Tower_SumTower_17 CL3_Semantics_Tower_SumTower_18
  CL3_Semantics_Tower_SumTower_19 CL3_Semantics_Tower_SumTower_20 CL3_Semantics_Tower_SumTower_21
  CL3_Semantics_Tower_SumTower_22 CL3_Semantics_Tower_SumTower_23 CL3_Semantics_Tower_SumTower_24
  CL3_Model_Inductives_SumKit_1 CL3_Model_Inductives_SumKit_2 CL3_Model_Inductives_SumKit_3
  CL3_Model_Inductives_SumKit_4 CL3_Model_Inductives_SumKit_5 CL3_Model_Inductives_SumKit_6
  CL3_Model_Inductives_SumKit_7 CL3_Model_Inductives_SumKit_8
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.fssOf  Model_Inductives_SumKit.lean:1103 *)
Definition CL_Model_fssOf_def:
  (CL_Model_fssOf : num -> (CL_Name # (num # (CL_Term_Term list # CL_Term_Term list))) list -> CL_Term_Term list list)
    (nP:num)
    (cds:(CL_Name # (num # (CL_Term_Term list # CL_Term_Term list))) list) =
    MAP (\(cd:CL_Name # (num # (CL_Term_Term list # CL_Term_Term list))). DROP nP (FST (SND (SND cd)))) cds
End

(* Lean: ConLeche.Model.essOf  Model_Inductives_SumKit.lean:1108 *)
Definition CL_Model_essOf_def:
  (CL_Model_essOf : (CL_Name # (num # (CL_Term_Term list # CL_Term_Term list))) list -> CL_Term_Term list list)
    (cds:(CL_Name # (num # (CL_Term_Term list # CL_Term_Term list))) list) =
    MAP (\(cd:CL_Name # (num # (CL_Term_Term list # CL_Term_Term list))). SND (SND (SND cd))) cds
End

(* Lean: ConLeche.Model.fssOf_getElem?  Model_Inductives_SumKit.lean:1112 *)
Theorem CL_Model_fssOf_getElemQ:
  !(nP:num) (cds:(CL_Name # (num # (CL_Term_Term list # CL_Term_Term list))) list) (j:num).
    oEL j (CL_Model_fssOf nP cds) =
      OPTION_MAP
        (\(cd:CL_Name # (num # (CL_Term_Term list # CL_Term_Term list))). DROP nP (FST (SND (SND cd))))
        (oEL j cds)
Proof
  rw [CL_Model_fssOf_def, oEL_THM, EL_MAP]
QED

(* Lean: ConLeche.Model.essOf_getElem?  Model_Inductives_SumKit.lean:1116 *)
Theorem CL_Model_essOf_getElemQ:
  !(cds:(CL_Name # (num # (CL_Term_Term list # CL_Term_Term list))) list) (j:num).
    oEL j (CL_Model_essOf cds) =
      OPTION_MAP (\(cd:CL_Name # (num # (CL_Term_Term list # CL_Term_Term list))). SND (SND (SND cd)))
        (oEL j cds)
Proof
  rw [CL_Model_essOf_def, oEL_THM, EL_MAP]
QED

(* Lean: ConLeche.Model.names_ne_of_nodup  Model_Inductives_SumKit.lean:1125 *)
Theorem CL_Model_names_ne_of_nodup:
  !(ctorList:(CL_ConstantVal # num) list).
    ALL_DISTINCT (MAP (\(x:CL_ConstantVal # num). (FST x).name) ctorList) ==>
    (!(i:num) (j:num) (ctori:CL_ConstantVal # num) (cAj:CL_ConstantVal # num).
       oEL i ctorList = SOME ctori ==>
       oEL j ctorList = SOME cAj ==>
       i <> j ==>
       (FST ctori).name <> (FST cAj).name)
Proof
  rpt strip_tac >> fs [oEL_EQ_EL] >>
  qspecl_then [`MAP (\(x:CL_ConstantVal # num). (FST x).name) ctorList`, `i`, `j`]
    mp_tac ALL_DISTINCT_EL_IMP >> simp [EL_MAP] >> metis_tac []
QED

(* Lean: ConLeche.Model.PendingAt  Model_Inductives_SumKit.lean:1147 *)
Definition CL_Model_PendingAt_def:
  (CL_Model_PendingAt : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Name -> CL_Name list -> num -> num -> CL_Level -> bool -> bool -> (num -> CL_Expr list) -> (num -> (CL_Name -> num) -> CL_Term_Term list) -> (num -> (CL_Name -> num) -> CL_Term_Term list) -> (num -> num option list) -> (CL_ConstantVal # num) list -> num -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (TT:CL_Name)
    (lps:CL_Name list)
    (nP:num)
    (nIdx:num)
    (resSort:CL_Level)
    (isProp:bool)
    (large:bool)
    (idxF:num -> CL_Expr list)
    (dsF:num -> (CL_Name -> num) -> CL_Term_Term list)
    (esF:num -> (CL_Name -> num) -> CL_Term_Term list)
    (srcsF:num -> num option list)
    (ctorList:(CL_ConstantVal # num) list)
    (k:num) <=>
    !(i:num) (ctor:CL_ConstantVal # num).
      k <= i ==>
      oEL i ctorList = SOME ctor ==>
      CL_Env_findQ env (FST ctor).name = NONE /\
      CL_Expr_constsResolve env (FST ctor).type /\
      (!(e:CL_Expr). MEM e (idxF i) ==> CL_Expr_constsResolve env e) /\
      CL_Model_CtorDataI L env m TT lps (FST ctor) nP (SND ctor) nIdx resSort isProp large (idxF i) (dsF i)
        (esF i)
        (srcsF i)
End

(* Lean: ConLeche.Model.ConsedAt  Model_Inductives_SumKit.lean:1158 *)
Definition CL_Model_ConsedAt_def:
  (CL_Model_ConsedAt : 'V CL_SetTheory_ops -> CL_Env -> (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Name -> CL_Name list -> num -> num -> CL_Level -> bool -> bool -> (num -> CL_Expr list) -> (num -> (CL_Name -> num) -> CL_Term_Term list) -> (num -> (CL_Name -> num) -> CL_Term_Term list) -> (num -> num option list) -> (CL_ConstantVal # num) list -> num -> bool)
    (L:'V CL_SetTheory_ops)
    (env:CL_Env)
    (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (TT:CL_Name)
    (lps:CL_Name list)
    (nP:num)
    (nIdx:num)
    (resSort:CL_Level)
    (isProp:bool)
    (large:bool)
    (idxF:num -> CL_Expr list)
    (dsF:num -> (CL_Name -> num) -> CL_Term_Term list)
    (esF:num -> (CL_Name -> num) -> CL_Term_Term list)
    (srcsF:num -> num option list)
    (ctorList:(CL_ConstantVal # num) list)
    (k:num) <=>
    !(i:num) (ctor:CL_ConstantVal # num).
      i < k ==>
      oEL i ctorList = SOME ctor ==>
      CL_Model_CtorFactsAt L env m TT lps nP nIdx resSort isProp large idxF dsF esF srcsF i ctor /\
      (!(e:CL_Expr). MEM e (idxF i) ==> CL_Expr_constsResolve env e) /\
      (!(psi:CL_Name -> num).
         m (FST ctor).name psi =
           CL_Semantics_sumMkAV (CL_Level_eval psi resSort) i (dsF i psi) (DROP nP (dsF i psi))
             (CL_Semantics_uChains (CL_Model_fssOf nP (CL_Model_ctorDataList dsF esF psi ctorList 0))))
End
