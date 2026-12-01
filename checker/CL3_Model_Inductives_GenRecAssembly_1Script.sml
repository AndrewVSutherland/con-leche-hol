Theory CL3_Model_Inductives_GenRecAssembly_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Inductives_ClassRead
  CLT3_Kernel_Inductives_GenRec CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
  CLT_Kernel_Name CLT_Semantics_Interp CLT_SetTheory_Core CLT_Term_Syntax CLT_Verify_Denote
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_RecCheck CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3TeleS CL_T3Triple CL3_Kernel_Inductives_GenRec_1 CL3_Kernel_Inductives_RecCheck_1
  CL3_Model_Inductives_BlockRecData_1 CL3_Model_Inductives_BlockRecData_3 CL3_Model_Inductives_BlockRecData_4
  CL3_Model_Inductives_BlockRecData_5 CL3_Model_Inductives_BlockRecData_7 CL3_Model_Inductives_BlockRecData_8
  CL3_Model_Inductives_BlockRecData_9 CL3_Model_Inductives_BlockRecData_10 CL3_Model_Inductives_BlockRecData_11
  CL3_Model_Inductives_BlockRecData_13 CL3_Model_Inductives_BlockRecData_15
  CL3_Model_Inductives_BlockRecData_16 CL3_Model_Inductives_ClassGenStep_1 CL3_Model_Inductives_ClassRecKit_2
  CL3_Model_Inductives_ClassRecKit_3 CL3_Model_Inductives_ClassRecKit_4 CL3_Model_Inductives_ClassRecKit_5
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_SetModel_UnionRec_1
  CL3_Verify_Inductives_ClassGenMinorSyn_1 CL3_Model_Env_BlockLfp_1 CL3_Model_Env_BlockLfp_2
  CL3_Model_Env_BlockLfp_3 CL3_Model_Env_BlockLfp_4 CL3_Model_Env_BlockLfp_5 CL3_Model_Env_BlockLfp_6
  CL3_Model_Env_BlockLfp_7 CL3_Model_Env_BlockLfp_8 CL3_Model_Inductives_BlockRep_1
  CL3_Model_Inductives_BlockRep_2 CL3_Model_Inductives_BlockRep_3 CL3_Model_Inductives_BlockRep_4
  CL3_Model_Inductives_BlockRep_5 CL3_Model_Inductives_TargetClassRows_1 CL3_Model_Inductives_TargetClasses_1
  CL3_Model_Inductives_TargetClasses_2 CL3_Model_Inductives_TargetClasses_3
  CL3_Model_Inductives_TargetClasses_5 CL3_Model_Inductives_TargetClasses_6
  CL3_Model_Inductives_TargetClasses_7
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.genClsOf  Model_Inductives_GenRecAssembly.lean:43 *)
Definition CL_Model_genClsOf_def:
  (CL_Model_genClsOf : CL_ClassRead -> num -> num) (rd:CL_ClassRead) (c:num) = CL_List_getD rd.recCls c 0
End

(* Lean: ConLeche.Model.genCtorAt  Model_Inductives_GenRecAssembly.lean:46 *)
Definition CL_Model_genCtorAt_def:
  (CL_Model_genCtorAt : CL_ClassGen -> CL_ClassRead -> num -> num -> CL_ClassCtor) (g:CL_ClassGen)
    (rd:CL_ClassRead)
    (c:num)
    (j:num) =
    CL_List_getD (CL_List_getD g.ctors (CL_Model_genClsOf rd c) []) j CL_instInhabitedClassCtor
End

(* Lean: ConLeche.Model.genMinorSlot  Model_Inductives_GenRecAssembly.lean:50 *)
Definition CL_Model_genMinorSlot_def:
  (CL_Model_genMinorSlot : CL_ClassGen -> CL_ClassRead -> num -> num -> num) (g:CL_ClassGen)
    (rd:CL_ClassRead)
    (c:num)
    (j:num) =
    CL_Option_getD
      (FIND
         (\(s:num).
            case CL_List_getD g.slots s CL_instInhabitedClassSlot of
              CL_ClassSlot_minor c' CC _ =>
                  c' = CL_Model_genClsOf rd c /\ CC = (CL_Model_genCtorAt g rd c j).cv.name
            | _ => F)
         (COUNT_LIST (LENGTH g.slots)))
      0
End

(* Lean: ConLeche.Model.genRecIdx  Model_Inductives_GenRecAssembly.lean:57 *)
Definition CL_Model_genRecIdx_def:
  (CL_Model_genRecIdx : CL_ClassRead -> num -> num) (rd:CL_ClassRead) (t:num) =
    CL_Option_getD (FIND (\(r:num). CL_List_getD rd.recCls r 0 = t) (COUNT_LIST (LENGTH rd.recCls))) 0
End

(* Lean: ConLeche.Model.genIhdAV  Model_Inductives_GenRecAssembly.lean:62 *)
Definition CL_Model_genIhdAV_def:
  (CL_Model_genIhdAV : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> CL_ClassGen -> CL_ClassRead -> (CL_Name -> num) -> num -> num -> (num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))) list)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (env:CL_Env)
    (g:CL_ClassGen)
    (rd:CL_ClassRead)
    (psi:CL_Name -> num)
    (c:num)
    (j:num) =
    let x = CL_Model_genCtorAt g rd c j in
    let rP = LENGTH g.pre in
    let D = rP + x.nF in
    let fvs = CL_Option_getD
            (OPTION_MAP (\(x1:CL_Expr list # CL_Expr). FST x1) (CL_openPisAtFvars x.nF x.tyD rP))
            [] in
    let ws = CL_Option_getD (CL_targetPiDomsWith fvs x.tyN) [] in
    MAP
      (\(q:num # (num # num)).
         let ((xs:CL_Expr list), (idx:CL_Expr list)) = CL_Option_getD
                 (CL_ClassGen_ihParts g (FST (SND q)) (SND (SND q))
                    (CL_List_getD ws (FST q) CL_instInhabitedExpr)
                    D)
                 ([], []) in
         (CL_Model_genRecIdx rd (FST (SND q)),
          (CL_Model_readOpenedDoms acval env psi D xs,
           (MAP
              (\(e:CL_Expr).
                 CL_Option_getD (CL_Verify_denote acval env psi (D + LENGTH xs) e) CL_Term_instInhabitedTerm)
              idx,
            CL_Option_getD
              (CL_Verify_denote acval env psi (D + LENGTH xs)
                 (CL_Expr_mkAppN (CL_List_getD fvs (FST q) CL_instInhabitedExpr) xs))
              CL_Term_instInhabitedTerm))))
      (CL_ClassCtor_recs x)
End

(* Lean: ConLeche.Model.genIhsAV  Model_Inductives_GenRecAssembly.lean:83 *)
Definition CL_Model_genIhsAV_def:
  (CL_Model_genIhsAV : (CL_Name -> (CL_Name -> num) -> CL_Term_Term) -> CL_Env -> num -> CL_ClassGen -> CL_ClassRead -> (CL_Name -> num) -> num -> num -> CL_Term_Term list)
    (acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term)
    (env:CL_Env)
    (KK:num)
    (g:CL_ClassGen)
    (rd:CL_ClassRead)
    (psi:CL_Name -> num)
    (c:num)
    (j:num) =
    MAP (CL_Model_genIhAV KK (LENGTH g.pre) (LENGTH g.pre + (CL_Model_genCtorAt g rd c j).nF))
      (CL_Model_genIhdAV acval env g rd psi c j)
End

(* Lean: ConLeche.Model.genRbAV  Model_Inductives_GenRecAssembly.lean:91 *)
Definition CL_Model_genRbAV_def:
  (CL_Model_genRbAV : CL_ClassGen -> CL_ClassRead -> num -> num -> CL_Term_Term) (g:CL_ClassGen)
    (rd:CL_ClassRead)
    (c:num)
    (j:num) =
    CL_Model_genRb0 (LENGTH g.pre) (g.nP + CL_Model_genMinorSlot g rd c j) (CL_Model_genCtorAt g rd c j).nF
      (LENGTH (CL_ClassCtor_recs (CL_Model_genCtorAt g rd c j)))
End

(* Lean: ConLeche.Model.genCallT  Model_Inductives_GenRecAssembly.lean:97 *)
Definition CL_Model_genCallT_def:
  (CL_Model_genCallT : 'V CL_SetTheory_ops -> (num -> 'V list -> 'V) -> (num -> 'V) -> (num -> num -> (num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))) list) -> 'V list -> num -> num -> 'V list -> 'V -> bool)
    (L:'V CL_SetTheory_ops)
    (tup:num -> 'V list -> 'V)
    (rho:num -> 'V)
    (ihd:num -> num -> (num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))) list)
    (xs:'V list)
    (c:num)
    (j:num)
    (fs:'V list)
    (v:'V) <=>
    ?(q:num # (CL_Term_Term list # (CL_Term_Term list # CL_Term_Term))).
      MEM q (ihd c j) /\
      (?(bs:'V list).
         CL_Semantics_SpineFit L (CL_Semantics_consList (xs ++ fs) rho) (FST (SND q)) bs /\
         v =
           CL_SetTheory_tagged L (FST q)
             (tup (FST q)
                (MAP
                   (CL_Semantics_interp L (CL_Semantics_consList bs (CL_Semantics_consList (xs ++ fs) rho)))
                   (FST (SND (SND q)))))
             (CL_Semantics_interp L (CL_Semantics_consList bs (CL_Semantics_consList (xs ++ fs) rho))
                (SND (SND (SND q)))))
End
