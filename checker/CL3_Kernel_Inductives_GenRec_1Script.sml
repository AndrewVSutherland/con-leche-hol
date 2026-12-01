Theory CL3_Kernel_Inductives_GenRec_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_StateC CLT3_Kernel_CheckerBase
  CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_ExprOps CLT3_Kernel_FEnv CLT3_Kernel_Inductives_BlockRec
  CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_FieldTele
  CLT3_Kernel_Inductives_GenRec CLT3_Kernel_Inductives_Positivity CLT3_Kernel_Inductives_RecCheck
  CLT3_Kernel_Inductives_StructParts CLT3_Kernel_Level CLT3_Kernel_Name CLT_Kernel_CoreDefs CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name CL_T3TeleS CL_T3FEnvOk
  CL_T3InstancesPairM CL_T3PairM CL_T3Triple CL_Kernel_ExprOps_1 CL3_Kernel_CheckerBase_1
  CL3_Kernel_DeclCheck_1 CL3_Kernel_Inductives_ClassRead_1 CL3_Kernel_Inductives_Positivity_1
  CL3_Kernel_Inductives_RecCheck_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.instInhabitedClassCtor  Kernel_Inductives_GenRec.lean:84 *)
Definition CL_instInhabitedClassCtor_def:
  (CL_instInhabitedClassCtor : CL_ClassCtor) =
    (<| cv := CL_instInhabitedConstantVal ; nF := 0 ; kinds := [] ; tyD := CL_instInhabitedExpr ; tyN := CL_instInhabitedExpr |> : CL_ClassCtor)
End

(* Lean: ConLeche.closeLams  Kernel_Inductives_GenRec.lean:86 *)
Definition CL_closeLams_def:
  (CL_closeLams : CL_Expr list -> num -> CL_Expr -> CL_Expr) [] _ (body:CL_Expr) = body /\
  (CL_closeLams : CL_Expr list -> num -> CL_Expr -> CL_Expr) ((dom:CL_Expr) :: (bs:CL_Expr list)) (i:num)
    (body:CL_Expr) =
    CL_Expr_lam dom (CL_Expr_abstract1 (CL_closeLams bs (i + 1) body) i 0)
End

(* Lean: ConLeche.ClassGen.major  Kernel_Inductives_GenRec.lean:119 *)
Definition CL_ClassGen_major_def:
  (CL_ClassGen_major : CL_ClassGen -> num -> num -> (CL_Expr list # CL_Expr) option) (g:CL_ClassGen) (c:num)
    (d:num) =
    let ci = CL_List_getD g.cls c CL_instInhabitedTargetMajor in
    case CL_instPisWith ci.ds (CL_List_getD g.formerTys c CL_instInhabitedExpr) of
      NONE => NONE
    | SOME ty =>
          (case CL_openPisAtFvars ci.nIdx ty d of
             NONE => NONE
           | SOME xx =>
                 (let ((ifs:CL_Expr list), _) = xx in
                  SOME (ifs, CL_Expr_mkAppN (CL_Expr_const ci.ind ci.lvls) (ci.ds ++ ifs))))
End

(* Lean: ConLeche.ClassGen.motiveTy  Kernel_Inductives_GenRec.lean:126 *)
Definition CL_ClassGen_motiveTy_def:
  (CL_ClassGen_motiveTy : CL_ClassGen -> num -> num -> CL_Expr option) (g:CL_ClassGen) (c:num) (d:num) =
    case CL_ClassGen_major g c d of
      NONE => NONE
    | SOME xx =>
          (let ((ifs:CL_Expr list), (maj:CL_Expr)) = xx in
           SOME (CL_closeTelescope (MAP CL_classBinder ifs) d (CL_Expr_forallE maj (CL_Expr_sort g.elim))))
End

(* Lean: ConLeche.ClassGen.ihParts  Kernel_Inductives_GenRec.lean:131 *)
Definition CL_ClassGen_ihParts_def:
  (CL_ClassGen_ihParts : CL_ClassGen -> num -> num -> CL_Expr -> num -> (CL_Expr list # CL_Expr list) option)
    (g:CL_ClassGen)
    (t:num)
    (tele:num)
    (w:CL_Expr)
    (d:num) =
    case CL_openPisAtFvars tele w d of
      NONE => NONE
    | SOME xx =>
          (let ((xs:CL_Expr list), (leaf:CL_Expr)) = xx in
           SOME (xs, DROP (CL_List_getD g.cls t CL_instInhabitedTargetMajor).nPc (CL_Expr_getAppArgs leaf)))
End

(* Lean: ConLeche.ClassGen.minorTy  Kernel_Inductives_GenRec.lean:139 *)
Definition CL_ClassGen_minorTy_def:
  (CL_ClassGen_minorTy : CL_ClassGen -> num -> CL_ClassCtor -> num -> CL_Expr option) (g:CL_ClassGen)
    (c:num)
    (x:CL_ClassCtor)
    (d:num) =
    let ci = CL_List_getD g.cls c CL_instInhabitedTargetMajor in
    case CL_openPisAtFvars x.nF x.tyD d of
      NONE => NONE
    | SOME xx =>
          (let ((fvs:CL_Expr list), (res:CL_Expr)) = xx in
           case CL_targetPiDomsWith fvs x.tyN of
             NONE => NONE
           | SOME ws =>
                 (let recs = CL_List_filterMap
                          (\(i:num).
                             case CL_List_getD x.kinds i CL_ClassField_ordinary of
                               CL_ClassField_recursive t tele => SOME (i, (t, tele))
                             | CL_ClassField_ordinary => NONE)
                          (COUNT_LIST x.nF) in
                  case CL_List_mapM_opt (\(l:num). let ((i:num), ((t:num), (tele:num))) = CL_List_getD recs l (0, (0, 0)) in let e = d + x.nF + l in case CL_ClassGen_ihParts g t tele (CL_List_getD ws i CL_instInhabitedExpr) e of NONE => NONE | SOME xx1 => (let ((xs:CL_Expr list), (idx:CL_Expr list)) = xx1 in SOME (CL_closeTelescope (MAP (CL_ClassGen_binder g) xs) e (CL_Expr_mkAppN (CL_ClassGen_motVar g t) (idx ++ [CL_Expr_mkAppN (CL_List_getD fvs i CL_instInhabitedExpr) xs]))))) (COUNT_LIST (LENGTH recs)) of
                    NONE => NONE
                  | SOME ihs =>
                        (let concl = CL_Expr_mkAppN (CL_ClassGen_motVar g c)
                                 (DROP ci.nPc (CL_Expr_getAppArgs res) ++
                                    [CL_Expr_mkAppN (CL_Expr_const x.cv.name ci.lvls) (ci.ds ++ fvs)]) in
                         SOME (CL_closeTelescope (MAP (CL_ClassGen_binder g) fvs ++ ihs) d concl))))
End

(* Lean: ConLeche.ClassGen.prefixBinders  Kernel_Inductives_GenRec.lean:161 *)
Definition CL_ClassGen_prefixBinders_def:
  (CL_ClassGen_prefixBinders : CL_ClassGen -> CL_Expr list option) (g:CL_ClassGen) =
    case CL_List_mapM_opt (\(s:num). let d = g.nP + s in case CL_List_getD g.slots s CL_instInhabitedClassSlot of CL_ClassSlot_motive _ => (let c = LENGTH (FILTER (\(s':num). case CL_List_getD g.slots s' CL_instInhabitedClassSlot of CL_ClassSlot_motive _ => T | _ => F) (COUNT_LIST s)) in CL_ClassGen_motiveTy g c d) | CL_ClassSlot_minor c CC _ => (case FIND (\(x:CL_ClassCtor). x.cv.name = CC) (CL_List_getD g.ctors c []) of NONE => NONE | SOME x => CL_ClassGen_minorTy g c x d)) (COUNT_LIST (LENGTH g.slots)) of
      NONE => NONE
    | SOME slotBs => SOME (MAP (CL_ClassGen_binder g) g.params ++ slotBs)
End

(* Lean: ConLeche.classGenRecTy  Kernel_Inductives_GenRec.lean:176 *)
Definition CL_classGenRecTy_def:
  (CL_classGenRecTy : CL_ClassGen -> num -> CL_Expr option) (g:CL_ClassGen) (c:num) =
    let pre = g.pre in
    let rP = LENGTH pre in
    case CL_ClassGen_major g c rP of
      NONE => NONE
    | SOME xx =>
          (let ((ifs:CL_Expr list), (maj:CL_Expr)) = xx in
           let t = CL_Expr_fvar (rP + LENGTH ifs) maj in
           SOME
             (CL_closeTelescope (pre ++ MAP (CL_ClassGen_binder g) ifs ++ [maj]) 0
                (CL_Expr_mkAppN (CL_ClassGen_motVar g c) (ifs ++ [t]))))
End

(* Lean: ConLeche.classGenRule  Kernel_Inductives_GenRec.lean:185 *)
Definition CL_classGenRule_def:
  (CL_classGenRule : CL_ClassGen -> (num -> CL_Name option) -> CL_Level list -> num -> CL_ClassCtor -> CL_Expr option)
    (g:CL_ClassGen)
    (recOf:num -> CL_Name option)
    (rlvls:CL_Level list)
    (c:num)
    (x:CL_ClassCtor) =
    let pre = g.pre in
    let rP = LENGTH pre in
    case FIND (\(x1:num # CL_ClassSlot). let (_, (sl:CL_ClassSlot)) = x1 in case sl of CL_ClassSlot_minor c' CC _ => c' = c /\ CC = x.cv.name | _ => F) (ZIP (COUNT_LIST (LENGTH g.slots), g.slots)) of
      NONE => NONE
    | SOME xx =>
          (let ((s:num), _) = xx in
           case CL_openPisAtFvars x.nF x.tyD rP of
             NONE => NONE
           | SOME xx1 =>
                 (let ((fvs:CL_Expr list), _) = xx1 in
                  case CL_targetPiDomsWith fvs x.tyN of
                    NONE => NONE
                  | SOME ws =>
                        (let pvars = MAP
                                 (\(i:num).
                                    if i < g.nP then
                                      CL_List_getD g.params i CL_instInhabitedExpr
                                    else
                                      CL_ClassGen_slotVar g (i - g.nP))
                                 (COUNT_LIST rP) in
                         case CL_List_filterMapM_opt (\(i:num). case CL_List_getD x.kinds i CL_ClassField_ordinary of CL_ClassField_ordinary => SOME NONE | CL_ClassField_recursive t tele => (let f = CL_List_getD fvs i CL_instInhabitedExpr in case CL_ClassGen_ihParts g t tele (CL_List_getD ws i CL_instInhabitedExpr) (rP + x.nF) of NONE => NONE | SOME xx2 => (let ((xs:CL_Expr list), (idx:CL_Expr list)) = xx2 in case recOf t of NONE => NONE | SOME r => SOME (SOME (CL_closeLams (MAP (CL_ClassGen_binder g) xs) (rP + x.nF) (CL_Expr_mkAppN (CL_Expr_const r rlvls) (pvars ++ idx ++ [CL_Expr_mkAppN f xs]))))))) (COUNT_LIST x.nF) of
                           NONE => NONE
                         | SOME ihs =>
                               SOME
                                 (CL_closeLams (pre ++ MAP (CL_ClassGen_binder g) fvs) 0
                                    (CL_Expr_mkAppN (CL_ClassGen_slotVar g s) (fvs ++ ihs))))))
End

(* Lean: ConLeche.classFieldsOf  Kernel_Inductives_GenRec.lean:230 *)
Definition CL_classFieldsOf_CheckM_def:
  (CL_classFieldsOf_CheckM : CL_BlockShape -> CL_Name -> (num # num) list -> num -> CL_Expr list -> (CL_CheckError, CL_ClassField list) CL_Except)
    (p:CL_BlockShape)
    (ctor:CL_Name)
    (ihs:(num # num) list)
    _
    [] =
    CL_Except_ok [] /\
  (CL_classFieldsOf_CheckM : CL_BlockShape -> CL_Name -> (num # num) list -> num -> CL_Expr list -> (CL_CheckError, CL_ClassField list) CL_Except)
    (p:CL_BlockShape)
    (ctor:CL_Name)
    (ihs:(num # num) list)
    (i:num)
    ((f:CL_Expr) :: (fs:CL_Expr list)) =
    (let w = CL_Expr_fvarTypeD f in
     let xdo_jp = (\(k':CL_ClassField).
              CL_Except_bind (CL_classFieldsOf_CheckM p ctor ihs (i + 1) fs) (\(ks':CL_ClassField list).
              CL_Except_ok (k' :: ks'))) in
     case (CL_Expr_nestOcc (CL_BlockShape_memberNames p) 0 0 w, FILTER (\(x:num # num). FST x = i) ihs) of
       (F, []) => CL_Except_bind (CL_Except_ok CL_ClassField_ordinary) (\(k':CL_ClassField). xdo_jp k')
     | (T, [(_, (t:num))]) =>
           CL_Except_bind (CL_Except_ok (CL_ClassField_recursive t (LENGTH (FST (CL_Expr_piBinders w))))) (\(k':CL_ClassField).
           xdo_jp k')
     | (_, _) =>
           CL_Except_bind (CL_Except_error
                (CL_CheckError_invalid
                   (I (CL_Str "generated recursor: the inductive hypotheses of ") ++ CL_Name_render ctor ++
                      I
                        (CL_Str "'s minor premise are not its recursive fields (official: invalid recursor)")))) (\(k':CL_ClassField).
           xdo_jp k'))
End

Definition CL_classFieldsOf_CheckCM_def:
  (CL_classFieldsOf_CheckCM : CL_BlockShape -> CL_Name -> (num # num) list -> num -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, CL_ClassField list # CL_Cached_CState) CL_Except)
    (p:CL_BlockShape)
    (ctor:CL_Name)
    (ihs:(num # num) list)
    _
    [] =
    CL_StateT_pure [] /\
  (CL_classFieldsOf_CheckCM : CL_BlockShape -> CL_Name -> (num # num) list -> num -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, CL_ClassField list # CL_Cached_CState) CL_Except)
    (p:CL_BlockShape)
    (ctor:CL_Name)
    (ihs:(num # num) list)
    (i:num)
    ((f:CL_Expr) :: (fs:CL_Expr list)) =
    (let w = CL_Expr_fvarTypeD f in
     let xdo_jp = (\(k':CL_ClassField).
              CL_StateT_bind (CL_classFieldsOf_CheckCM p ctor ihs (i + 1) fs) (\(ks':CL_ClassField list).
              CL_StateT_pure (k' :: ks'))) in
     case (CL_Expr_nestOcc (CL_BlockShape_memberNames p) 0 0 w, FILTER (\(x:num # num). FST x = i) ihs) of
       (F, []) => CL_StateT_bind (CL_StateT_pure CL_ClassField_ordinary) (\(k':CL_ClassField). xdo_jp k')
     | (T, [(_, (t:num))]) =>
           CL_StateT_bind (CL_StateT_pure (CL_ClassField_recursive t (LENGTH (FST (CL_Expr_piBinders w))))) (\(k':CL_ClassField).
           xdo_jp k')
     | (_, _) =>
           CL_StateT_bind (CL_StateT_throw
                (CL_CheckError_invalid
                   (I (CL_Str "generated recursor: the inductive hypotheses of ") ++ CL_Name_render ctor ++
                      I
                        (CL_Str "'s minor premise are not its recursive fields (official: invalid recursor)")))) (\(k':CL_ClassField).
           xdo_jp k'))
End

Definition CL_classFieldsOf_FueledM_def:
  (CL_classFieldsOf_FueledM : CL_BlockShape -> CL_Name -> (num # num) list -> num -> CL_Expr list -> num -> (CL_CheckError, CL_ClassField list) CL_Except)
    (p:CL_BlockShape)
    (ctor:CL_Name)
    (ihs:(num # num) list)
    _
    [] =
    CL_FueledM_pure [] /\
  (CL_classFieldsOf_FueledM : CL_BlockShape -> CL_Name -> (num # num) list -> num -> CL_Expr list -> num -> (CL_CheckError, CL_ClassField list) CL_Except)
    (p:CL_BlockShape)
    (ctor:CL_Name)
    (ihs:(num # num) list)
    (i:num)
    ((f:CL_Expr) :: (fs:CL_Expr list)) =
    (let w = CL_Expr_fvarTypeD f in
     let xdo_jp = (\(k':CL_ClassField).
              CL_FueledM_bind (CL_classFieldsOf_FueledM p ctor ihs (i + 1) fs)
                (\(ks':CL_ClassField list). CL_FueledM_pure (k' :: ks'))) in
     case (CL_Expr_nestOcc (CL_BlockShape_memberNames p) 0 0 w, FILTER (\(x:num # num). FST x = i) ihs) of
       (F, []) => CL_FueledM_bind (CL_FueledM_pure CL_ClassField_ordinary) (\(k':CL_ClassField). xdo_jp k')
     | (T, [(_, (t:num))]) =>
           CL_FueledM_bind
             (CL_FueledM_pure (CL_ClassField_recursive t (LENGTH (FST (CL_Expr_piBinders w)))))
             (\(k':CL_ClassField). xdo_jp k')
     | (_, _) =>
           CL_FueledM_bind
             (CL_FueledM_throw
                (CL_CheckError_invalid
                   (I (CL_Str "generated recursor: the inductive hypotheses of ") ++ CL_Name_render ctor ++
                      I
                        (CL_Str "'s minor premise are not its recursive fields (official: invalid recursor)"))))
             (\(k':CL_ClassField). xdo_jp k'))
End

(* Lean: ConLeche.classNodesAgree  Kernel_Inductives_GenRec.lean:252 *)
Definition CL_classNodesAgree_CheckM_def:
  (CL_classNodesAgree_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_TargetMajor -> CL_Expr list -> CL_Expr -> CL_Expr list -> num -> CL_Name -> CL_NestCtorNf list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (Mc:CL_TargetMajor)
    (tele:CL_Expr list)
    (leaf:CL_Expr)
    (fvs:CL_Expr list)
    (i:num)
    (ctor:CL_Name)
    [] =
    CL_Except_ok () /\
  (CL_classNodesAgree_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_TargetMajor -> CL_Expr list -> CL_Expr -> CL_Expr list -> num -> CL_Name -> CL_NestCtorNf list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (Mc:CL_TargetMajor)
    (tele:CL_Expr list)
    (leaf:CL_Expr)
    (fvs:CL_Expr list)
    (i:num)
    (ctor:CL_Name)
    ((e:CL_NestCtorNf) :: (es:CL_NestCtorNf list)) =
    (case oEL i (CL_Option_getD (CL_targetPiDomsWith fvs e.ty) []) of
       SOME (f:CL_Expr) =>
           CL_Except_bind (CL_targetK53_CheckM ops env p formerTys Mc tele leaf f) (\(r:bool).
           let xdo_jp = (\(xr:unit). CL_classNodesAgree_CheckM ops env p formerTys Mc tele leaf fvs i ctor es) in
           if r then
             xdo_jp ()
           else
             CL_Except_bind (CL_Except_error
                  (CL_CheckError_invalid
                     (I (CL_Str "generated recursor: field ") ++ CL_Nat_repr i ++ I (CL_Str " of ") ++
                        CL_Name_render ctor ++
                        I
                          (CL_Str
                             " does not land at its inductive hypothesis's class at every node of the positivity check (official: invalid recursor)")))) (\(xr:unit).
             xdo_jp xr))
     | _ =>
           CL_Except_error
             (CL_CheckError_invalid
                (I (CL_Str "generated recursor: a recorded normal form of ") ++ CL_Name_render ctor ++
                   I (CL_Str " is too short"))))
End

Definition CL_classNodesAgree_CheckCM_def:
  (CL_classNodesAgree_CheckCM : CL_CheckerOps -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_TargetMajor -> CL_Expr list -> CL_Expr -> CL_Expr list -> num -> CL_Name -> CL_NestCtorNf list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (Mc:CL_TargetMajor)
    (tele:CL_Expr list)
    (leaf:CL_Expr)
    (fvs:CL_Expr list)
    (i:num)
    (ctor:CL_Name)
    [] =
    CL_StateT_pure () /\
  (CL_classNodesAgree_CheckCM : CL_CheckerOps -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_TargetMajor -> CL_Expr list -> CL_Expr -> CL_Expr list -> num -> CL_Name -> CL_NestCtorNf list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (Mc:CL_TargetMajor)
    (tele:CL_Expr list)
    (leaf:CL_Expr)
    (fvs:CL_Expr list)
    (i:num)
    (ctor:CL_Name)
    ((e:CL_NestCtorNf) :: (es:CL_NestCtorNf list)) =
    (case oEL i (CL_Option_getD (CL_targetPiDomsWith fvs e.ty) []) of
       SOME (f:CL_Expr) =>
           CL_StateT_bind (CL_targetK53_CheckCM ops env p formerTys Mc tele leaf f) (\(r:bool).
           let xdo_jp = (\(xr:unit). CL_classNodesAgree_CheckCM ops env p formerTys Mc tele leaf fvs i ctor es) in
           if r then
             xdo_jp ()
           else
             CL_StateT_bind (CL_StateT_throw
                  (CL_CheckError_invalid
                     (I (CL_Str "generated recursor: field ") ++ CL_Nat_repr i ++ I (CL_Str " of ") ++
                        CL_Name_render ctor ++
                        I
                          (CL_Str
                             " does not land at its inductive hypothesis's class at every node of the positivity check (official: invalid recursor)")))) (\(xr:unit).
             xdo_jp xr))
     | _ =>
           CL_StateT_throw
             (CL_CheckError_invalid
                (I (CL_Str "generated recursor: a recorded normal form of ") ++ CL_Name_render ctor ++
                   I (CL_Str " is too short"))))
End

Definition CL_classNodesAgree_FueledM_def:
  (CL_classNodesAgree_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_TargetMajor -> CL_Expr list -> CL_Expr -> CL_Expr list -> num -> CL_Name -> CL_NestCtorNf list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (Mc:CL_TargetMajor)
    (tele:CL_Expr list)
    (leaf:CL_Expr)
    (fvs:CL_Expr list)
    (i:num)
    (ctor:CL_Name)
    [] =
    CL_FueledM_pure () /\
  (CL_classNodesAgree_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_TargetMajor -> CL_Expr list -> CL_Expr -> CL_Expr list -> num -> CL_Name -> CL_NestCtorNf list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (Mc:CL_TargetMajor)
    (tele:CL_Expr list)
    (leaf:CL_Expr)
    (fvs:CL_Expr list)
    (i:num)
    (ctor:CL_Name)
    ((e:CL_NestCtorNf) :: (es:CL_NestCtorNf list)) =
    (case oEL i (CL_Option_getD (CL_targetPiDomsWith fvs e.ty) []) of
       SOME (f:CL_Expr) =>
           CL_FueledM_bind (CL_targetK53_FueledM ops env p formerTys Mc tele leaf f)
             (\(r:bool).
                let xdo_jp = (\(xr:unit).
                         CL_classNodesAgree_FueledM ops env p formerTys Mc tele leaf fvs i ctor es) in
                if r then
                  xdo_jp ()
                else
                  CL_FueledM_bind
                    (CL_FueledM_throw
                       (CL_CheckError_invalid
                          (I (CL_Str "generated recursor: field ") ++ CL_Nat_repr i ++ I (CL_Str " of ") ++
                             CL_Name_render ctor ++
                             I
                               (CL_Str
                                  " does not land at its inductive hypothesis's class at every node of the positivity check (official: invalid recursor)"))))
                    (\(xr:unit). xdo_jp xr))
     | _ =>
           CL_FueledM_throw
             (CL_CheckError_invalid
                (I (CL_Str "generated recursor: a recorded normal form of ") ++ CL_Name_render ctor ++
                   I (CL_Str " is too short"))))
End

(* Lean: ConLeche.classFieldsAgree  Kernel_Inductives_GenRec.lean:275 *)
Definition CL_classFieldsAgree_CheckM_def:
  (CL_classFieldsAgree_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_TargetMajor list -> CL_Expr list -> CL_Name -> CL_NestCtorNf list -> num -> CL_ClassField list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (Ms:CL_TargetMajor list)
    (fvs:CL_Expr list)
    (ctor:CL_Name)
    (E:CL_NestCtorNf list)
    _
    [] =
    CL_Except_ok () /\
  (CL_classFieldsAgree_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_TargetMajor list -> CL_Expr list -> CL_Name -> CL_NestCtorNf list -> num -> CL_ClassField list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (Ms:CL_TargetMajor list)
    (fvs:CL_Expr list)
    (ctor:CL_Name)
    (E:CL_NestCtorNf list)
    (i:num)
    (CL_ClassField_ordinary :: (ks:CL_ClassField list)) =
    CL_classFieldsAgree_CheckM ops env p formerTys Ms fvs ctor E (i + 1) ks /\
  (CL_classFieldsAgree_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_TargetMajor list -> CL_Expr list -> CL_Name -> CL_NestCtorNf list -> num -> CL_ClassField list -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (Ms:CL_TargetMajor list)
    (fvs:CL_Expr list)
    (ctor:CL_Name)
    (E:CL_NestCtorNf list)
    (i:num)
    (CL_ClassField_recursive t tele :: (ks:CL_ClassField list)) =
    CL_Except_bind (CL_unwrapOr_CheckM
         (CL_Expr_stripPis tele (CL_Expr_fvarTypeD (CL_List_getD fvs i CL_instInhabitedExpr)))
         (CL_CheckError_internal (CL_Str "generated recursor: field telescope"))) (\(xx:CL_Expr list # CL_Expr).
    let ((teleB:CL_Expr list), (leaf:CL_Expr)) = xx in
    let xdo_jp = (\(xr:unit).
             CL_Except_bind (CL_classNodesAgree_CheckM ops env p formerTys (CL_List_getD Ms t CL_instInhabitedTargetMajor)
                  teleB
                  leaf
                  fvs
                  i
                  ctor
                  E) (\(xr1:unit).
             CL_classFieldsAgree_CheckM ops env p formerTys Ms fvs ctor E (i + 1) ks)) in
    if CL_classLeafAt (CL_List_getD Ms t CL_instInhabitedTargetMajor) leaf then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error
           (CL_CheckError_invalid
              (I (CL_Str "generated recursor: field ") ++ CL_Nat_repr i ++ I (CL_Str " of ") ++
                 CL_Name_render ctor ++
                 I (CL_Str " does not end in its inductive hypothesis's class (official: invalid recursor)")))) (\(xr:unit).
      xdo_jp xr))
End

Definition CL_classFieldsAgree_CheckCM_def:
  (CL_classFieldsAgree_CheckCM : CL_CheckerOps -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_TargetMajor list -> CL_Expr list -> CL_Name -> CL_NestCtorNf list -> num -> CL_ClassField list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (Ms:CL_TargetMajor list)
    (fvs:CL_Expr list)
    (ctor:CL_Name)
    (E:CL_NestCtorNf list)
    _
    [] =
    CL_StateT_pure () /\
  (CL_classFieldsAgree_CheckCM : CL_CheckerOps -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_TargetMajor list -> CL_Expr list -> CL_Name -> CL_NestCtorNf list -> num -> CL_ClassField list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (Ms:CL_TargetMajor list)
    (fvs:CL_Expr list)
    (ctor:CL_Name)
    (E:CL_NestCtorNf list)
    (i:num)
    (CL_ClassField_ordinary :: (ks:CL_ClassField list)) =
    CL_classFieldsAgree_CheckCM ops env p formerTys Ms fvs ctor E (i + 1) ks /\
  (CL_classFieldsAgree_CheckCM : CL_CheckerOps -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_TargetMajor list -> CL_Expr list -> CL_Name -> CL_NestCtorNf list -> num -> CL_ClassField list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (Ms:CL_TargetMajor list)
    (fvs:CL_Expr list)
    (ctor:CL_Name)
    (E:CL_NestCtorNf list)
    (i:num)
    (CL_ClassField_recursive t tele :: (ks:CL_ClassField list)) =
    CL_StateT_bind (CL_unwrapOr (CL_Expr_stripPis tele (CL_Expr_fvarTypeD (CL_List_getD fvs i CL_instInhabitedExpr)))
         (CL_CheckError_internal (CL_Str "generated recursor: field telescope"))) (\(xx:CL_Expr list # CL_Expr).
    let ((teleB:CL_Expr list), (leaf:CL_Expr)) = xx in
    let xdo_jp = (\(xr:unit).
             CL_StateT_bind (CL_classNodesAgree_CheckCM ops env p formerTys
                  (CL_List_getD Ms t CL_instInhabitedTargetMajor)
                  teleB
                  leaf
                  fvs
                  i
                  ctor
                  E) (\(xr1:unit).
             CL_classFieldsAgree_CheckCM ops env p formerTys Ms fvs ctor E (i + 1) ks)) in
    if CL_classLeafAt (CL_List_getD Ms t CL_instInhabitedTargetMajor) leaf then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (I (CL_Str "generated recursor: field ") ++ CL_Nat_repr i ++ I (CL_Str " of ") ++
                 CL_Name_render ctor ++
                 I (CL_Str " does not end in its inductive hypothesis's class (official: invalid recursor)")))) (\(xr:unit).
      xdo_jp xr))
End

Definition CL_classFieldsAgree_FueledM_def:
  (CL_classFieldsAgree_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_TargetMajor list -> CL_Expr list -> CL_Name -> CL_NestCtorNf list -> num -> CL_ClassField list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (Ms:CL_TargetMajor list)
    (fvs:CL_Expr list)
    (ctor:CL_Name)
    (E:CL_NestCtorNf list)
    _
    [] =
    CL_FueledM_pure () /\
  (CL_classFieldsAgree_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_TargetMajor list -> CL_Expr list -> CL_Name -> CL_NestCtorNf list -> num -> CL_ClassField list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (Ms:CL_TargetMajor list)
    (fvs:CL_Expr list)
    (ctor:CL_Name)
    (E:CL_NestCtorNf list)
    (i:num)
    (CL_ClassField_ordinary :: (ks:CL_ClassField list)) =
    CL_classFieldsAgree_FueledM ops env p formerTys Ms fvs ctor E (i + 1) ks /\
  (CL_classFieldsAgree_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_TargetMajor list -> CL_Expr list -> CL_Name -> CL_NestCtorNf list -> num -> CL_ClassField list -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (Ms:CL_TargetMajor list)
    (fvs:CL_Expr list)
    (ctor:CL_Name)
    (E:CL_NestCtorNf list)
    (i:num)
    (CL_ClassField_recursive t tele :: (ks:CL_ClassField list)) =
    CL_FueledM_bind
      (CL_unwrapOr_FueledM
         (CL_Expr_stripPis tele (CL_Expr_fvarTypeD (CL_List_getD fvs i CL_instInhabitedExpr)))
         (CL_CheckError_internal (CL_Str "generated recursor: field telescope")))
      (\(xx:CL_Expr list # CL_Expr).
         let ((teleB:CL_Expr list), (leaf:CL_Expr)) = xx in
         let xdo_jp = (\(xr:unit).
                  CL_FueledM_bind
                    (CL_classNodesAgree_FueledM ops env p formerTys
                       (CL_List_getD Ms t CL_instInhabitedTargetMajor)
                       teleB
                       leaf
                       fvs
                       i
                       ctor
                       E)
                    (\(xr1:unit). CL_classFieldsAgree_FueledM ops env p formerTys Ms fvs ctor E (i + 1) ks)) in
         if CL_classLeafAt (CL_List_getD Ms t CL_instInhabitedTargetMajor) leaf then
           xdo_jp ()
         else
           CL_FueledM_bind
             (CL_FueledM_throw
                (CL_CheckError_invalid
                   (I (CL_Str "generated recursor: field ") ++ CL_Nat_repr i ++ I (CL_Str " of ") ++
                      CL_Name_render ctor ++
                      I
                        (CL_Str
                           " does not end in its inductive hypothesis's class (official: invalid recursor)"))))
             (\(xr:unit). xdo_jp xr))
End

(* Lean: ConLeche.classCtorOf  Kernel_Inductives_GenRec.lean:291 *)
Definition CL_classCtorOf_CheckM_def:
  (CL_classCtorOf_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_ClassRead -> CL_TargetMajor list -> num -> CL_ConstantVal # num -> (CL_CheckError, CL_ClassCtor) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    (c:num)
    (ctor:CL_ConstantVal # num) =
    let E = FILTER (\(x:CL_NestCtorNf). x.ctor = (FST ctor).name)
            (CL_List_getD Ms c CL_instInhabitedTargetMajor).nfs in
    CL_Except_bind (CL_unwrapOr_CheckM (CL_List_headQ E)
         (CL_CheckError_internal
            (I (CL_Str "generated recursor: the constructor ") ++ CL_Name_render (FST ctor).name ++
               I (CL_Str " of a class has no entry in the positivity check's table")))) (\(e0:CL_NestCtorNf).
    CL_Except_bind (CL_classMinorSlot_CheckM rd c (FST ctor).name) (\(xx:num # (num # num) list).
    let (_, (ihs:(num # num) list)) = xx in
    CL_Except_bind (CL_unwrapOr_CheckM (CL_openPisAtFvars (SND ctor) e0.ty (p.nP + CL_BlockShape_k p))
         (CL_CheckError_internal (CL_Str "generated recursor: datum telescope"))) (\(xx1:CL_Expr list # CL_Expr).
    let ((fvs:CL_Expr list), _) = xx1 in
    CL_Except_bind (CL_classFieldsOf_CheckM p (FST ctor).name ihs 0 fvs) (\(kinds:CL_ClassField list).
    CL_Except_bind (CL_classFieldsAgree_CheckM ops env p formerTys Ms fvs (FST ctor).name E 0 kinds) (\(xr:unit).
    let M = CL_List_getD Ms c CL_instInhabitedTargetMajor in
    CL_Except_bind (CL_unwrapOr_CheckM (CL_instPisWith M.ds (CL_targetCtorAt M (FST ctor)))
         (CL_CheckError_internal (CL_Str "generated recursor: constructor parameter telescope"))) (\(tyD:CL_Expr).
    CL_Except_ok
      (<| cv := FST ctor ; nF := SND ctor ; kinds := kinds ; tyD := tyD ; tyN := e0.ty |> : CL_ClassCtor)))))))
End

Definition CL_classCtorOf_CheckCM_def:
  (CL_classCtorOf_CheckCM : CL_CheckerOps -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_ClassRead -> CL_TargetMajor list -> num -> CL_ConstantVal # num -> CL_Cached_CState -> (CL_CheckError, CL_ClassCtor # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    (c:num)
    (ctor:CL_ConstantVal # num) =
    let E = FILTER (\(x:CL_NestCtorNf). x.ctor = (FST ctor).name)
            (CL_List_getD Ms c CL_instInhabitedTargetMajor).nfs in
    CL_StateT_bind (CL_unwrapOr (CL_List_headQ E)
         (CL_CheckError_internal
            (I (CL_Str "generated recursor: the constructor ") ++ CL_Name_render (FST ctor).name ++
               I (CL_Str " of a class has no entry in the positivity check's table")))) (\(e0:CL_NestCtorNf).
    CL_StateT_bind (CL_classMinorSlot rd c (FST ctor).name) (\(xx:num # (num # num) list).
    let (_, (ihs:(num # num) list)) = xx in
    CL_StateT_bind (CL_unwrapOr (CL_openPisAtFvars (SND ctor) e0.ty (p.nP + CL_BlockShape_k p))
         (CL_CheckError_internal (CL_Str "generated recursor: datum telescope"))) (\(xx1:CL_Expr list # CL_Expr).
    let ((fvs:CL_Expr list), _) = xx1 in
    CL_StateT_bind (CL_classFieldsOf_CheckCM p (FST ctor).name ihs 0 fvs) (\(kinds:CL_ClassField list).
    CL_StateT_bind (CL_classFieldsAgree_CheckCM ops env p formerTys Ms fvs (FST ctor).name E 0 kinds) (\(xr:unit).
    let M = CL_List_getD Ms c CL_instInhabitedTargetMajor in
    CL_StateT_bind (CL_unwrapOr (CL_instPisWith M.ds (CL_targetCtorAt M (FST ctor)))
         (CL_CheckError_internal (CL_Str "generated recursor: constructor parameter telescope"))) (\(tyD:CL_Expr).
    CL_StateT_pure
      (<| cv := FST ctor ; nF := SND ctor ; kinds := kinds ; tyD := tyD ; tyN := e0.ty |> : CL_ClassCtor)))))))
End

Definition CL_classCtorOf_FueledM_def:
  (CL_classCtorOf_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_ClassRead -> CL_TargetMajor list -> num -> CL_ConstantVal # num -> num -> (CL_CheckError, CL_ClassCtor) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    (c:num)
    (ctor:CL_ConstantVal # num) =
    let E = FILTER (\(x:CL_NestCtorNf). x.ctor = (FST ctor).name)
            (CL_List_getD Ms c CL_instInhabitedTargetMajor).nfs in
    CL_FueledM_bind
      (CL_unwrapOr_FueledM (CL_List_headQ E)
         (CL_CheckError_internal
            (I (CL_Str "generated recursor: the constructor ") ++ CL_Name_render (FST ctor).name ++
               I (CL_Str " of a class has no entry in the positivity check's table"))))
      (\(e0:CL_NestCtorNf).
         CL_FueledM_bind (CL_classMinorSlot_FueledM rd c (FST ctor).name)
           (\(xx:num # (num # num) list).
              let (_, (ihs:(num # num) list)) = xx in
              CL_FueledM_bind
                (CL_unwrapOr_FueledM (CL_openPisAtFvars (SND ctor) e0.ty (p.nP + CL_BlockShape_k p))
                   (CL_CheckError_internal (CL_Str "generated recursor: datum telescope")))
                (\(xx1:CL_Expr list # CL_Expr).
                   let ((fvs:CL_Expr list), _) = xx1 in
                   CL_FueledM_bind (CL_classFieldsOf_FueledM p (FST ctor).name ihs 0 fvs)
                     (\(kinds:CL_ClassField list).
                        CL_FueledM_bind
                          (CL_classFieldsAgree_FueledM ops env p formerTys Ms fvs (FST ctor).name E 0 kinds)
                          (\(xr:unit).
                             let M = CL_List_getD Ms c CL_instInhabitedTargetMajor in
                             CL_FueledM_bind
                               (CL_unwrapOr_FueledM (CL_instPisWith M.ds (CL_targetCtorAt M (FST ctor)))
                                  (CL_CheckError_internal
                                     (CL_Str "generated recursor: constructor parameter telescope")))
                               (\(tyD:CL_Expr).
                                  CL_FueledM_pure
                                    (<| cv := FST ctor ; nF := SND ctor ; kinds := kinds ; tyD := tyD ; tyN := e0.ty |> : CL_ClassCtor)))))))
End

(* Lean: ConLeche.classCtorsOf  Kernel_Inductives_GenRec.lean:311 *)
Definition CL_classCtorsOf_CheckM_def:
  (CL_classCtorsOf_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_ClassRead -> CL_TargetMajor list -> num -> (CL_ConstantVal # num) list -> (CL_CheckError, CL_ClassCtor list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    (c:num)
    [] =
    CL_Except_ok [] /\
  (CL_classCtorsOf_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_ClassRead -> CL_TargetMajor list -> num -> (CL_ConstantVal # num) list -> (CL_CheckError, CL_ClassCtor list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    (c:num)
    ((ctor:CL_ConstantVal # num) :: (cs:(CL_ConstantVal # num) list)) =
    CL_Except_bind (CL_classCtorOf_CheckM ops env p formerTys rd Ms c ctor) (\(x:CL_ClassCtor).
    CL_Except_bind (CL_classCtorsOf_CheckM ops env p formerTys rd Ms c cs) (\(xs:CL_ClassCtor list).
    CL_Except_ok (x :: xs)))
End

Definition CL_classCtorsOf_CheckCM_def:
  (CL_classCtorsOf_CheckCM : CL_CheckerOps -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_ClassRead -> CL_TargetMajor list -> num -> (CL_ConstantVal # num) list -> CL_Cached_CState -> (CL_CheckError, CL_ClassCtor list # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    (c:num)
    [] =
    CL_StateT_pure [] /\
  (CL_classCtorsOf_CheckCM : CL_CheckerOps -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_ClassRead -> CL_TargetMajor list -> num -> (CL_ConstantVal # num) list -> CL_Cached_CState -> (CL_CheckError, CL_ClassCtor list # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    (c:num)
    ((ctor:CL_ConstantVal # num) :: (cs:(CL_ConstantVal # num) list)) =
    CL_StateT_bind (CL_classCtorOf_CheckCM ops env p formerTys rd Ms c ctor) (\(x:CL_ClassCtor).
    CL_StateT_bind (CL_classCtorsOf_CheckCM ops env p formerTys rd Ms c cs) (\(xs:CL_ClassCtor list).
    CL_StateT_pure (x :: xs)))
End

Definition CL_classCtorsOf_FueledM_def:
  (CL_classCtorsOf_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_ClassRead -> CL_TargetMajor list -> num -> (CL_ConstantVal # num) list -> num -> (CL_CheckError, CL_ClassCtor list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    (c:num)
    [] =
    CL_FueledM_pure [] /\
  (CL_classCtorsOf_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_ClassRead -> CL_TargetMajor list -> num -> (CL_ConstantVal # num) list -> num -> (CL_CheckError, CL_ClassCtor list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    (c:num)
    ((ctor:CL_ConstantVal # num) :: (cs:(CL_ConstantVal # num) list)) =
    CL_FueledM_bind (CL_classCtorOf_FueledM ops env p formerTys rd Ms c ctor)
      (\(x:CL_ClassCtor).
         CL_FueledM_bind (CL_classCtorsOf_FueledM ops env p formerTys rd Ms c cs)
           (\(xs:CL_ClassCtor list). CL_FueledM_pure (x :: xs)))
End

(* Lean: ConLeche.classesCtors  Kernel_Inductives_GenRec.lean:321 *)
Definition CL_classesCtors_CheckM_def:
  (CL_classesCtors_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_ClassRead -> CL_TargetMajor list -> num -> CL_TargetMajor list -> (CL_CheckError, CL_ClassCtor list list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    _
    [] =
    CL_Except_ok [] /\
  (CL_classesCtors_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_ClassRead -> CL_TargetMajor list -> num -> CL_TargetMajor list -> (CL_CheckError, CL_ClassCtor list list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    (c:num)
    ((M:CL_TargetMajor) :: (rest:CL_TargetMajor list)) =
    CL_Except_bind (CL_classCtorsOf_CheckM ops env p formerTys rd Ms c M.ctors) (\(xs:CL_ClassCtor list).
    CL_Except_bind (CL_classesCtors_CheckM ops env p formerTys rd Ms (c + 1) rest) (\(xss:CL_ClassCtor list list).
    CL_Except_ok (xs :: xss)))
End

Definition CL_classesCtors_CheckCM_def:
  (CL_classesCtors_CheckCM : CL_CheckerOps -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_ClassRead -> CL_TargetMajor list -> num -> CL_TargetMajor list -> CL_Cached_CState -> (CL_CheckError, CL_ClassCtor list list # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    _
    [] =
    CL_StateT_pure [] /\
  (CL_classesCtors_CheckCM : CL_CheckerOps -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_ClassRead -> CL_TargetMajor list -> num -> CL_TargetMajor list -> CL_Cached_CState -> (CL_CheckError, CL_ClassCtor list list # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    (c:num)
    ((M:CL_TargetMajor) :: (rest:CL_TargetMajor list)) =
    CL_StateT_bind (CL_classCtorsOf_CheckCM ops env p formerTys rd Ms c M.ctors) (\(xs:CL_ClassCtor list).
    CL_StateT_bind (CL_classesCtors_CheckCM ops env p formerTys rd Ms (c + 1) rest) (\(xss:CL_ClassCtor list list).
    CL_StateT_pure (xs :: xss)))
End

Definition CL_classesCtors_FueledM_def:
  (CL_classesCtors_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_ClassRead -> CL_TargetMajor list -> num -> CL_TargetMajor list -> num -> (CL_CheckError, CL_ClassCtor list list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    _
    [] =
    CL_FueledM_pure [] /\
  (CL_classesCtors_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_ClassRead -> CL_TargetMajor list -> num -> CL_TargetMajor list -> num -> (CL_CheckError, CL_ClassCtor list list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    (c:num)
    ((M:CL_TargetMajor) :: (rest:CL_TargetMajor list)) =
    CL_FueledM_bind (CL_classCtorsOf_FueledM ops env p formerTys rd Ms c M.ctors)
      (\(xs:CL_ClassCtor list).
         CL_FueledM_bind (CL_classesCtors_FueledM ops env p formerTys rd Ms (c + 1) rest)
           (\(xss:CL_ClassCtor list list). CL_FueledM_pure (xs :: xss)))
End

(* Lean: ConLeche.classMajors  Kernel_Inductives_GenRec.lean:330 *)
Definition CL_classMajors_CheckM_def:
  (CL_classMajors_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_BlockShape -> CL_Expr list -> CL_ClassKey list -> (CL_CheckError, CL_TargetMajor list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (p:CL_BlockShape)
    (pfvs:CL_Expr list)
    [] =
    CL_Except_ok [] /\
  (CL_classMajors_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_BlockShape -> CL_Expr list -> CL_ClassKey list -> (CL_CheckError, CL_TargetMajor list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (p:CL_BlockShape)
    (pfvs:CL_Expr list)
    ((key:CL_ClassKey) :: (keys:CL_ClassKey list)) =
    CL_Except_bind (CL_targetMajorOf_CheckM ops fe p pfvs pfvs (CL_Expr_mkAppN (CL_Expr_const key.ind key.lvls) key.ds)) (\(M:CL_TargetMajor).
    CL_Except_bind (CL_targetMajorPins_CheckM ops fe p.nP M) (\(xr:unit).
    CL_Except_bind (CL_classMajors_CheckM ops fe p pfvs keys) (\(Ms:CL_TargetMajor list).
    CL_Except_ok (M :: Ms))))
End

Definition CL_classMajors_CheckCM_def:
  (CL_classMajors_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_BlockShape -> CL_Expr list -> CL_ClassKey list -> CL_Cached_CState -> (CL_CheckError, CL_TargetMajor list # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (p:CL_BlockShape)
    (pfvs:CL_Expr list)
    [] =
    CL_StateT_pure [] /\
  (CL_classMajors_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_BlockShape -> CL_Expr list -> CL_ClassKey list -> CL_Cached_CState -> (CL_CheckError, CL_TargetMajor list # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (p:CL_BlockShape)
    (pfvs:CL_Expr list)
    ((key:CL_ClassKey) :: (keys:CL_ClassKey list)) =
    CL_StateT_bind (CL_targetMajorOf_CheckCM ops fe p pfvs pfvs (CL_Expr_mkAppN (CL_Expr_const key.ind key.lvls) key.ds)) (\(M:CL_TargetMajor).
    CL_StateT_bind (CL_targetMajorPins_CheckCM ops fe p.nP M) (\(xr:unit).
    CL_StateT_bind (CL_classMajors_CheckCM ops fe p pfvs keys) (\(Ms:CL_TargetMajor list).
    CL_StateT_pure (M :: Ms))))
End

Definition CL_classMajors_FueledM_def:
  (CL_classMajors_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_BlockShape -> CL_Expr list -> CL_ClassKey list -> num -> (CL_CheckError, CL_TargetMajor list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (p:CL_BlockShape)
    (pfvs:CL_Expr list)
    [] =
    CL_FueledM_pure [] /\
  (CL_classMajors_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_BlockShape -> CL_Expr list -> CL_ClassKey list -> num -> (CL_CheckError, CL_TargetMajor list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (p:CL_BlockShape)
    (pfvs:CL_Expr list)
    ((key:CL_ClassKey) :: (keys:CL_ClassKey list)) =
    CL_FueledM_bind
      (CL_targetMajorOf_FueledM ops fe p pfvs pfvs (CL_Expr_mkAppN (CL_Expr_const key.ind key.lvls) key.ds))
      (\(M:CL_TargetMajor).
         CL_FueledM_bind (CL_targetMajorPins_FueledM ops fe p.nP M)
           (\(xr:unit).
              CL_FueledM_bind (CL_classMajors_FueledM ops fe p pfvs keys)
                (\(Ms:CL_TargetMajor list). CL_FueledM_pure (M :: Ms))))
End

(* Lean: ConLeche.classesNfs  Kernel_Inductives_GenRec.lean:341 *)
Definition CL_classesNfs_CheckM_def:
  (CL_classesNfs_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_NestCtorNf list -> CL_TargetMajor list -> (CL_CheckError, CL_TargetMajor list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (tbl:CL_NestCtorNf list)
    [] =
    CL_Except_ok [] /\
  (CL_classesNfs_CheckM : CL_CheckerOps_CheckM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_NestCtorNf list -> CL_TargetMajor list -> (CL_CheckError, CL_TargetMajor list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (tbl:CL_NestCtorNf list)
    ((M:CL_TargetMajor) :: (Ms:CL_TargetMajor list)) =
    CL_Except_bind (CL_targetMajorNfs_CheckM ops env p formerTys M.pfvs M.lvls M.ds M.ctors tbl) (\(es:CL_NestCtorNf list).
    CL_Except_bind (CL_classesNfs_CheckM ops env p formerTys tbl Ms) (\(rest:CL_TargetMajor list).
    CL_Except_ok
      ((<| ind := M.ind ; lvls := M.lvls ; ds := M.ds ; nPc := M.nPc ; nIdx := M.nIdx ; ctors := M.ctors ; member := M.member ; nfs := es ; pfvs := M.pfvs |> : CL_TargetMajor) ::
         rest)))
End

Definition CL_classesNfs_CheckCM_def:
  (CL_classesNfs_CheckCM : CL_CheckerOps -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_NestCtorNf list -> CL_TargetMajor list -> CL_Cached_CState -> (CL_CheckError, CL_TargetMajor list # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (tbl:CL_NestCtorNf list)
    [] =
    CL_StateT_pure [] /\
  (CL_classesNfs_CheckCM : CL_CheckerOps -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_NestCtorNf list -> CL_TargetMajor list -> CL_Cached_CState -> (CL_CheckError, CL_TargetMajor list # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (tbl:CL_NestCtorNf list)
    ((M:CL_TargetMajor) :: (Ms:CL_TargetMajor list)) =
    CL_StateT_bind (CL_targetMajorNfs_CheckCM ops env p formerTys M.pfvs M.lvls M.ds M.ctors tbl) (\(es:CL_NestCtorNf list).
    CL_StateT_bind (CL_classesNfs_CheckCM ops env p formerTys tbl Ms) (\(rest:CL_TargetMajor list).
    CL_StateT_pure
      ((<| ind := M.ind ; lvls := M.lvls ; ds := M.ds ; nPc := M.nPc ; nIdx := M.nIdx ; ctors := M.ctors ; member := M.member ; nfs := es ; pfvs := M.pfvs |> : CL_TargetMajor) ::
         rest)))
End

Definition CL_classesNfs_FueledM_def:
  (CL_classesNfs_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_NestCtorNf list -> CL_TargetMajor list -> num -> (CL_CheckError, CL_TargetMajor list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (tbl:CL_NestCtorNf list)
    [] =
    CL_FueledM_pure [] /\
  (CL_classesNfs_FueledM : CL_CheckerOps_FueledM -> CL_Env -> CL_BlockShape -> CL_Expr list -> CL_NestCtorNf list -> CL_TargetMajor list -> num -> (CL_CheckError, CL_TargetMajor list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (env:CL_Env)
    (p:CL_BlockShape)
    (formerTys:CL_Expr list)
    (tbl:CL_NestCtorNf list)
    ((M:CL_TargetMajor) :: (Ms:CL_TargetMajor list)) =
    CL_FueledM_bind (CL_targetMajorNfs_FueledM ops env p formerTys M.pfvs M.lvls M.ds M.ctors tbl)
      (\(es:CL_NestCtorNf list).
         CL_FueledM_bind (CL_classesNfs_FueledM ops env p formerTys tbl Ms)
           (\(rest:CL_TargetMajor list).
              CL_FueledM_pure
                ((<| ind := M.ind ; lvls := M.lvls ; ds := M.ds ; nPc := M.nPc ; nIdx := M.nIdx ; ctors := M.ctors ; member := M.member ; nfs := es ; pfvs := M.pfvs |> : CL_TargetMajor) ::
                   rest)))
End

(* Lean: ConLeche.classFormerTy  Kernel_Inductives_GenRec.lean:350 *)
Definition CL_classFormerTy_CheckM_def:
  (CL_classFormerTy_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_ConstantVal list -> CL_TargetMajor -> (CL_CheckError, CL_Expr) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (formers:CL_ConstantVal list)
    (M:CL_TargetMajor) =
    case M.member of
      SOME (t:num) => CL_Except_ok (CL_List_getD formers t CL_instInhabitedConstantVal).type
    | NONE =>
          (case CL_FEnv_findQ fe M.ind of
             SOME (CL_ConstantInfo_indInfo cv caps) =>
                 CL_Except_bind (CL_familyTelescope_CheckM ops fe.env cv caps) (\(ty:CL_Expr).
                 CL_Except_ok (CL_Expr_instantiateLevelParams cv.levelParams M.lvls ty))
           | _ =>
                 CL_Except_error
                   (CL_CheckError_internal (CL_Str "generated recursor: a class's former vanished")))
End

Definition CL_classFormerTy_CheckCM_def:
  (CL_classFormerTy_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_ConstantVal list -> CL_TargetMajor -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (formers:CL_ConstantVal list)
    (M:CL_TargetMajor) =
    case M.member of
      SOME (t:num) => CL_StateT_pure (CL_List_getD formers t CL_instInhabitedConstantVal).type
    | NONE =>
          (case CL_FEnv_findQ fe M.ind of
             SOME (CL_ConstantInfo_indInfo cv caps) =>
                 CL_StateT_bind (CL_familyTelescope_CheckCM ops fe.env cv caps) (\(ty:CL_Expr).
                 CL_StateT_pure (CL_Expr_instantiateLevelParams cv.levelParams M.lvls ty))
           | _ =>
                 CL_StateT_throw
                   (CL_CheckError_internal (CL_Str "generated recursor: a class's former vanished")))
End

Definition CL_classFormerTy_FueledM_def:
  (CL_classFormerTy_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_ConstantVal list -> CL_TargetMajor -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (formers:CL_ConstantVal list)
    (M:CL_TargetMajor) =
    case M.member of
      SOME (t:num) => CL_FueledM_pure (CL_List_getD formers t CL_instInhabitedConstantVal).type
    | NONE =>
          (case CL_FEnv_findQ fe M.ind of
             SOME (CL_ConstantInfo_indInfo cv caps) =>
                 CL_FueledM_bind (CL_familyTelescope_FueledM ops fe.env cv caps)
                   (\(ty:CL_Expr).
                      CL_FueledM_pure (CL_Expr_instantiateLevelParams cv.levelParams M.lvls ty))
           | _ =>
                 CL_FueledM_throw
                   (CL_CheckError_internal (CL_Str "generated recursor: a class's former vanished")))
End

(* Lean: ConLeche.classConstOk  Kernel_Inductives_GenRec.lean:362 *)
Definition CL_classConstOk_CheckM_def:
  (CL_classConstOk_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_ConstantVal -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (cv:CL_ConstantVal) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               let xdo_jp = (\(xr3:unit).
                                        let xdo_jp = (\(xr4:unit).
                                                 let xdo_jp = (\(xr5:unit).
                                                          let xdo_jp = (\(xr6:unit).
                                                                   CL_Except_bind (ops.inferType fe.env 0 cv.type) (\(stype:CL_Expr).
                                                                   CL_Except_bind (ops.ensureSort fe.env 0 stype) (\(xu:CL_Level).
                                                                   CL_Except_ok ()))) in
                                                          if CL_Expr_constsResolveF fe cv.type then
                                                            xdo_jp ()
                                                          else
                                                            CL_Except_bind (CL_Except_error
                                                                 (CL_unresolvedConstsError
                                                                    (I (CL_Str "type of ") ++
                                                                       CL_Name_render cv.name)
                                                                    cv.type)) (\(xr6:unit).
                                                            xdo_jp xr6)) in
                                                 if CL_Expr_allLevelParamsDefined cv.levelParams cv.type then
                                                   xdo_jp ()
                                                 else
                                                   CL_Except_bind (CL_Except_error
                                                        (CL_CheckError_invalid
                                                           (I
                                                              (CL_Str
                                                                 "undeclared universe parameter in type of ") ++
                                                              CL_Name_render cv.name))) (\(xr5:unit).
                                                   xdo_jp xr5)) in
                                        if CL_Expr_hasFvar cv.type then
                                          CL_Except_bind (CL_Except_error
                                               (CL_CheckError_internal
                                                  (I
                                                     (CL_Str "generated recursor: free variable in type of ") ++
                                                     CL_Name_render cv.name))) (\(xr4:unit).
                                          xdo_jp xr4)
                                        else
                                          xdo_jp ()) in
                               if CL_Expr_looseBVarsBounded 0 cv.type then
                                 xdo_jp ()
                               else
                                 CL_Except_bind (CL_Except_error
                                      (CL_CheckError_internal
                                         (I (CL_Str "generated recursor: loose bound variable in type of ") ++
                                            CL_Name_render cv.name))) (\(xr3:unit).
                                 xdo_jp xr3)) in
                      if CL_Name_nodup cv.levelParams then
                        xdo_jp ()
                      else
                        CL_Except_bind (CL_Except_error
                             (CL_CheckError_invalid
                                (I (CL_Str "duplicate universe parameters in ") ++ CL_Name_render cv.name))) (\(xr2:unit).
                        xdo_jp xr2)) in
             if CL_litShapeOk (CL_ConstantInfo_axiomInfo cv) then
               xdo_jp ()
             else
               CL_Except_bind (CL_Except_error
                    (CL_CheckError_notImplemented
                       (I (CL_Str "a declaration at a literal's name with another shape (") ++
                          CL_Name_render cv.name ++
                          I (CL_Str ")")))) (\(xr1:unit).
               xdo_jp xr1)) in
    if IS_SOME (CL_FEnv_findQ fe cv.name) then
      CL_Except_bind (CL_Except_error
           (CL_CheckError_invalid (I (CL_Str "duplicate declaration ") ++ CL_Name_render cv.name))) (\(xr:unit).
      xdo_jp xr)
    else
      xdo_jp ()
End

Definition CL_classConstOk_CheckCM_def:
  (CL_classConstOk_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_ConstantVal -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (cv:CL_ConstantVal) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               let xdo_jp = (\(xr3:unit).
                                        let xdo_jp = (\(xr4:unit).
                                                 let xdo_jp = (\(xr5:unit).
                                                          let xdo_jp = (\(xr6:unit).
                                                                   CL_StateT_bind (ops.inferType fe.env 0 cv.type) (\(stype:CL_Expr).
                                                                   CL_StateT_bind (ops.ensureSort fe.env 0 stype) (\(xu:CL_Level).
                                                                   CL_StateT_pure ()))) in
                                                          if CL_Expr_constsResolveF fe cv.type then
                                                            xdo_jp ()
                                                          else
                                                            CL_StateT_bind (CL_StateT_throw
                                                                 (CL_unresolvedConstsError
                                                                    (I (CL_Str "type of ") ++
                                                                       CL_Name_render cv.name)
                                                                    cv.type)) (\(xr6:unit).
                                                            xdo_jp xr6)) in
                                                 if CL_Expr_allLevelParamsDefined cv.levelParams cv.type then
                                                   xdo_jp ()
                                                 else
                                                   CL_StateT_bind (CL_StateT_throw
                                                        (CL_CheckError_invalid
                                                           (I
                                                              (CL_Str
                                                                 "undeclared universe parameter in type of ") ++
                                                              CL_Name_render cv.name))) (\(xr5:unit).
                                                   xdo_jp xr5)) in
                                        if CL_Expr_hasFvar cv.type then
                                          CL_StateT_bind (CL_StateT_throw
                                               (CL_CheckError_internal
                                                  (I
                                                     (CL_Str "generated recursor: free variable in type of ") ++
                                                     CL_Name_render cv.name))) (\(xr4:unit).
                                          xdo_jp xr4)
                                        else
                                          xdo_jp ()) in
                               if CL_Expr_looseBVarsBounded 0 cv.type then
                                 xdo_jp ()
                               else
                                 CL_StateT_bind (CL_StateT_throw
                                      (CL_CheckError_internal
                                         (I (CL_Str "generated recursor: loose bound variable in type of ") ++
                                            CL_Name_render cv.name))) (\(xr3:unit).
                                 xdo_jp xr3)) in
                      if CL_Name_nodup cv.levelParams then
                        xdo_jp ()
                      else
                        CL_StateT_bind (CL_StateT_throw
                             (CL_CheckError_invalid
                                (I (CL_Str "duplicate universe parameters in ") ++ CL_Name_render cv.name))) (\(xr2:unit).
                        xdo_jp xr2)) in
             if CL_litShapeOk (CL_ConstantInfo_axiomInfo cv) then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_notImplemented
                       (I (CL_Str "a declaration at a literal's name with another shape (") ++
                          CL_Name_render cv.name ++
                          I (CL_Str ")")))) (\(xr1:unit).
               xdo_jp xr1)) in
    if IS_SOME (CL_FEnv_findQ fe cv.name) then
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid (I (CL_Str "duplicate declaration ") ++ CL_Name_render cv.name))) (\(xr:unit).
      xdo_jp xr)
    else
      xdo_jp ()
End

Definition CL_classConstOk_FueledM_def:
  (CL_classConstOk_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_ConstantVal -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (cv:CL_ConstantVal) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               let xdo_jp = (\(xr3:unit).
                                        let xdo_jp = (\(xr4:unit).
                                                 let xdo_jp = (\(xr5:unit).
                                                          let xdo_jp = (\(xr6:unit).
                                                                   CL_FueledM_bind
                                                                     (ops.inferType fe.env 0 cv.type)
                                                                     (\(stype:CL_Expr).
                                                                        CL_FueledM_bind
                                                                          (ops.ensureSort fe.env 0 stype)
                                                                          (\(xu:CL_Level).
                                                                             CL_FueledM_pure ()))) in
                                                          if CL_Expr_constsResolveF fe cv.type then
                                                            xdo_jp ()
                                                          else
                                                            CL_FueledM_bind
                                                              (CL_FueledM_throw
                                                                 (CL_unresolvedConstsError
                                                                    (I (CL_Str "type of ") ++
                                                                       CL_Name_render cv.name)
                                                                    cv.type))
                                                              (\(xr6:unit). xdo_jp xr6)) in
                                                 if CL_Expr_allLevelParamsDefined cv.levelParams cv.type then
                                                   xdo_jp ()
                                                 else
                                                   CL_FueledM_bind
                                                     (CL_FueledM_throw
                                                        (CL_CheckError_invalid
                                                           (I
                                                              (CL_Str
                                                                 "undeclared universe parameter in type of ") ++
                                                              CL_Name_render cv.name)))
                                                     (\(xr5:unit). xdo_jp xr5)) in
                                        if CL_Expr_hasFvar cv.type then
                                          CL_FueledM_bind
                                            (CL_FueledM_throw
                                               (CL_CheckError_internal
                                                  (I
                                                     (CL_Str "generated recursor: free variable in type of ") ++
                                                     CL_Name_render cv.name)))
                                            (\(xr4:unit). xdo_jp xr4)
                                        else
                                          xdo_jp ()) in
                               if CL_Expr_looseBVarsBounded 0 cv.type then
                                 xdo_jp ()
                               else
                                 CL_FueledM_bind
                                   (CL_FueledM_throw
                                      (CL_CheckError_internal
                                         (I (CL_Str "generated recursor: loose bound variable in type of ") ++
                                            CL_Name_render cv.name)))
                                   (\(xr3:unit). xdo_jp xr3)) in
                      if CL_Name_nodup cv.levelParams then
                        xdo_jp ()
                      else
                        CL_FueledM_bind
                          (CL_FueledM_throw
                             (CL_CheckError_invalid
                                (I (CL_Str "duplicate universe parameters in ") ++ CL_Name_render cv.name)))
                          (\(xr2:unit). xdo_jp xr2)) in
             if CL_litShapeOk (CL_ConstantInfo_axiomInfo cv) then
               xdo_jp ()
             else
               CL_FueledM_bind
                 (CL_FueledM_throw
                    (CL_CheckError_notImplemented
                       (I (CL_Str "a declaration at a literal's name with another shape (") ++
                          CL_Name_render cv.name ++
                          I (CL_Str ")"))))
                 (\(xr1:unit). xdo_jp xr1)) in
    if IS_SOME (CL_FEnv_findQ fe cv.name) then
      CL_FueledM_bind
        (CL_FueledM_throw
           (CL_CheckError_invalid (I (CL_Str "duplicate declaration ") ++ CL_Name_render cv.name)))
        (\(xr:unit). xdo_jp xr)
    else
      xdo_jp ()
End

(* Lean: ConLeche.classRecTyCheck  Kernel_Inductives_GenRec.lean:383 *)
Definition CL_classRecTyCheck_CheckM_def:
  (CL_classRecTyCheck_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_ConstantVal -> CL_ConstantVal -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (cvRi:CL_ConstantVal)
    (cvG:CL_ConstantVal) =
    CL_Except_bind (CL_classConstOk_CheckM ops fe cvG) (\(xr:unit).
    CL_Except_bind (ops.isDefEq fe.env 0 cvRi.type cvG.type) (\(r:bool).
    if r then
      CL_Except_ok ()
    else
      CL_Except_error
        (CL_CheckError_invalid
           (I (CL_Str "generated recursor: the type of ") ++ CL_Name_render cvG.name ++
              I (CL_Str " is not the generated one (official: invalid recursor)")))))
End

Definition CL_classRecTyCheck_CheckCM_def:
  (CL_classRecTyCheck_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_ConstantVal -> CL_ConstantVal -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (cvRi:CL_ConstantVal)
    (cvG:CL_ConstantVal) =
    CL_StateT_bind (CL_classConstOk_CheckCM ops fe cvG) (\(xr:unit).
    CL_StateT_bind (ops.isDefEq fe.env 0 cvRi.type cvG.type) (\(r:bool).
    if r then
      CL_StateT_pure ()
    else
      CL_StateT_throw
        (CL_CheckError_invalid
           (I (CL_Str "generated recursor: the type of ") ++ CL_Name_render cvG.name ++
              I (CL_Str " is not the generated one (official: invalid recursor)")))))
End

Definition CL_classRecTyCheck_FueledM_def:
  (CL_classRecTyCheck_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_ConstantVal -> CL_ConstantVal -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (cvRi:CL_ConstantVal)
    (cvG:CL_ConstantVal) =
    CL_FueledM_bind (CL_classConstOk_FueledM ops fe cvG)
      (\(xr:unit).
         CL_FueledM_bind (ops.isDefEq fe.env 0 cvRi.type cvG.type)
           (\(r:bool).
              if r then
                CL_FueledM_pure ()
              else
                CL_FueledM_throw
                  (CL_CheckError_invalid
                     (I (CL_Str "generated recursor: the type of ") ++ CL_Name_render cvG.name ++
                        I (CL_Str " is not the generated one (official: invalid recursor)")))))
End

(* Lean: ConLeche.classRecTyOk  Kernel_Inductives_GenRec.lean:392 *)
Definition CL_classRecTyOk_CheckM_def:
  (CL_classRecTyOk_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_ClassGen -> num -> CL_RecShape -> CL_ConstantVal -> num -> (CL_CheckError, CL_ConstantVal) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (g:CL_ClassGen)
    (k:num)
    (rc:CL_RecShape)
    (cvRi:CL_ConstantVal)
    (c:num) =
    let ci = CL_List_getD g.cls c CL_instInhabitedTargetMajor in
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      CL_Except_bind (CL_unwrapOr_CheckM (CL_classGenRecTy g c)
                           (CL_CheckError_internal (CL_Str "generated recursor: recursor type"))) (\(gty:CL_Expr).
                      let cvG = (let xsrc = rc.cvR in
                             (<| name := xsrc.name ; levelParams := xsrc.levelParams ; type := gty |> : CL_ConstantVal)) in
                      CL_Except_bind (CL_classRecTyCheck_CheckM ops fe cvRi cvG) (\(xr2:unit).
                      CL_Except_ok cvG))) in
             if rc.rP = g.nP + LENGTH g.slots /\ rc.mI = rc.rP + ci.nIdx then
               xdo_jp ()
             else
               CL_Except_bind (CL_Except_error
                    (CL_CheckError_invalid
                       (CL_Str
                          "generated recursor: the recursor record's rule prefix or major index is not the generated one"))) (\(xr1:unit).
               xdo_jp xr1)) in
    if rc.tgt = CL_Option_getD ci.member k then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error
           (CL_CheckError_invalid
              (CL_Str "generated recursor: the recursor record's member is not its class's"))) (\(xr:unit).
      xdo_jp xr)
End

Definition CL_classRecTyOk_CheckCM_def:
  (CL_classRecTyOk_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_ClassGen -> num -> CL_RecShape -> CL_ConstantVal -> num -> CL_Cached_CState -> (CL_CheckError, CL_ConstantVal # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (g:CL_ClassGen)
    (k:num)
    (rc:CL_RecShape)
    (cvRi:CL_ConstantVal)
    (c:num) =
    let ci = CL_List_getD g.cls c CL_instInhabitedTargetMajor in
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      CL_StateT_bind (CL_unwrapOr (CL_classGenRecTy g c)
                           (CL_CheckError_internal (CL_Str "generated recursor: recursor type"))) (\(gty:CL_Expr).
                      let cvG = (let xsrc = rc.cvR in
                             (<| name := xsrc.name ; levelParams := xsrc.levelParams ; type := gty |> : CL_ConstantVal)) in
                      CL_StateT_bind (CL_classRecTyCheck_CheckCM ops fe cvRi cvG) (\(xr2:unit).
                      CL_StateT_pure cvG))) in
             if rc.rP = g.nP + LENGTH g.slots /\ rc.mI = rc.rP + ci.nIdx then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_invalid
                       (CL_Str
                          "generated recursor: the recursor record's rule prefix or major index is not the generated one"))) (\(xr1:unit).
               xdo_jp xr1)) in
    if rc.tgt = CL_Option_getD ci.member k then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (CL_Str "generated recursor: the recursor record's member is not its class's"))) (\(xr:unit).
      xdo_jp xr)
End

Definition CL_classRecTyOk_FueledM_def:
  (CL_classRecTyOk_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_ClassGen -> num -> CL_RecShape -> CL_ConstantVal -> num -> num -> (CL_CheckError, CL_ConstantVal) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (g:CL_ClassGen)
    (k:num)
    (rc:CL_RecShape)
    (cvRi:CL_ConstantVal)
    (c:num) =
    let ci = CL_List_getD g.cls c CL_instInhabitedTargetMajor in
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      CL_FueledM_bind
                        (CL_unwrapOr_FueledM (CL_classGenRecTy g c)
                           (CL_CheckError_internal (CL_Str "generated recursor: recursor type")))
                        (\(gty:CL_Expr).
                           let cvG = (let xsrc = rc.cvR in
                                  (<| name := xsrc.name ; levelParams := xsrc.levelParams ; type := gty |> : CL_ConstantVal)) in
                           CL_FueledM_bind (CL_classRecTyCheck_FueledM ops fe cvRi cvG)
                             (\(xr2:unit). CL_FueledM_pure cvG))) in
             if rc.rP = g.nP + LENGTH g.slots /\ rc.mI = rc.rP + ci.nIdx then
               xdo_jp ()
             else
               CL_FueledM_bind
                 (CL_FueledM_throw
                    (CL_CheckError_invalid
                       (CL_Str
                          "generated recursor: the recursor record's rule prefix or major index is not the generated one")))
                 (\(xr1:unit). xdo_jp xr1)) in
    if rc.tgt = CL_Option_getD ci.member k then
      xdo_jp ()
    else
      CL_FueledM_bind
        (CL_FueledM_throw
           (CL_CheckError_invalid
              (CL_Str "generated recursor: the recursor record's member is not its class's")))
        (\(xr:unit). xdo_jp xr)
End

(* Lean: ConLeche.classRecTysOk  Kernel_Inductives_GenRec.lean:410 *)
Definition CL_classRecTysOk_CheckM_def:
  (CL_classRecTysOk_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_ClassGen -> num -> CL_RecShape list -> CL_ConstantVal list -> num list -> (CL_CheckError, CL_ConstantVal list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (g:CL_ClassGen)
    (k:num)
    ((rc:CL_RecShape) :: (rcs:CL_RecShape list))
    ((cvRi:CL_ConstantVal) :: (cvs:CL_ConstantVal list))
    ((c:num) :: (cs:num list)) =
    CL_Except_bind (CL_classRecTyOk_CheckM ops fe g k rc cvRi c) (\(x:CL_ConstantVal).
    CL_Except_bind (CL_classRecTysOk_CheckM ops fe g k rcs cvs cs) (\(xs:CL_ConstantVal list).
    CL_Except_ok (x :: xs))) /\
  (CL_classRecTysOk_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_ClassGen -> num -> CL_RecShape list -> CL_ConstantVal list -> num list -> (CL_CheckError, CL_ConstantVal list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (g:CL_ClassGen)
    (k:num)
    []
    _
    _ =
    CL_Except_ok [] /\
  (CL_classRecTysOk_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_ClassGen -> num -> CL_RecShape list -> CL_ConstantVal list -> num list -> (CL_CheckError, CL_ConstantVal list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (g:CL_ClassGen)
    (k:num)
    _
    _
    _ =
    CL_Except_error (CL_CheckError_internal (CL_Str "generated recursor: recursor list"))
End

Definition CL_classRecTysOk_CheckCM_def:
  (CL_classRecTysOk_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_ClassGen -> num -> CL_RecShape list -> CL_ConstantVal list -> num list -> CL_Cached_CState -> (CL_CheckError, CL_ConstantVal list # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (g:CL_ClassGen)
    (k:num)
    ((rc:CL_RecShape) :: (rcs:CL_RecShape list))
    ((cvRi:CL_ConstantVal) :: (cvs:CL_ConstantVal list))
    ((c:num) :: (cs:num list)) =
    CL_StateT_bind (CL_classRecTyOk_CheckCM ops fe g k rc cvRi c) (\(x:CL_ConstantVal).
    CL_StateT_bind (CL_classRecTysOk_CheckCM ops fe g k rcs cvs cs) (\(xs:CL_ConstantVal list).
    CL_StateT_pure (x :: xs))) /\
  (CL_classRecTysOk_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_ClassGen -> num -> CL_RecShape list -> CL_ConstantVal list -> num list -> CL_Cached_CState -> (CL_CheckError, CL_ConstantVal list # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (g:CL_ClassGen)
    (k:num)
    []
    _
    _ =
    CL_StateT_pure [] /\
  (CL_classRecTysOk_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_ClassGen -> num -> CL_RecShape list -> CL_ConstantVal list -> num list -> CL_Cached_CState -> (CL_CheckError, CL_ConstantVal list # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    (g:CL_ClassGen)
    (k:num)
    _
    _
    _ =
    CL_StateT_throw (CL_CheckError_internal (CL_Str "generated recursor: recursor list"))
End

Definition CL_classRecTysOk_FueledM_def:
  (CL_classRecTysOk_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_ClassGen -> num -> CL_RecShape list -> CL_ConstantVal list -> num list -> num -> (CL_CheckError, CL_ConstantVal list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (g:CL_ClassGen)
    (k:num)
    ((rc:CL_RecShape) :: (rcs:CL_RecShape list))
    ((cvRi:CL_ConstantVal) :: (cvs:CL_ConstantVal list))
    ((c:num) :: (cs:num list)) =
    CL_FueledM_bind (CL_classRecTyOk_FueledM ops fe g k rc cvRi c)
      (\(x:CL_ConstantVal).
         CL_FueledM_bind (CL_classRecTysOk_FueledM ops fe g k rcs cvs cs)
           (\(xs:CL_ConstantVal list). CL_FueledM_pure (x :: xs))) /\
  (CL_classRecTysOk_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_ClassGen -> num -> CL_RecShape list -> CL_ConstantVal list -> num list -> num -> (CL_CheckError, CL_ConstantVal list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (g:CL_ClassGen)
    (k:num)
    []
    _
    _ =
    CL_FueledM_pure [] /\
  (CL_classRecTysOk_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_ClassGen -> num -> CL_RecShape list -> CL_ConstantVal list -> num list -> num -> (CL_CheckError, CL_ConstantVal list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    (g:CL_ClassGen)
    (k:num)
    _
    _
    _ =
    CL_FueledM_throw (CL_CheckError_internal (CL_Str "generated recursor: recursor list"))
End

(* Lean: ConLeche.classRuleCheck  Kernel_Inductives_GenRec.lean:421 *)
Definition CL_classRuleCheck_CheckM_def:
  (CL_classRuleCheck_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_FEnv -> CL_ConstantVal -> num -> CL_Expr -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (feT:CL_FEnv)
    (feR:CL_FEnv)
    (cvR:CL_ConstantVal)
    (n:num)
    (gen:CL_Expr) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               CL_Except_bind (ops.inferType feR.env 0 gen) (\(xx:CL_Expr).
                               CL_Except_bind (CL_unwrapOr_CheckM (CL_Expr_stripLams n gen)
                                    (CL_CheckError_internal
                                       (I (CL_Str "generated recursor: a rule of ") ++
                                          CL_Name_render cvR.name ++
                                          I
                                            [CL_Char_ofNat 32;
                                             CL_Char_ofNat 105;
                                             CL_Char_ofNat 115;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 110;
                                             CL_Char_ofNat 111;
                                             CL_Char_ofNat 116;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 97;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 955;
                                             CL_Char_ofNat 45;
                                             CL_Char_ofNat 116;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 108;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 115;
                                             CL_Char_ofNat 99;
                                             CL_Char_ofNat 111;
                                             CL_Char_ofNat 112;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 111;
                                             CL_Char_ofNat 118;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 114;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 116;
                                             CL_Char_ofNat 104;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 114;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 99;
                                             CL_Char_ofNat 117;
                                             CL_Char_ofNat 114;
                                             CL_Char_ofNat 115;
                                             CL_Char_ofNat 111;
                                             CL_Char_ofNat 114;
                                             CL_Char_ofNat 39;
                                             CL_Char_ofNat 115;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 112;
                                             CL_Char_ofNat 114;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 102;
                                             CL_Char_ofNat 105;
                                             CL_Char_ofNat 120;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 97;
                                             CL_Char_ofNat 110;
                                             CL_Char_ofNat 100;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 116;
                                             CL_Char_ofNat 104;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 99;
                                             CL_Char_ofNat 111;
                                             CL_Char_ofNat 110;
                                             CL_Char_ofNat 115;
                                             CL_Char_ofNat 116;
                                             CL_Char_ofNat 114;
                                             CL_Char_ofNat 117;
                                             CL_Char_ofNat 99;
                                             CL_Char_ofNat 116;
                                             CL_Char_ofNat 111;
                                             CL_Char_ofNat 114;
                                             CL_Char_ofNat 39;
                                             CL_Char_ofNat 115;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 102;
                                             CL_Char_ofNat 105;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 108;
                                             CL_Char_ofNat 100;
                                             CL_Char_ofNat 115]))) (\(xx1:CL_Expr list # CL_Expr).
                               let ((rbs:CL_Expr list), _) = xx1 in
                               if EVERY (\(b:CL_Expr). CL_Expr_constsResolveF feT b) rbs then
                                 CL_Except_ok ()
                               else
                                 CL_Except_error
                                   (CL_unresolvedConstsError
                                      (I (CL_Str "the domains of a generated rule of ") ++
                                         CL_Name_render cvR.name)
                                      gen)))) in
                      if CL_Expr_constsResolveF feR gen then
                        xdo_jp ()
                      else
                        CL_Except_bind (CL_Except_error
                             (CL_unresolvedConstsError
                                (I (CL_Str "generated rule of ") ++ CL_Name_render cvR.name)
                                gen)) (\(xr2:unit).
                        xdo_jp xr2)) in
             if CL_Expr_allLevelParamsDefined cvR.levelParams gen then
               xdo_jp ()
             else
               CL_Except_bind (CL_Except_error
                    (CL_CheckError_internal
                       (I (CL_Str "generated recursor: a rule of ") ++ CL_Name_render cvR.name ++
                          I (CL_Str " names an undeclared universe parameter")))) (\(xr1:unit).
               xdo_jp xr1)) in
    if CL_Expr_looseBVarsBounded 0 gen /\ ~CL_Expr_hasFvar gen then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error
           (CL_CheckError_internal
              (I (CL_Str "generated recursor: a rule of ") ++ CL_Name_render cvR.name ++
                 I (CL_Str " is not closed")))) (\(xr:unit).
      xdo_jp xr)
End

Definition CL_classRuleCheck_CheckCM_def:
  (CL_classRuleCheck_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_FEnv -> CL_ConstantVal -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (feT:CL_FEnv)
    (feR:CL_FEnv)
    (cvR:CL_ConstantVal)
    (n:num)
    (gen:CL_Expr) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               CL_StateT_bind (ops.inferType feR.env 0 gen) (\(xx:CL_Expr).
                               CL_StateT_bind (CL_unwrapOr (CL_Expr_stripLams n gen)
                                    (CL_CheckError_internal
                                       (I (CL_Str "generated recursor: a rule of ") ++
                                          CL_Name_render cvR.name ++
                                          I
                                            [CL_Char_ofNat 32;
                                             CL_Char_ofNat 105;
                                             CL_Char_ofNat 115;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 110;
                                             CL_Char_ofNat 111;
                                             CL_Char_ofNat 116;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 97;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 955;
                                             CL_Char_ofNat 45;
                                             CL_Char_ofNat 116;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 108;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 115;
                                             CL_Char_ofNat 99;
                                             CL_Char_ofNat 111;
                                             CL_Char_ofNat 112;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 111;
                                             CL_Char_ofNat 118;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 114;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 116;
                                             CL_Char_ofNat 104;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 114;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 99;
                                             CL_Char_ofNat 117;
                                             CL_Char_ofNat 114;
                                             CL_Char_ofNat 115;
                                             CL_Char_ofNat 111;
                                             CL_Char_ofNat 114;
                                             CL_Char_ofNat 39;
                                             CL_Char_ofNat 115;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 112;
                                             CL_Char_ofNat 114;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 102;
                                             CL_Char_ofNat 105;
                                             CL_Char_ofNat 120;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 97;
                                             CL_Char_ofNat 110;
                                             CL_Char_ofNat 100;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 116;
                                             CL_Char_ofNat 104;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 99;
                                             CL_Char_ofNat 111;
                                             CL_Char_ofNat 110;
                                             CL_Char_ofNat 115;
                                             CL_Char_ofNat 116;
                                             CL_Char_ofNat 114;
                                             CL_Char_ofNat 117;
                                             CL_Char_ofNat 99;
                                             CL_Char_ofNat 116;
                                             CL_Char_ofNat 111;
                                             CL_Char_ofNat 114;
                                             CL_Char_ofNat 39;
                                             CL_Char_ofNat 115;
                                             CL_Char_ofNat 32;
                                             CL_Char_ofNat 102;
                                             CL_Char_ofNat 105;
                                             CL_Char_ofNat 101;
                                             CL_Char_ofNat 108;
                                             CL_Char_ofNat 100;
                                             CL_Char_ofNat 115]))) (\(xx1:CL_Expr list # CL_Expr).
                               let ((rbs:CL_Expr list), _) = xx1 in
                               if EVERY (\(b:CL_Expr). CL_Expr_constsResolveF feT b) rbs then
                                 CL_StateT_pure ()
                               else
                                 CL_StateT_throw
                                   (CL_unresolvedConstsError
                                      (I (CL_Str "the domains of a generated rule of ") ++
                                         CL_Name_render cvR.name)
                                      gen)))) in
                      if CL_Expr_constsResolveF feR gen then
                        xdo_jp ()
                      else
                        CL_StateT_bind (CL_StateT_throw
                             (CL_unresolvedConstsError
                                (I (CL_Str "generated rule of ") ++ CL_Name_render cvR.name)
                                gen)) (\(xr2:unit).
                        xdo_jp xr2)) in
             if CL_Expr_allLevelParamsDefined cvR.levelParams gen then
               xdo_jp ()
             else
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_internal
                       (I (CL_Str "generated recursor: a rule of ") ++ CL_Name_render cvR.name ++
                          I (CL_Str " names an undeclared universe parameter")))) (\(xr1:unit).
               xdo_jp xr1)) in
    if CL_Expr_looseBVarsBounded 0 gen /\ ~CL_Expr_hasFvar gen then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_internal
              (I (CL_Str "generated recursor: a rule of ") ++ CL_Name_render cvR.name ++
                 I (CL_Str " is not closed")))) (\(xr:unit).
      xdo_jp xr)
End

Definition CL_classRuleCheck_FueledM_def:
  (CL_classRuleCheck_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_FEnv -> CL_ConstantVal -> num -> CL_Expr -> num -> (CL_CheckError, unit) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (feT:CL_FEnv)
    (feR:CL_FEnv)
    (cvR:CL_ConstantVal)
    (n:num)
    (gen:CL_Expr) =
    let xdo_jp = (\(xr:unit).
             let xdo_jp = (\(xr1:unit).
                      let xdo_jp = (\(xr2:unit).
                               CL_FueledM_bind (ops.inferType feR.env 0 gen)
                                 (\(xx:CL_Expr).
                                    CL_FueledM_bind
                                      (CL_unwrapOr_FueledM (CL_Expr_stripLams n gen)
                                         (CL_CheckError_internal
                                            (I (CL_Str "generated recursor: a rule of ") ++
                                               CL_Name_render cvR.name ++
                                               I
                                                 [CL_Char_ofNat 32;
                                                  CL_Char_ofNat 105;
                                                  CL_Char_ofNat 115;
                                                  CL_Char_ofNat 32;
                                                  CL_Char_ofNat 110;
                                                  CL_Char_ofNat 111;
                                                  CL_Char_ofNat 116;
                                                  CL_Char_ofNat 32;
                                                  CL_Char_ofNat 97;
                                                  CL_Char_ofNat 32;
                                                  CL_Char_ofNat 955;
                                                  CL_Char_ofNat 45;
                                                  CL_Char_ofNat 116;
                                                  CL_Char_ofNat 101;
                                                  CL_Char_ofNat 108;
                                                  CL_Char_ofNat 101;
                                                  CL_Char_ofNat 115;
                                                  CL_Char_ofNat 99;
                                                  CL_Char_ofNat 111;
                                                  CL_Char_ofNat 112;
                                                  CL_Char_ofNat 101;
                                                  CL_Char_ofNat 32;
                                                  CL_Char_ofNat 111;
                                                  CL_Char_ofNat 118;
                                                  CL_Char_ofNat 101;
                                                  CL_Char_ofNat 114;
                                                  CL_Char_ofNat 32;
                                                  CL_Char_ofNat 116;
                                                  CL_Char_ofNat 104;
                                                  CL_Char_ofNat 101;
                                                  CL_Char_ofNat 32;
                                                  CL_Char_ofNat 114;
                                                  CL_Char_ofNat 101;
                                                  CL_Char_ofNat 99;
                                                  CL_Char_ofNat 117;
                                                  CL_Char_ofNat 114;
                                                  CL_Char_ofNat 115;
                                                  CL_Char_ofNat 111;
                                                  CL_Char_ofNat 114;
                                                  CL_Char_ofNat 39;
                                                  CL_Char_ofNat 115;
                                                  CL_Char_ofNat 32;
                                                  CL_Char_ofNat 112;
                                                  CL_Char_ofNat 114;
                                                  CL_Char_ofNat 101;
                                                  CL_Char_ofNat 102;
                                                  CL_Char_ofNat 105;
                                                  CL_Char_ofNat 120;
                                                  CL_Char_ofNat 32;
                                                  CL_Char_ofNat 97;
                                                  CL_Char_ofNat 110;
                                                  CL_Char_ofNat 100;
                                                  CL_Char_ofNat 32;
                                                  CL_Char_ofNat 116;
                                                  CL_Char_ofNat 104;
                                                  CL_Char_ofNat 101;
                                                  CL_Char_ofNat 32;
                                                  CL_Char_ofNat 99;
                                                  CL_Char_ofNat 111;
                                                  CL_Char_ofNat 110;
                                                  CL_Char_ofNat 115;
                                                  CL_Char_ofNat 116;
                                                  CL_Char_ofNat 114;
                                                  CL_Char_ofNat 117;
                                                  CL_Char_ofNat 99;
                                                  CL_Char_ofNat 116;
                                                  CL_Char_ofNat 111;
                                                  CL_Char_ofNat 114;
                                                  CL_Char_ofNat 39;
                                                  CL_Char_ofNat 115;
                                                  CL_Char_ofNat 32;
                                                  CL_Char_ofNat 102;
                                                  CL_Char_ofNat 105;
                                                  CL_Char_ofNat 101;
                                                  CL_Char_ofNat 108;
                                                  CL_Char_ofNat 100;
                                                  CL_Char_ofNat 115])))
                                      (\(xx1:CL_Expr list # CL_Expr).
                                         let ((rbs:CL_Expr list), _) = xx1 in
                                         if EVERY (\(b:CL_Expr). CL_Expr_constsResolveF feT b) rbs then
                                           CL_FueledM_pure ()
                                         else
                                           CL_FueledM_throw
                                             (CL_unresolvedConstsError
                                                (I (CL_Str "the domains of a generated rule of ") ++
                                                   CL_Name_render cvR.name)
                                                gen)))) in
                      if CL_Expr_constsResolveF feR gen then
                        xdo_jp ()
                      else
                        CL_FueledM_bind
                          (CL_FueledM_throw
                             (CL_unresolvedConstsError
                                (I (CL_Str "generated rule of ") ++ CL_Name_render cvR.name)
                                gen))
                          (\(xr2:unit). xdo_jp xr2)) in
             if CL_Expr_allLevelParamsDefined cvR.levelParams gen then
               xdo_jp ()
             else
               CL_FueledM_bind
                 (CL_FueledM_throw
                    (CL_CheckError_internal
                       (I (CL_Str "generated recursor: a rule of ") ++ CL_Name_render cvR.name ++
                          I (CL_Str " names an undeclared universe parameter"))))
                 (\(xr1:unit). xdo_jp xr1)) in
    if CL_Expr_looseBVarsBounded 0 gen /\ ~CL_Expr_hasFvar gen then
      xdo_jp ()
    else
      CL_FueledM_bind
        (CL_FueledM_throw
           (CL_CheckError_internal
              (I (CL_Str "generated recursor: a rule of ") ++ CL_Name_render cvR.name ++
                 I (CL_Str " is not closed"))))
        (\(xr:unit). xdo_jp xr)
End

(* Lean: ConLeche.classRuleOk  Kernel_Inductives_GenRec.lean:442 *)
Definition CL_classRuleOk_CheckM_def:
  (CL_classRuleOk_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_FEnv -> CL_ConstantVal -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (feT:CL_FEnv)
    (feR:CL_FEnv)
    (cvR:CL_ConstantVal)
    (n:num)
    (gen:CL_Expr) =
    CL_Except_bind (CL_classRuleCheck_CheckM ops feT feR cvR n gen) (\(xr:unit). CL_Except_ok gen)
End

Definition CL_classRuleOk_CheckCM_def:
  (CL_classRuleOk_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_FEnv -> CL_ConstantVal -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (feT:CL_FEnv)
    (feR:CL_FEnv)
    (cvR:CL_ConstantVal)
    (n:num)
    (gen:CL_Expr) =
    CL_StateT_bind (CL_classRuleCheck_CheckCM ops feT feR cvR n gen) (\(xr:unit). CL_StateT_pure gen)
End

Definition CL_classRuleOk_FueledM_def:
  (CL_classRuleOk_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_FEnv -> CL_ConstantVal -> num -> CL_Expr -> num -> (CL_CheckError, CL_Expr) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (feT:CL_FEnv)
    (feR:CL_FEnv)
    (cvR:CL_ConstantVal)
    (n:num)
    (gen:CL_Expr) =
    CL_FueledM_bind (CL_classRuleCheck_FueledM ops feT feR cvR n gen) (\(xr:unit). CL_FueledM_pure gen)
End

(* Lean: ConLeche.classRulesOk  Kernel_Inductives_GenRec.lean:449 *)
Definition CL_classRulesOk_CheckM_def:
  (CL_classRulesOk_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_FEnv -> CL_ClassGen -> (num -> CL_Name option) -> CL_ConstantVal -> num -> CL_ClassCtor list -> (CL_CheckError, CL_Expr list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (feT:CL_FEnv)
    (feR:CL_FEnv)
    (g:CL_ClassGen)
    (recOf:num -> CL_Name option)
    (cvR:CL_ConstantVal)
    (c:num)
    [] =
    CL_Except_ok [] /\
  (CL_classRulesOk_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_FEnv -> CL_ClassGen -> (num -> CL_Name option) -> CL_ConstantVal -> num -> CL_ClassCtor list -> (CL_CheckError, CL_Expr list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (feT:CL_FEnv)
    (feR:CL_FEnv)
    (g:CL_ClassGen)
    (recOf:num -> CL_Name option)
    (cvR:CL_ConstantVal)
    (c:num)
    ((x:CL_ClassCtor) :: (xs:CL_ClassCtor list)) =
    CL_Except_bind (CL_unwrapOr_CheckM (CL_classGenRule g recOf (MAP CL_Level_param cvR.levelParams) c x)
         (CL_CheckError_invalid
            (I (CL_Str "generated recursor: the rule of ") ++ CL_Name_render x.cv.name ++
               I (CL_Str " calls a class whose recursor the stream omits (official: unknown constant)")))) (\(gen:CL_Expr).
    CL_Except_bind (CL_classRuleOk_CheckM ops feT feR cvR (g.nP + LENGTH g.slots + x.nF) gen) (\(r:CL_Expr).
    CL_Except_bind (CL_classRulesOk_CheckM ops feT feR g recOf cvR c xs) (\(rs:CL_Expr list).
    CL_Except_ok (r :: rs))))
End

Definition CL_classRulesOk_CheckCM_def:
  (CL_classRulesOk_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_FEnv -> CL_ClassGen -> (num -> CL_Name option) -> CL_ConstantVal -> num -> CL_ClassCtor list -> CL_Cached_CState -> (CL_CheckError, CL_Expr list # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (feT:CL_FEnv)
    (feR:CL_FEnv)
    (g:CL_ClassGen)
    (recOf:num -> CL_Name option)
    (cvR:CL_ConstantVal)
    (c:num)
    [] =
    CL_StateT_pure [] /\
  (CL_classRulesOk_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_FEnv -> CL_ClassGen -> (num -> CL_Name option) -> CL_ConstantVal -> num -> CL_ClassCtor list -> CL_Cached_CState -> (CL_CheckError, CL_Expr list # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (feT:CL_FEnv)
    (feR:CL_FEnv)
    (g:CL_ClassGen)
    (recOf:num -> CL_Name option)
    (cvR:CL_ConstantVal)
    (c:num)
    ((x:CL_ClassCtor) :: (xs:CL_ClassCtor list)) =
    CL_StateT_bind (CL_unwrapOr (CL_classGenRule g recOf (MAP CL_Level_param cvR.levelParams) c x)
         (CL_CheckError_invalid
            (I (CL_Str "generated recursor: the rule of ") ++ CL_Name_render x.cv.name ++
               I (CL_Str " calls a class whose recursor the stream omits (official: unknown constant)")))) (\(gen:CL_Expr).
    CL_StateT_bind (CL_classRuleOk_CheckCM ops feT feR cvR (g.nP + LENGTH g.slots + x.nF) gen) (\(r:CL_Expr).
    CL_StateT_bind (CL_classRulesOk_CheckCM ops feT feR g recOf cvR c xs) (\(rs:CL_Expr list).
    CL_StateT_pure (r :: rs))))
End

Definition CL_classRulesOk_FueledM_def:
  (CL_classRulesOk_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_FEnv -> CL_ClassGen -> (num -> CL_Name option) -> CL_ConstantVal -> num -> CL_ClassCtor list -> num -> (CL_CheckError, CL_Expr list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (feT:CL_FEnv)
    (feR:CL_FEnv)
    (g:CL_ClassGen)
    (recOf:num -> CL_Name option)
    (cvR:CL_ConstantVal)
    (c:num)
    [] =
    CL_FueledM_pure [] /\
  (CL_classRulesOk_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_FEnv -> CL_ClassGen -> (num -> CL_Name option) -> CL_ConstantVal -> num -> CL_ClassCtor list -> num -> (CL_CheckError, CL_Expr list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (feT:CL_FEnv)
    (feR:CL_FEnv)
    (g:CL_ClassGen)
    (recOf:num -> CL_Name option)
    (cvR:CL_ConstantVal)
    (c:num)
    ((x:CL_ClassCtor) :: (xs:CL_ClassCtor list)) =
    CL_FueledM_bind
      (CL_unwrapOr_FueledM (CL_classGenRule g recOf (MAP CL_Level_param cvR.levelParams) c x)
         (CL_CheckError_invalid
            (I (CL_Str "generated recursor: the rule of ") ++ CL_Name_render x.cv.name ++
               I (CL_Str " calls a class whose recursor the stream omits (official: unknown constant)"))))
      (\(gen:CL_Expr).
         CL_FueledM_bind (CL_classRuleOk_FueledM ops feT feR cvR (g.nP + LENGTH g.slots + x.nF) gen)
           (\(r:CL_Expr).
              CL_FueledM_bind (CL_classRulesOk_FueledM ops feT feR g recOf cvR c xs)
                (\(rs:CL_Expr list). CL_FueledM_pure (r :: rs))))
End

(* Lean: ConLeche.classRecsRulesOk  Kernel_Inductives_GenRec.lean:462 *)
Definition CL_classRecsRulesOk_CheckM_def:
  (CL_classRecsRulesOk_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_FEnv -> CL_ClassGen -> (num -> CL_Name option) -> CL_ConstantVal list -> num list -> (CL_CheckError, (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (feT:CL_FEnv)
    (feR:CL_FEnv)
    (g:CL_ClassGen)
    (recOf:num -> CL_Name option)
    ((cvG:CL_ConstantVal) :: (cvs:CL_ConstantVal list))
    ((c:num) :: (cs:num list)) =
    CL_Except_bind (CL_classRulesOk_CheckM ops feT feR g recOf cvG c (CL_List_getD g.ctors c [])) (\(rhss:CL_Expr list).
    CL_Except_bind (CL_classRecsRulesOk_CheckM ops feT feR g recOf cvs cs) (\(xs:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
    CL_Except_ok ((cvG, (CL_List_getD g.cls c CL_instInhabitedTargetMajor, rhss)) :: xs))) /\
  (CL_classRecsRulesOk_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_FEnv -> CL_ClassGen -> (num -> CL_Name option) -> CL_ConstantVal list -> num list -> (CL_CheckError, (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (feT:CL_FEnv)
    (feR:CL_FEnv)
    (g:CL_ClassGen)
    (recOf:num -> CL_Name option)
    _
    _ =
    CL_Except_ok []
End

Definition CL_classRecsRulesOk_CheckCM_def:
  (CL_classRecsRulesOk_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_FEnv -> CL_ClassGen -> (num -> CL_Name option) -> CL_ConstantVal list -> num list -> CL_Cached_CState -> (CL_CheckError, (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (feT:CL_FEnv)
    (feR:CL_FEnv)
    (g:CL_ClassGen)
    (recOf:num -> CL_Name option)
    ((cvG:CL_ConstantVal) :: (cvs:CL_ConstantVal list))
    ((c:num) :: (cs:num list)) =
    CL_StateT_bind (CL_classRulesOk_CheckCM ops feT feR g recOf cvG c (CL_List_getD g.ctors c [])) (\(rhss:CL_Expr list).
    CL_StateT_bind (CL_classRecsRulesOk_CheckCM ops feT feR g recOf cvs cs) (\(xs:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
    CL_StateT_pure ((cvG, (CL_List_getD g.cls c CL_instInhabitedTargetMajor, rhss)) :: xs))) /\
  (CL_classRecsRulesOk_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_FEnv -> CL_ClassGen -> (num -> CL_Name option) -> CL_ConstantVal list -> num list -> CL_Cached_CState -> (CL_CheckError, (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (feT:CL_FEnv)
    (feR:CL_FEnv)
    (g:CL_ClassGen)
    (recOf:num -> CL_Name option)
    _
    _ =
    CL_StateT_pure []
End

Definition CL_classRecsRulesOk_FueledM_def:
  (CL_classRecsRulesOk_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_FEnv -> CL_ClassGen -> (num -> CL_Name option) -> CL_ConstantVal list -> num list -> num -> (CL_CheckError, (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (feT:CL_FEnv)
    (feR:CL_FEnv)
    (g:CL_ClassGen)
    (recOf:num -> CL_Name option)
    ((cvG:CL_ConstantVal) :: (cvs:CL_ConstantVal list))
    ((c:num) :: (cs:num list)) =
    CL_FueledM_bind (CL_classRulesOk_FueledM ops feT feR g recOf cvG c (CL_List_getD g.ctors c []))
      (\(rhss:CL_Expr list).
         CL_FueledM_bind (CL_classRecsRulesOk_FueledM ops feT feR g recOf cvs cs)
           (\(xs:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list).
              CL_FueledM_pure ((cvG, (CL_List_getD g.cls c CL_instInhabitedTargetMajor, rhss)) :: xs))) /\
  (CL_classRecsRulesOk_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_FEnv -> CL_ClassGen -> (num -> CL_Name option) -> CL_ConstantVal list -> num list -> num -> (CL_CheckError, (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (feT:CL_FEnv)
    (feR:CL_FEnv)
    (g:CL_ClassGen)
    (recOf:num -> CL_Name option)
    _
    _ =
    CL_FueledM_pure []
End

(* Lean: ConLeche.classStreamRecs  Kernel_Inductives_GenRec.lean:473 *)
Definition CL_classStreamRecs_CheckM_def:
  (CL_classStreamRecs_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_RecShape list -> (CL_CheckError, CL_ConstantVal list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    [] =
    CL_Except_ok [] /\
  (CL_classStreamRecs_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_RecShape list -> (CL_CheckError, CL_ConstantVal list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    ((rc:CL_RecShape) :: (rcs:CL_RecShape list)) =
    CL_Except_bind (CL_checkConstantValF_CheckM ops fe rc.cvR F F F) (\(xr:unit).
    CL_Except_bind (CL_classStreamRecs_CheckM ops fe rcs) (\(cvs:CL_ConstantVal list).
    CL_Except_ok (rc.cvR :: cvs)))
End

Definition CL_classStreamRecs_CheckCM_def:
  (CL_classStreamRecs_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_RecShape list -> CL_Cached_CState -> (CL_CheckError, CL_ConstantVal list # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    [] =
    CL_StateT_pure [] /\
  (CL_classStreamRecs_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_RecShape list -> CL_Cached_CState -> (CL_CheckError, CL_ConstantVal list # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe:CL_FEnv)
    ((rc:CL_RecShape) :: (rcs:CL_RecShape list)) =
    CL_StateT_bind (CL_checkConstantValF_CheckCM ops fe rc.cvR F F F) (\(xr:unit).
    CL_StateT_bind (CL_classStreamRecs_CheckCM ops fe rcs) (\(cvs:CL_ConstantVal list).
    CL_StateT_pure (rc.cvR :: cvs)))
End

Definition CL_classStreamRecs_FueledM_def:
  (CL_classStreamRecs_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_RecShape list -> num -> (CL_CheckError, CL_ConstantVal list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    [] =
    CL_FueledM_pure [] /\
  (CL_classStreamRecs_FueledM : CL_CheckerOps_FueledM -> CL_FEnv -> CL_RecShape list -> num -> (CL_CheckError, CL_ConstantVal list) CL_Except)
    (ops:CL_CheckerOps_FueledM)
    (fe:CL_FEnv)
    ((rc:CL_RecShape) :: (rcs:CL_RecShape list)) =
    CL_FueledM_bind (CL_checkConstantValF_FueledM ops fe rc.cvR F F F)
      (\(xr:unit).
         CL_FueledM_bind (CL_classStreamRecs_FueledM ops fe rcs)
           (\(cvs:CL_ConstantVal list). CL_FueledM_pure (rc.cvR :: cvs)))
End

(* Lean: ConLeche.classKeyCanon  Kernel_Inductives_GenRec.lean:483 *)
Definition CL_classKeyCanon_def:
  (CL_classKeyCanon : CL_Expr list -> CL_ClassKey -> CL_ClassKey) (params:CL_Expr list) (k:CL_ClassKey) =
    (<| ind := k.ind ; lvls := k.lvls ; ds := MAP (CL_targetCanonParams params) k.ds |> : CL_ClassKey)
End

(* Lean: ConLeche.classSeeds  Kernel_Inductives_GenRec.lean:496 *)
Definition CL_classSeeds_def:
  (CL_classSeeds : CL_NestCtx -> CL_Expr list -> CL_TargetMajor list -> (CL_NestKey # num) list)
    (ctx:CL_NestCtx)
    (holes:CL_Expr list)
    (Ms:CL_TargetMajor list) =
    CL_List_filterMap
      (\(M:CL_TargetMajor).
         if IS_NONE M.member then SOME (CL_nestSeedOf ctx holes M.ind M.lvls M.ds M.nPc) else NONE)
      Ms
End

(* Lean: ConLeche.classKeyOf  Kernel_Inductives_GenRec.lean:503 *)
Definition CL_classKeyOf_CheckM_def:
  (CL_classKeyOf_CheckM : num -> CL_Expr list -> CL_ClassKey -> (CL_CheckError, CL_ClassKey) CL_Except)
    (nP:num)
    (params:CL_Expr list)
    (k:CL_ClassKey) =
    let k1 = CL_classKeyCanon params k in
    let xdo_jp = (\(xr:unit). CL_Except_ok k1) in
    if EVERY (\(x:CL_Expr). CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= nP) k1.ds then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error
           (CL_CheckError_invalid
              (CL_Str "target rec: the major's parameters mention more than the recursor's parameters"))) (\(xr:unit).
      xdo_jp xr)
End

Definition CL_classKeyOf_CheckCM_def:
  (CL_classKeyOf_CheckCM : num -> CL_Expr list -> CL_ClassKey -> CL_Cached_CState -> (CL_CheckError, CL_ClassKey # CL_Cached_CState) CL_Except)
    (nP:num)
    (params:CL_Expr list)
    (k:CL_ClassKey) =
    let k1 = CL_classKeyCanon params k in
    let xdo_jp = (\(xr:unit). CL_StateT_pure k1) in
    if EVERY (\(x:CL_Expr). CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= nP) k1.ds then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (CL_Str "target rec: the major's parameters mention more than the recursor's parameters"))) (\(xr:unit).
      xdo_jp xr)
End

Definition CL_classKeyOf_FueledM_def:
  (CL_classKeyOf_FueledM : num -> CL_Expr list -> CL_ClassKey -> num -> (CL_CheckError, CL_ClassKey) CL_Except)
    (nP:num)
    (params:CL_Expr list)
    (k:CL_ClassKey) =
    let k1 = CL_classKeyCanon params k in
    let xdo_jp = (\(xr:unit). CL_FueledM_pure k1) in
    if EVERY (\(x:CL_Expr). CL_Expr_bvarB x = 0 /\ CL_Expr_fvarB x <= nP) k1.ds then
      xdo_jp ()
    else
      CL_FueledM_bind
        (CL_FueledM_throw
           (CL_CheckError_invalid
              (CL_Str "target rec: the major's parameters mention more than the recursor's parameters")))
        (\(xr:unit). xdo_jp xr)
End

(* Lean: ConLeche.checkBlockClasses  Kernel_Inductives_GenRec.lean:516 *)
Definition CL_checkBlockClasses_CheckM_def:
  (CL_checkBlockClasses_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_BlockShape -> CL_Expr list -> (CL_CheckError, CL_ClassRead # CL_TargetMajor list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe1:CL_FEnv)
    (p:CL_BlockShape)
    (params:CL_Expr list) =
    CL_Except_bind (CL_unwrapOr_CheckM (CL_classRead p.nP (CL_classNPcOf p fe1) p.recs)
         (CL_CheckError_invalid
            (CL_Str
               "generated recursor: the recursor family is not of the generated shape (official: invalid recursor)"))) (\(rd:CL_ClassRead).
    CL_Except_bind (CL_List_mapM_exc (CL_classKeyOf_CheckM p.nP params) (CL_ClassRead_classes rd)) (\(keys:CL_ClassKey list).
    CL_Except_bind (CL_classMajors_CheckM ops fe1 p params keys) (\(Ms:CL_TargetMajor list).
    let xdo_jp = (\(xr:unit). CL_Except_ok (rd, Ms)) in
    if EVERY (\(t:num). LENGTH (FILTER (\(x:CL_TargetMajor). x.member = SOME t) Ms) = 1)
         (COUNT_LIST (CL_BlockShape_k p)) then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error
           (CL_CheckError_invalid
              (CL_Str
                 "generated recursor: the recursor family does not have exactly one class per member (official: invalid recursor)"))) (\(xr:unit).
      xdo_jp xr))))
End

Definition CL_checkBlockClasses_CheckCM_def:
  (CL_checkBlockClasses_CheckCM : CL_CheckerOps -> CL_FEnv -> CL_BlockShape -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, (CL_ClassRead # CL_TargetMajor list) # CL_Cached_CState) CL_Except)
    (ops:CL_CheckerOps)
    (fe1:CL_FEnv)
    (p:CL_BlockShape)
    (params:CL_Expr list) =
    CL_StateT_bind (CL_unwrapOr (CL_classRead p.nP (CL_classNPcOf p fe1) p.recs)
         (CL_CheckError_invalid
            (CL_Str
               "generated recursor: the recursor family is not of the generated shape (official: invalid recursor)"))) (\(rd:CL_ClassRead).
    CL_StateT_bind (CL_List_mapM_st (CL_classKeyOf_CheckCM p.nP params) (CL_ClassRead_classes rd)) (\(keys:CL_ClassKey list).
    CL_StateT_bind (CL_classMajors_CheckCM ops fe1 p params keys) (\(Ms:CL_TargetMajor list).
    let xdo_jp = (\(xr:unit). CL_StateT_pure (rd, Ms)) in
    if EVERY (\(t:num). LENGTH (FILTER (\(x:CL_TargetMajor). x.member = SOME t) Ms) = 1)
         (COUNT_LIST (CL_BlockShape_k p)) then
      xdo_jp ()
    else
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid
              (CL_Str
                 "generated recursor: the recursor family does not have exactly one class per member (official: invalid recursor)"))) (\(xr:unit).
      xdo_jp xr))))
End

(* Lean: ConLeche.genRecCheck  Kernel_Inductives_GenRec.lean:543 *)
Definition CL_genRecCheck_CheckM_def:
  (CL_genRecCheck_CheckM : CL_CheckerOps_CheckM -> CL_FEnv -> CL_BlockShape -> bool -> CL_Expr list -> CL_NestCtorNf list -> CL_ClassRead -> CL_TargetMajor list -> CL_ConstantInfo list -> (CL_CheckError, (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list) CL_Except)
    (ops:CL_CheckerOps_CheckM)
    (fe:CL_FEnv)
    (p:CL_BlockShape)
    (nestedBit:bool)
    (params:CL_Expr list)
    (tbl:CL_NestCtorNf list)
    (rd:CL_ClassRead)
    (Ms:CL_TargetMajor list)
    (block:CL_ConstantInfo list) =
    CL_Except_bind (CL_targetRecPins_CheckM p block) (\(xr:unit).
    CL_Except_bind (CL_classStreamRecs_CheckM ops fe p.recs) (\(cvRis:CL_ConstantVal list).
    let xdo_jp = (\(xr1:unit).
             let xdo_jp = (\(xr2:unit).
                      let formerTys = MAP (\(x:CL_ConstantVal). x.type) (CL_BlockShape_formers p) in
                      CL_Except_bind (CL_classesNfs_CheckM ops fe.env p formerTys tbl Ms) (\(Ms1:CL_TargetMajor list).
                      CL_Except_bind (CL_classesCtors_CheckM ops fe.env p formerTys rd Ms1 0 Ms1) (\(ctors:CL_ClassCtor list list).
                      let xdo_jp = (\(xr3:unit).
                               CL_Except_bind (CL_List_mapM_exc (CL_classFormerTy_CheckM ops fe (CL_BlockShape_formers p))
                                    Ms1) (\(formerTysC:CL_Expr list).
                               let elim = CL_structElimLevel p.elim p.large in
                               let g0 = (<| nP := p.nP ; params := params ; cls := Ms1 ; formerTys := formerTysC ; slots := rd.slots ; ctors := ctors ; elim := elim ; pre := [] |> : CL_ClassGen) in
                               CL_Except_bind (CL_unwrapOr_CheckM (CL_ClassGen_prefixBinders g0)
                                    (CL_CheckError_internal (CL_Str "generated recursor: recursor prefix"))) (\(pre:CL_Expr list).
                               let g = (<| nP := g0.nP ; params := g0.params ; cls := g0.cls ; formerTys := g0.formerTys ; slots := g0.slots ; ctors := g0.ctors ; elim := g0.elim ; pre := pre |> : CL_ClassGen) in
                               CL_Except_bind (CL_classRecTysOk_CheckM ops fe g (CL_BlockShape_k p) p.recs cvRis rd.recCls) (\(cvGs:CL_ConstantVal list).
                               CL_classRecsRulesOk_CheckM ops fe (CL_classFeR p Ms1 cvGs rd.recCls fe) g
                                 (CL_classRecOf rd.recCls cvGs)
                                 cvGs
                                 rd.recCls)))) in
                      if LENGTH (FILTER CL_ClassSlot_isMinor rd.slots) = SUM (MAP (\x. LENGTH x) ctors) then
                        xdo_jp ()
                      else
                        CL_Except_bind (CL_Except_error
                             (CL_CheckError_invalid
                                (CL_Str
                                   "generated recursor: the recursors' prefix has a minor premise for no constructor of a class (official: invalid recursor)"))) (\(xr3:unit).
                        xdo_jp xr3)))) in
             if p.large /\
                ~CL_blockLargeElimAllowed p (nestedBit \/ EXISTS (\(x:CL_TargetMajor). IS_NONE x.member) Ms) then
               CL_Except_bind (CL_Except_error
                    (CL_CheckError_invalid
                       (CL_Str
                          "generated recursor: large eliminator on a block whose sort may be Prop (official: elim_only_at_universe_zero)"))) (\(xr2:unit).
               xdo_jp xr2)
             else
               xdo_jp ()) in
    if 0 < CL_BlockShape_k p then
      xdo_jp ()
    else
      CL_Except_bind (CL_Except_error (CL_CheckError_invalid (CL_Str "generated recursor: the block declares no family"))) (\(xr1:unit).
      xdo_jp xr1)))
End
