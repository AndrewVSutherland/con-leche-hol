Theory CL3_Kernel_Inductives_ClassRead_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_BlockShape
  CLT3_Kernel_Inductives_ClassRead CLT3_Kernel_Inductives_FieldTele CLT_Kernel_CoreDefs CLT_Kernel_Env
  CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM
  CL_T3Triple CL_Kernel_ExprOps_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.classReadMinor  Kernel_Inductives_ClassRead.lean:82 *)
Definition CL_classReadMinor_def:
  (CL_classReadMinor : num -> num list -> num -> CL_Expr -> CL_ClassSlot option) (nP:num) (motPos:num list)
    (d:num)
    (dom:CL_Expr) =
    let n = LENGTH (FST (CL_Expr_piBinders dom)) in
    case CL_openPisAtFvars n dom d of
      NONE => NONE
    | SOME xx =>
          (let ((fvs:CL_Expr list), (concl:CL_Expr)) = xx in
           case CL_Expr_getAppFn concl of
             CL_Expr_fvar p _ =>
                 (case CL_classOfMotiveVar nP motPos p of
                    NONE => NONE
                  | SOME c =>
                        (case CL_List_getLastQ (CL_Expr_getAppArgs concl) of
                           NONE => NONE
                         | SOME r =>
                               (case CL_Expr_getAppFn r of
                                  CL_Expr_const CC _ =>
                                      (let ihs = CL_List_filterMap
                                               (\(q:num).
                                                  case CL_Expr_getAppFn (CL_Expr_piResult (CL_Expr_fvarTypeD (CL_List_getD fvs q CL_instInhabitedExpr))) of
                                                    CL_Expr_fvar p' _ =>
                                                        (case CL_classOfMotiveVar nP motPos p' of
                                                           SOME (t:num) =>
                                                               (case CL_List_getLastQ (CL_Expr_getAppArgs (CL_Expr_piResult (CL_Expr_fvarTypeD (CL_List_getD fvs q CL_instInhabitedExpr)))) of
                                                                  SOME (a:CL_Expr) =>
                                                                      (case CL_Expr_getAppFn a of
                                                                         CL_Expr_fvar f _ =>
                                                                             (if d <= f then
                                                                                SOME (f - d, t)
                                                                              else
                                                                                NONE)
                                                                       | _ => NONE)
                                                                | NONE => NONE)
                                                         | NONE => NONE)
                                                  | _ => NONE)
                                               (COUNT_LIST (LENGTH fvs)) in
                                       SOME (CL_ClassSlot_minor c CC ihs))
                                | _ => NONE)))
           | _ => NONE)
End

(* Lean: ConLeche.classReadSlots  Kernel_Inductives_ClassRead.lean:107 *)
Definition CL_classReadSlots_def:
  (CL_classReadSlots : (CL_Name -> num) -> num -> num -> num list -> num -> CL_Expr -> CL_ClassSlot list option)
    (nPc:CL_Name -> num)
    (np:num)
    0
    _
    _
    _ =
    SOME [] /\
  (CL_classReadSlots : (CL_Name -> num) -> num -> num -> num list -> num -> CL_Expr -> CL_ClassSlot list option)
    (nPc:CL_Name -> num)
    (np:num)
    (SUC (n:num))
    (motPos:num list)
    (d:num)
    (CL_Expr_forallE dom body) =
    (let xdo_jp = (\(slot:CL_ClassSlot).
              let motPos' = (case slot of CL_ClassSlot_motive _ => motPos ++ [d - np] | _ => motPos) in
              case CL_classReadSlots nPc np n motPos' (d + 1) (CL_Expr_instantiate1 body (CL_Expr_fvar d dom) 0) of
                NONE => NONE
              | SOME rest => SOME (slot :: rest)) in
     case CL_Expr_piResult dom of
       CL_Expr_sort _ =>
           (let ((bs:CL_Expr list), _) = CL_Expr_piBinders dom in
            case CL_List_getLastQ bs of
              NONE => NONE
            | SOME mdom =>
                  (case CL_Expr_getAppFn mdom of
                     CL_Expr_const II us =>
                         (case SOME (CL_ClassSlot_motive (<| ind := II ; lvls := us ; ds := TAKE (nPc II) (CL_Expr_getAppArgs mdom) |> : CL_ClassKey)) of
                            NONE => NONE
                          | SOME slot => xdo_jp slot)
                   | _ => (case NONE of NONE => NONE | SOME slot => xdo_jp slot)))
     | _ => (case CL_classReadMinor np motPos d dom of NONE => NONE | SOME slot => xdo_jp slot)) /\
  (CL_classReadSlots : (CL_Name -> num) -> num -> num -> num list -> num -> CL_Expr -> CL_ClassSlot list option)
    (nPc:CL_Name -> num)
    (np:num)
    (SUC _)
    _
    _
    _ =
    NONE
End

(* Lean: ConLeche.classRead  Kernel_Inductives_ClassRead.lean:126 *)
Definition CL_classRead_def:
  (CL_classRead : num -> (CL_Name -> num) -> CL_RecShape list -> CL_ClassRead option) (nP:num)
    (nPc:CL_Name -> num)
    (recs:CL_RecShape list) =
    case CL_List_headQ recs of
      NONE => NONE
    | SOME rc0 =>
          (case CL_openPisAtFvars nP rc0.cvR.type 0 of
             NONE => NONE
           | SOME xx =>
                 (let (_, (body:CL_Expr)) = xx in
                  case CL_classReadSlots nPc nP (rc0.rP - nP) [] nP body of
                    NONE => NONE
                  | SOME slots =>
                        (let motPos = FILTER
                                 (\(s:num). case oEL s slots of SOME (CL_ClassSlot_motive _) => T | _ => F)
                                 (COUNT_LIST (LENGTH slots)) in
                         case CL_List_mapM_opt (\(rc:CL_RecShape). case CL_openPisAtFvars (rc.mI + 1) rc.cvR.type 0 of NONE => NONE | SOME xx1 => (let (_, (concl:CL_Expr)) = xx1 in case CL_Expr_getAppFn concl of CL_Expr_fvar p _ => CL_classOfMotiveVar nP motPos p | _ => NONE)) recs of
                           NONE => NONE
                         | SOME recCls => SOME (<| slots := slots ; recCls := recCls |> : CL_ClassRead))))
End
