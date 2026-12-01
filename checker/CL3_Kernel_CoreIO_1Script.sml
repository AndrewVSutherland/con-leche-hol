Theory CL3_Kernel_CoreIO_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Env CLT3_Kernel_Error CLT_Kernel_Env
  CLT_Kernel_Expr CL_T3TeleS CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple CL3_Kernel_Core_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.coreKnotIO  Kernel_CoreIO.lean:44 *)
Definition CL_coreKnotIO_CheckM_def:
  (CL_coreKnotIO_CheckM : CL_CheckMode -> bool -> CL_Env -> num -> CL_CoreFns_CheckM) (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    0 =
    <| whnfCore := (\(x:bool) (x1:num) (x2:CL_Expr).
                    CL_Except_error (CL_CheckError_internal (CL_Str "fuel exhausted: whnfCore"))) ;
       whnf := (\(x:num) (x1:CL_Expr).
                CL_Except_error (CL_CheckError_internal (CL_Str "fuel exhausted: whnf"))) ;
       infer := (\(x:num) (x1:CL_Expr).
                 CL_Except_error (CL_CheckError_internal (CL_Str "fuel exhausted: infer"))) ;
       defeq := (\(x:num) (x1:CL_Expr) (x2:CL_Expr).
                 CL_Except_error (CL_CheckError_internal (CL_Str "fuel exhausted: defeq"))) ;
       defeqE := (\(x:num) (x1:CL_Expr) (x2:CL_Expr).
                  CL_Except_error (CL_CheckError_internal (CL_Str "fuel exhausted: defeq"))) ;
       inferIO := (\(x:num) (x1:CL_Expr).
                   CL_Except_error (CL_CheckError_internal (CL_Str "fuel exhausted: infer"))) |> /\
  (CL_coreKnotIO_CheckM : CL_CheckMode -> bool -> CL_Env -> num -> CL_CoreFns_CheckM) (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (SUC (fuel:num)) =
    <| whnfCore := (CL_coreKnot_CheckM mode eager env (\x. x) (fuel + 1)).whnfCore ;
       whnf := (CL_coreKnot_CheckM mode eager env (\x. x) (fuel + 1)).whnf ;
       infer := (\(d:num) (e:CL_Expr).
                 CL_inferBodyIO_CheckM (CL_coreKnotIO_CheckM mode eager env fuel) env d e) ;
       defeq := (CL_coreKnot_CheckM mode eager env (\x. x) (fuel + 1)).defeq ;
       defeqE := (CL_coreKnot_CheckM mode eager env (\x. x) (fuel + 1)).defeqE ;
       inferIO := (\(d:num) (e:CL_Expr).
                   CL_inferBodyIO_CheckM (CL_coreKnotIO_CheckM mode eager env fuel) env d e) |>
End

(* Lean: ConLeche.pureFnsIO  Kernel_CoreIO.lean:68 *)
Definition CL_pureFnsIO_def:
  (CL_pureFnsIO : CL_CheckMode -> bool -> CL_Env -> num -> CL_CoreFns_CheckM) (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env) =
    CL_coreKnotIO_CheckM mode eager env
End

(* Lean: ConLeche.inferTypeCoreIO  Kernel_CoreIO.lean:73 *)
Definition CL_inferTypeCoreIO_def:
  (CL_inferTypeCoreIO : CL_CheckMode -> bool -> CL_Env -> num -> num -> CL_Expr -> (CL_CheckError, CL_Expr) CL_Except)
    (mode:CL_CheckMode)
    (eager:bool)
    (env:CL_Env)
    (fuel:num)
    (depth:num)
    (e:CL_Expr) =
    (CL_pureFnsIO mode eager env fuel).infer depth e
End
