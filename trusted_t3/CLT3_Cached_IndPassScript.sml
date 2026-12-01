Theory CLT3_Cached_IndPass
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Cached_CoreC CLT3_Cached_ExprOpsC CLT3_Cached_StateC CLT3_Kernel_Basis_Names CLT3_Kernel_CheckerBase CLT3_Kernel_Core CLT3_Kernel_CoreDefs CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_FEnv CLT3_Kernel_Level CLT3_Kernel_Name CLT3_Kernel_TrustAxioms CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.opSIxC  ConLeche/Cached/IndPass.lean:32-34 *)
Definition CL_Cached_opSIxC_def:
  CL_Cached_opSIxC mode (fe:CL_FEnv) d i = CL_Cached_ensureSortI mode fe F CL_checkFuel d i
End

(* Lean: ConLeche.Cached.unresolvedConstsErrorLC  ConLeche/Cached/IndPass.lean:23-30 *)
Definition CL_Cached_unresolvedConstsErrorLC_def:
  CL_Cached_unresolvedConstsErrorLC strOk where_ e =
    if ~strOk /\ FST (CL_Expr_hasStrLitGo FEMPTY e) then
      CL_CheckError_notImplemented (CL_Str "string literals before the String support declarations")
    else if CL_Expr_mentionsAnyConstC [CL_sorryAxName] e then
      CL_CheckError_notImplemented (I (CL_Str "use of the sorryAx axiom in ") ++ I where_)
    else
      CL_CheckError_invalid (I (CL_Str "unknown constant in ") ++ I where_)
End

(* Lean: ConLeche.Cached.checkConstantValC  ConLeche/Cached/IndPass.lean:36-63 *)
Definition CL_Cached_checkConstantValC_def:
  CL_Cached_checkConstantValC mode (fe:CL_FEnv) (cv:CL_ConstantVal) allowOp allowReduce allowSorry =
    let xdo_jp = (\xr.
             let xdo_jp = (\xr1.
                      let xdo_jp = (\xr2.
                               let xdo_jp = (\xr3.
                                        let xdo_jp = (\xr4.
                                                 let xdo_jp = (\xr5.
                                                          let xdo_jp = (\xr6.
                                                                   let xdo_jp = (\xr7.
                                                                            let xdo_jp = (\xr8.
                                                                                     let xdo_jp = (\xr9.
                                                                                              CL_StateT_bind (CL_Cached_inferI
                                                                                                   mode
                                                                                                   fe
                                                                                                   F
                                                                                                   CL_checkFuel
                                                                                                   F
                                                                                                   0
                                                                                                   cv.type) (\jsty.
                                                                                              CL_StateT_bind (CL_Cached_opSIxC
                                                                                                   mode
                                                                                                   fe
                                                                                                   0
                                                                                                   jsty) (\xu.
                                                                                              CL_StateT_pure
                                                                                                ()))) in
                                                                                     if CL_Cached_constsResolveFC
                                                                                          fe
                                                                                          cv.type then
                                                                                       xdo_jp ()
                                                                                     else
                                                                                       CL_StateT_bind (CL_StateT_throw
                                                                                            (CL_Cached_unresolvedConstsErrorLC
                                                                                               fe.strLit
                                                                                               (I
                                                                                                  (CL_Str
                                                                                                     "type of ") ++
                                                                                                  CL_Name_render
                                                                                                    cv.name)
                                                                                               cv.type)) (\xr9.
                                                                                       xdo_jp xr9)) in
                                                                            if CL_Expr_allLevelParamsDefinedC
                                                                                 cv.levelParams
                                                                                 cv.type then
                                                                              xdo_jp ()
                                                                            else
                                                                              CL_StateT_bind (CL_StateT_throw
                                                                                   (CL_CheckError_invalid
                                                                                      (I
                                                                                         (CL_Str
                                                                                            "undeclared universe parameter in type of ") ++
                                                                                         CL_Name_render
                                                                                           cv.name))) (\xr8.
                                                                              xdo_jp xr8)) in
                                                                   if CL_Expr_hasFvar cv.type then
                                                                     CL_StateT_bind (CL_StateT_throw
                                                                          (CL_CheckError_invalid
                                                                             (I
                                                                                (CL_Str
                                                                                   "unexpected free variable in type of ") ++
                                                                                CL_Name_render cv.name))) (\xr7.
                                                                     xdo_jp xr7)
                                                                   else
                                                                     xdo_jp ()) in
                                                          if CL_Expr_looseBVarsBounded 0 cv.type then
                                                            xdo_jp ()
                                                          else
                                                            CL_StateT_bind (CL_StateT_throw
                                                                 (CL_CheckError_invalid
                                                                    (I
                                                                       (CL_Str
                                                                          "loose bound variable in type of ") ++
                                                                       CL_Name_render cv.name))) (\xr6.
                                                            xdo_jp xr6)) in
                                                 if CL_Name_nodup cv.levelParams then
                                                   xdo_jp ()
                                                 else
                                                   CL_StateT_bind (CL_StateT_throw
                                                        (CL_CheckError_invalid
                                                           (I (CL_Str "duplicate universe parameters in ") ++
                                                              CL_Name_render cv.name))) (\xr5.
                                                   xdo_jp xr5)) in
                                        if CL_litShapeOk (CL_ConstantInfo_axiomInfo cv) then
                                          xdo_jp ()
                                        else
                                          CL_StateT_bind (CL_StateT_throw
                                               (CL_CheckError_notImplemented
                                                  (I
                                                     (CL_Str
                                                        "a declaration at a literal's name with another shape (") ++
                                                     CL_Name_render cv.name ++
                                                     I (CL_Str ")")))) (\xr4.
                                          xdo_jp xr4)) in
                               if CL_sorryAxNameAt cv.name /\ ~allowSorry then
                                 CL_StateT_bind (CL_StateT_throw
                                      (CL_CheckError_invalid
                                         (I (CL_Str "the tolerated axiom's name, not an axiom: ") ++
                                            CL_Name_render cv.name))) (\xr3.
                                 xdo_jp xr3)
                               else
                                 xdo_jp ()) in
                      if MEM cv.name CL_reduceOpNames /\ ~allowReduce then
                        CL_StateT_bind (CL_StateT_throw
                             (CL_CheckError_invalid
                                (I (CL_Str "a compiler-trust name, not an opaque constant: ") ++
                                   CL_Name_render cv.name))) (\xr2.
                        xdo_jp xr2)
                      else
                        xdo_jp ()) in
             if CL_natOpName cv.name /\ ~allowOp then
               CL_StateT_bind (CL_StateT_throw
                    (CL_CheckError_invalid
                       (I (CL_Str "a certified Nat operation's name, not a definition: ") ++
                          CL_Name_render cv.name))) (\xr1.
               xdo_jp xr1)
             else
               xdo_jp ()) in
    if IS_SOME (CL_FEnv_findQ fe cv.name) then
      CL_StateT_bind (CL_StateT_throw
           (CL_CheckError_invalid (I (CL_Str "duplicate declaration ") ++ CL_Name_render cv.name))) (\xr.
      xdo_jp xr)
    else
      xdo_jp ()
End
