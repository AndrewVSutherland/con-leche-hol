Theory CLT3_Kernel_Inductives_StreamRecs
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Cached_StateC CLT3_Kernel_Error CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_RecCheck CLT3_Kernel_Name CLT_Kernel_Env CLT_Kernel_Expr
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.streamKCheck  ConLeche/Kernel/Inductives/StreamRecs.lean:195-206 *)
Definition CL_streamKCheck_def:
  (CL_streamKCheck : CL_BlockShape -> CL_RecShape list -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (p:CL_BlockShape)
    (rc :: rcs)
    ((g:CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) ::
       (gs:(CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list)) =
    (let xdo_jp = (\xr. CL_streamKCheck p rcs gs) in
     if rc.isK <=> CL_recKExpected p (FST (SND g)) then
       xdo_jp ()
     else
       CL_StateT_bind (CL_StateT_throw
            (CL_CheckError_invalid
               (I (CL_Str "recursor ") ++ CL_Name_render rc.cvR.name ++ I (CL_Str " declares k := ") ++
                  CL_Bool_toString rc.isK ++
                  I (CL_Str "; the generated recursor of this block is") ++
                  I (if CL_recKExpected p (FST (SND g)) then CL_Str "" else CL_Str " not") ++
                  I (CL_Str " K-like")))) (\xr.
       xdo_jp xr)) /\
  (CL_streamKCheck : CL_BlockShape -> CL_RecShape list -> (CL_ConstantVal # (CL_TargetMajor # CL_Expr list)) list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
    (p:CL_BlockShape)
    _
    _ =
    CL_StateT_pure ()
End
