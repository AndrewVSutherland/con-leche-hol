Theory CLT3_Cached_Decls
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Cached_Justify CLT3_Cached_StateC CLT3_Kernel_Basis CLT3_Kernel_Env CLT3_Kernel_Error CLT3_Kernel_FEnv CLT3_Kernel_NatOpPinSet CLT_Kernel_Env
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Cached.declStep  ConLeche/Cached/Decls.lean:44-58 *)
Definition CL_Cached_declStep_def:
  CL_Cached_declStep mode pins maxNatSize (J:CL_Cached_Solution option) (p:num # CL_FEnv) pd =
    if CL_andPinOk pd then
      case CL_Cached_checkRecordC mode pins J (SND p) pd (<| constTyAt := FEMPTY ; constValAt := FEMPTY ; ruleBodyAt := FEMPTY ; whnfCoreC := FEMPTY ; whnfCoreCheapC := FEMPTY ; whnfC := FEMPTY ; inferC := FEMPTY ; inferIOC := FEMPTY ; defeqC := FEMPTY ; lsimpC := FEMPTY ; lnzC := FEMPTY ; eqvC := FEMPTY ; instC := FEMPTY ; eagerMemos := (<| whnfCoreC := FEMPTY ; whnfCoreCheapC := FEMPTY ; whnfC := FEMPTY ; inferC := FEMPTY ; inferIOC := FEMPTY ; defeqC := FEMPTY |> : CL_Cached_ModeMemos) ; maxNatSize := maxNatSize |> : CL_Cached_CState) of
        CL_Except_ok (fe', _) => CL_Except_ok (FST p + 1, fe')
      | CL_Except_error e => CL_Except_error (e, FST p)
    else
      CL_Except_error
        (CL_CheckError_invalid
           [CL_Char_ofNat 96;
            CL_Char_ofNat 65;
            CL_Char_ofNat 110;
            CL_Char_ofNat 100;
            CL_Char_ofNat 96;
            CL_Char_ofNat 32;
            CL_Char_ofNat 109;
            CL_Char_ofNat 117;
            CL_Char_ofNat 115;
            CL_Char_ofNat 116;
            CL_Char_ofNat 32;
            CL_Char_ofNat 98;
            CL_Char_ofNat 101;
            CL_Char_ofNat 32;
            CL_Char_ofNat 116;
            CL_Char_ofNat 104;
            CL_Char_ofNat 101;
            CL_Char_ofNat 32;
            CL_Char_ofNat 115;
            CL_Char_ofNat 116;
            CL_Char_ofNat 97;
            CL_Char_ofNat 110;
            CL_Char_ofNat 100;
            CL_Char_ofNat 97;
            CL_Char_ofNat 114;
            CL_Char_ofNat 100;
            CL_Char_ofNat 32;
            CL_Char_ofNat 96;
            CL_Char_ofNat 65;
            CL_Char_ofNat 110;
            CL_Char_ofNat 100;
            CL_Char_ofNat 96],
         FST p)
End

(* Lean: ConLeche.Cached.checkDeclsWith  ConLeche/Cached/Decls.lean:86-103 *)
Definition CL_Cached_checkDeclsWith_def:
  CL_Cached_checkDeclsWith mode pins maxNatSize ds justify =
    CL_Except_bind (CL_List_foldlM_exc
         (CL_Cached_declStep mode pins maxNatSize
            (CL_Cached_solutionOf justify (CL_Cached_sideRecords justify ds)))
         (0, CL_mkFEnv CL_Env_empty)
         (CL_Cached_sideRecords justify ds)) (\(p:num # CL_FEnv).
    CL_Except_ok (SND p).env)
End

(* Lean: ConLeche.Cached.checkDecls  ConLeche/Cached/Decls.lean:105-108 *)
Definition CL_Cached_checkDecls_def:
  CL_Cached_checkDecls mode pins maxNatSize ds = CL_Cached_checkDeclsWith mode pins maxNatSize ds NONE
End
