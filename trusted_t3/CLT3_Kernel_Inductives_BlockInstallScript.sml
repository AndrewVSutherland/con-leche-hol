Theory CLT3_Kernel_Inductives_BlockInstall
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Inductives_Positivity CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name CLT_Kernel_PropWhen
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.blockCapsAt  ConLeche/Kernel/Inductives/BlockInstall.lean:49-82 *)
Definition CL_blockCapsAt_def:
  CL_blockCapsAt (p:CL_BlockShape) mi isRec =
    case ((CL_List_getD p.members mi CL_instInhabitedMemberShape).ctors, (CL_List_getD p.members mi CL_instInhabitedMemberShape).nIdx) of
      ([(c:CL_ConstantVal # num)], nIdx) =>
          (<| eta := (nIdx = 0 /\ ~isRec) ; all := CL_BlockShape_memberNames p ; nparams := p.nP ; nIdx := nIdx ; ctors := [(FST c).name] ; neverZero := CL_PropWhen_isNever (CL_formerZ (CL_List_getD p.members mi CL_instInhabitedMemberShape).declared) |> : CL_IndCaps)
    | ((cs:(CL_ConstantVal # num) list), nIdx) =>
          (<| eta := F ; all := CL_BlockShape_memberNames p ; nparams := p.nP ; nIdx := nIdx ; ctors := MAP (\(x:CL_ConstantVal # num). (FST x).name) cs ; neverZero := CL_PropWhen_isNever (CL_formerZ (CL_List_getD p.members mi CL_instInhabitedMemberShape).declared) |> : CL_IndCaps)
End

(* Lean: ConLeche.BlockShape.nestCtx  ConLeche/Kernel/Inductives/BlockInstall.lean:191-197 *)
Definition CL_BlockShape_nestCtx_def:
  CL_BlockShape_nestCtx (p:CL_BlockShape) fvsP findQ =
    (<| names := CL_BlockShape_memberNames p ; lps := CL_BlockShape_lps p ; nP := p.nP ; nIdxs := CL_BlockShape_nIdxs p ; params := fvsP ; sort := p.resSort ; findQ := findQ ; formers := MAP (\(x:CL_MemberShape). x.cvT) p.members |> : CL_NestCtx)
End

(* Lean: ConLeche.nestOutKinds  ConLeche/Kernel/Inductives/BlockInstall.lean:273-275 *)
Definition CL_nestOutKinds_def:
  (CL_nestOutKinds : (CL_NestFieldKind list # CL_Expr) list list -> CL_NestFieldKind list list list) outs =
    MAP (\x. MAP (\x1. FST x1) x) outs
End
