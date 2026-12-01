Theory CL3_Kernel_Install_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Kernel_Basis CLT3_Kernel_Basis_Names CLT3_Kernel_Env
  CLT3_Kernel_Error CLT3_Kernel_ExprOps CLT3_Kernel_Inductives_BlockShape CLT3_Kernel_Install
  CLT_Kernel_Basis_Names CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Name CL_T3TeleS
  CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3Triple CL3_Kernel_Inductives_BlockInstall_1
  CL3_Kernel_Inductives_StructParts_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Env.pushDelta  Kernel_Install.lean:22 *)
Definition CL_Env_pushDelta_def:
  (CL_Env_pushDelta : CL_Env -> CL_ConstantInfo list -> CL_ProjTable list -> CL_Env) (env:CL_Env)
    (L:CL_ConstantInfo list)
    (Q:CL_ProjTable list) =
    <| consts := (REVERSE L ++ env.consts) ; tables := (REVERSE Q ++ env.tables) |>
End

(* Lean: ConLeche.recFire  Kernel_Install.lean:35 *)
Definition CL_recFire_def:
  (CL_recFire : CL_BlockShape -> CL_RecShape -> CL_RecRuleFire) (p:CL_BlockShape) (rc:CL_RecShape) =
    if rc.tgt < CL_BlockShape_k p then
      CL_RecRuleFire_plain
    else
      case CL_Expr_stripPis rc.mI rc.cvR.type of
        SOME (_, CL_Expr_forallE dom _) =>
            (case CL_Expr_getAppFn dom of
               CL_Expr_const _ us =>
                   (let nI = rc.mI - rc.rP in
                    let args = CL_Expr_getAppArgs dom in
                    CL_RecRuleFire_nested us (MAP (CL_Expr_dropVars nI) (TAKE (LENGTH args - nI) args)))
             | _ => CL_RecRuleFire_plain)
      | _ => CL_RecRuleFire_plain
End

(* Lean: ConLeche.blockRecs  Kernel_Install.lean:52 *)
Definition CL_blockRecs_def:
  (CL_blockRecs : CL_BlockShape -> CL_RecShape list -> CL_ConstantInfo list) (p:CL_BlockShape) [] = [] /\
  (CL_blockRecs : CL_BlockShape -> CL_RecShape list -> CL_ConstantInfo list) (p:CL_BlockShape)
    ((rc:CL_RecShape) :: (rest:CL_RecShape list)) =
    CL_ConstantInfo_recInfo rc.cvR rc.mI rc.rP rc.isK
      (MAP
         (\(x:CL_RecRule).
            (<| ctor := x.ctor ; nfields := x.nfields ; fire := CL_recFire p rc ; rhs := x.rhs |> : CL_RecRule))
         rc.rules) ::
      CL_blockRecs p rest
End

(* Lean: ConLeche.blockTables  Kernel_Install.lean:59 *)
Definition CL_blockTables_def:
  (CL_blockTables : CL_BlockShape -> CL_MemberShape list -> CL_ProjTable list option) (p:CL_BlockShape) [] =
    SOME [] /\
  (CL_blockTables : CL_BlockShape -> CL_MemberShape list -> CL_ProjTable list option) (p:CL_BlockShape)
    ((ms:CL_MemberShape) :: (rest:CL_MemberShape list)) =
    (case CL_MemberShape_structCtorQ ms of
       SOME (c:CL_ConstantVal # num) =>
           (case CL_structProjBodies ms.declared.name p.nP (SND c) (FST c).type of
              NONE => NONE
            | SOME bodies =>
                  OPTION_MAP
                    (\(x:CL_ProjTable list).
                       (<| structName := ms.declared.name ; levelParams := CL_BlockShape_lps p ; numParams := p.nP ; ctor := (FST c).name ; numFields := SND c ; bodies := bodies |> : CL_ProjTable) ::
                         x)
                    (CL_blockTables p rest))
     | NONE => CL_blockTables p rest)
End

(* Lean: ConLeche.blockConstants  Kernel_Install.lean:72 *)
Definition CL_blockConstants_def:
  (CL_blockConstants : CL_BlockShape -> CL_ConstantInfo list) (p:CL_BlockShape) =
    CL_blockFormers p (CL_blockIsRec p) ++ CL_blockCtors p ++ CL_blockRecs p p.recs
End

(* Lean: ConLeche.declConstants  Kernel_Install.lean:77 *)
Definition CL_declConstants_def:
  (CL_declConstants : CL_Declaration -> CL_ConstantInfo list) (CL_Declaration_defnDecl cv value hint) =
    [CL_ConstantInfo_defnInfo cv value hint] /\
  (CL_declConstants : CL_Declaration -> CL_ConstantInfo list) (CL_Declaration_thmDecl cv _) =
    [CL_ConstantInfo_thmInfo cv] /\
  (CL_declConstants : CL_Declaration -> CL_ConstantInfo list) (CL_Declaration_opaqueDecl cv _) =
    [CL_ConstantInfo_axiomInfo cv] /\
  (CL_declConstants : CL_Declaration -> CL_ConstantInfo list) (CL_Declaration_axiomDecl cv) =
    (if cv.name = CL_quotSoundName then
       [CL_quotAt CL_QuotKind_sound cv]
     else if cv.name = CL_sorryAxName then
       []
     else
       [CL_ConstantInfo_axiomInfo cv]) /\
  (CL_declConstants : CL_Declaration -> CL_ConstantInfo list) (CL_Declaration_quotDecl k cv) =
    [CL_quotAt k cv] /\
  (CL_declConstants : CL_Declaration -> CL_ConstantInfo list) (CL_Declaration_indDecl block nP) =
    (case CL_readBlock nP block of CL_Except_ok p => CL_blockConstants p | CL_Except_error _ => [])
End

(* Lean: ConLeche.declTables  Kernel_Install.lean:93 *)
Definition CL_declTables_def:
  (CL_declTables : CL_Declaration -> CL_ProjTable list) (CL_Declaration_indDecl block nP) =
    (case CL_readBlock nP block of
       CL_Except_ok p => CL_Option_getD (CL_blockTables p p.members) []
     | CL_Except_error _ => []) /\
  (CL_declTables : CL_Declaration -> CL_ProjTable list) _ = []
End

(* Lean: ConLeche.streamEnv  Kernel_Install.lean:101 *)
Definition CL_streamEnv_def:
  (CL_streamEnv : CL_Declaration list -> CL_Env -> CL_Env) (ds:CL_Declaration list) (env:CL_Env) =
    FOLDL (\(e:CL_Env) (pd:CL_Declaration). CL_Env_pushDelta e (CL_declConstants pd) (CL_declTables pd)) env
      ds
End
