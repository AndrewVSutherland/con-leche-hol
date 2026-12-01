Theory FragT_Env
Ancestors list arithmetic option pair alist FragT_Spec

(* Lean: Fragment.RecRule  whitepaper/Fragment/Env.lean:32-63 *)
Datatype:
  RecRule = <|
    ctor : Name ;
    nfields : num ;
    rhs : Expr ;
    inst : (Level list # Expr list) option ;
    k : bool
  |>
End

(* Lean: Fragment.ConstKind  whitepaper/Fragment/Env.lean:65-86 *)
Datatype:
  ConstKind =
    ConstKind_defn Expr
  | ConstKind_induct num num (Name list) IndSpec
  | ConstKind_ctor Name num num
  | ConstKind_recursor num num num num (RecRule list)
  | ConstKind_assumed
End

(* Lean: Fragment.ConstKind.value?  whitepaper/Fragment/Env.lean:90-93 *)
Definition ConstKind_valueQ_def:
  ConstKind_valueQ (ConstKind_defn v) = SOME v /\
  ConstKind_valueQ _ = NONE
End

(* Lean: Fragment.ConstInfo  whitepaper/Fragment/Env.lean:97-106 *)
Datatype:
  ConstInfo = <|
    lparams : Name list ;
    type : Expr ;
    kind : ConstKind
  |>
End

(* Lean: Fragment.ConstInfo.value?  whitepaper/Fragment/Env.lean:110-111 *)
Definition ConstInfo_valueQ_def:
  ConstInfo_valueQ (ci : ConstInfo) = ConstKind_valueQ ci.kind
End

(* Lean: Fragment.Env  whitepaper/Fragment/Env.lean:115-120 *)
Datatype:
  Env = <|
    consts : (Name # ConstInfo) list
  |>
End

(* Lean: Fragment.Env.find?  whitepaper/Fragment/Env.lean:124-125 *)
Definition Env_findQ_def:
  Env_findQ (env : Env) (n : Name) = ALOOKUP env.consts n
End

(* Lean: Fragment.Env.empty  whitepaper/Fragment/Env.lean:127-128 *)
Definition Env_empty_def:
  Env_empty = <| consts := [] |>
End

(* Lean: Fragment.Env.add  whitepaper/Fragment/Env.lean:130-131 *)
Definition Env_add_def:
  Env_add (env : Env) (n : Name) (ci : ConstInfo) = <| consts := (n, ci) :: env.consts |>
End
