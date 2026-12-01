Theory CLT_Kernel_Basis_Builder
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_Name
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.BasisDSL.bn  ConLeche/Kernel/Basis/Builder.lean:38-39 *)
Definition CL_BasisDSL_bn_def:
  CL_BasisDSL_bn s = CL_Name_str CL_Name_anonymous s
End

(* Lean: ConLeche.BasisDSL.uN  ConLeche/Kernel/Basis/Builder.lean:41-42 *)
Definition CL_BasisDSL_uN_def:
  CL_BasisDSL_uN = CL_BasisDSL_bn (CL_Str "u")
End

(* Lean: ConLeche.BasisDSL.vN  ConLeche/Kernel/Basis/Builder.lean:47-48 *)
Definition CL_BasisDSL_vN_def:
  CL_BasisDSL_vN = CL_BasisDSL_bn (CL_Str "v")
End

(* Lean: ConLeche.BasisDSL.u1N  ConLeche/Kernel/Basis/Builder.lean:53-55 *)
Definition CL_BasisDSL_u1N_def:
  CL_BasisDSL_u1N = CL_BasisDSL_bn (CL_Str "u_1")
End

(* Lean: ConLeche.BasisDSL.u  ConLeche/Kernel/Basis/Builder.lean:44-45 *)
Definition CL_BasisDSL_u_def:
  CL_BasisDSL_u = CL_Level_param CL_BasisDSL_uN
End

(* Lean: ConLeche.BasisDSL.v  ConLeche/Kernel/Basis/Builder.lean:50-51 *)
Definition CL_BasisDSL_v_def:
  CL_BasisDSL_v = CL_Level_param CL_BasisDSL_vN
End

(* Lean: ConLeche.BasisDSL.u1  ConLeche/Kernel/Basis/Builder.lean:57-58 *)
Definition CL_BasisDSL_u1_def:
  CL_BasisDSL_u1 = CL_Level_param CL_BasisDSL_u1N
End

(* Lean: ConLeche.BasisDSL.bv  ConLeche/Kernel/Basis/Builder.lean:60-61 *)
Definition CL_BasisDSL_bv_def:
  CL_BasisDSL_bv i = CL_Expr_bvar i
End

(* Lean: ConLeche.BasisDSL.srt  ConLeche/Kernel/Basis/Builder.lean:63-64 *)
Definition CL_BasisDSL_srt_def:
  CL_BasisDSL_srt u = CL_Expr_sort u
End

(* Lean: ConLeche.BasisDSL.prop  ConLeche/Kernel/Basis/Builder.lean:66-67 *)
Definition CL_BasisDSL_prop_def:
  CL_BasisDSL_prop = CL_Expr_sort CL_Level_zero
End

(* Lean: ConLeche.BasisDSL.type1  ConLeche/Kernel/Basis/Builder.lean:69-70 *)
Definition CL_BasisDSL_type1_def:
  CL_BasisDSL_type1 = CL_Expr_sort (CL_Level_succ CL_Level_zero)
End

(* Lean: ConLeche.BasisDSL.cnst  ConLeche/Kernel/Basis/Builder.lean:72-73 *)
Definition CL_BasisDSL_cnst_def:
  CL_BasisDSL_cnst n us = CL_Expr_const n us
End

(* Lean: ConLeche.BasisDSL.pi  ConLeche/Kernel/Basis/Builder.lean:82-85 *)
Definition CL_BasisDSL_pi_def:
  CL_BasisDSL_pi (xx:CL_String) (ty:CL_Expr) (body:CL_Expr) = CL_Expr_forallE ty body
End

(* Lean: ConLeche.BasisDSL.piI  ConLeche/Kernel/Basis/Builder.lean:87-90 *)
Definition CL_BasisDSL_piI_def:
  CL_BasisDSL_piI (xx:CL_String) (ty:CL_Expr) (body:CL_Expr) = CL_Expr_forallE ty body
End

(* Lean: ConLeche.BasisDSL.piA  ConLeche/Kernel/Basis/Builder.lean:92-94 *)
Definition CL_BasisDSL_piA_def:
  CL_BasisDSL_piA ty body = CL_Expr_forallE ty body
End

(* Lean: ConLeche.BasisDSL.lm  ConLeche/Kernel/Basis/Builder.lean:96-98 *)
Definition CL_BasisDSL_lm_def:
  CL_BasisDSL_lm (xx:CL_String) (ty:CL_Expr) (body:CL_Expr) = CL_Expr_lam ty body
End

(* Lean: ConLeche.BasisDSL.lmI  ConLeche/Kernel/Basis/Builder.lean:100-103 *)
Definition CL_BasisDSL_lmI_def:
  CL_BasisDSL_lmI (xx:CL_String) (ty:CL_Expr) (body:CL_Expr) = CL_Expr_lam ty body
End

(* Lean: ConLeche.BasisDSL.ap2  ConLeche/Kernel/Basis/Builder.lean:105-106 *)
Definition CL_BasisDSL_ap2_def:
  CL_BasisDSL_ap2 f a b = CL_Expr_app (CL_Expr_app f a) b
End

(* Lean: ConLeche.BasisDSL.ap3  ConLeche/Kernel/Basis/Builder.lean:108-109 *)
Definition CL_BasisDSL_ap3_def:
  CL_BasisDSL_ap3 f a b c = CL_Expr_app (CL_Expr_app (CL_Expr_app f a) b) c
End

(* Lean: ConLeche.BasisDSL.ap4  ConLeche/Kernel/Basis/Builder.lean:111-112 *)
Definition CL_BasisDSL_ap4_def:
  CL_BasisDSL_ap4 f a b c d = CL_Expr_app (CL_Expr_app (CL_Expr_app (CL_Expr_app f a) b) c) d
End

(* Lean: ConLeche.BasisDSL.rule  ConLeche/Kernel/Basis/Builder.lean:114-117 *)
Definition CL_BasisDSL_rule_def:
  CL_BasisDSL_rule ctor nfields rhs =
    <| ctor := ctor ; nfields := nfields ; fire := CL_RecRuleFire_plain ; rhs := rhs |>
End

(* Lean: ConLeche.BasisDSL.ruleAt  ConLeche/Kernel/Basis/Builder.lean:119-121 *)
Definition CL_BasisDSL_ruleAt_def:
  CL_BasisDSL_ruleAt ctor nfields lvls rhs =
    <| ctor := ctor ; nfields := nfields ; fire := CL_RecRuleFire_levels lvls ; rhs := rhs |>
End
