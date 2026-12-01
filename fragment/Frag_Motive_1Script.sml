Theory Frag_Motive_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_EnvModel_1

(* Lean: Fragment.RedSem  Motive.lean:51 *)
Definition RedSem_def:
  RedSem L env M phi Gamma e e' <=>
    EnvModel L env M ==>
    !rho. Sat L M phi Gamma rho ==> WellDenoted L M phi rho e ==>
      interp L M phi rho e <> L.pt ==>
      WellDenoted L M phi rho e' /\
      interp L M phi rho e = interp L M phi rho e'
End

(* Lean: Fragment.LamsSem  Motive.lean:58 *)
Definition LamsSem_def:
  LamsSem L env M phi Gamma a b <=>
    EnvModel L env M ==>
    !rho. Sat L M phi Gamma rho ==> WellDenoted L M phi rho a ==>
      WellDenoted L M phi rho b ==>
      interp L M phi rho a = interp L M phi rho b
End

(* Lean: Fragment.DefEqSem  Motive.lean:64 *)
Definition DefEqSem_def:
  DefEqSem L env M phi Gamma a b <=>
    EnvModel L env M ==>
    !rho. Sat L M phi Gamma rho ==> WellDenoted L M phi rho a ==>
      WellDenoted L M phi rho b ==>
      interp L M phi rho a <> L.pt ==> interp L M phi rho b <> L.pt ==>
      interp L M phi rho a = interp L M phi rho b
End

(* Lean: Fragment.DefEqInSem  Motive.lean:70 *)
Definition DefEqInSem_def:
  DefEqInSem L env M phi Gamma TT a b <=>
    EnvModel L env M ==>
    !rho. Sat L M phi Gamma rho ==> WellDenoted L M phi rho TT ==>
      SetLib_IsTy L (interp L M phi rho TT) ==>
      WellDenoted L M phi rho a ==> WellDenoted L M phi rho b ==>
      L.Mem (interp L M phi rho a) (interp L M phi rho TT) ==>
      L.Mem (interp L M phi rho b) (interp L M phi rho TT) ==>
      interp L M phi rho a = interp L M phi rho b
End

(* Lean: Fragment.InferSem  Motive.lean:79 *)
Definition InferSem_def:
  InferSem L env M phi Gamma e TT <=>
    EnvModel L env M ==>
    !rho. Sat L M phi Gamma rho ==>
      WellDenoted L M phi rho e /\ WellDenoted L M phi rho TT /\
      SetLib_IsTy L (interp L M phi rho TT) /\
      L.Mem (interp L M phi rho e) (interp L M phi rho TT)
End
