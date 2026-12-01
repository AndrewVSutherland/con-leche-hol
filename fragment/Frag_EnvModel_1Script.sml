Theory Frag_EnvModel_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1

(* Lean: Fragment.appList_nil  EnvModel.lean:75 *)
Theorem appList_nil:
  SetLib L ==> appList L f [] = f
Proof
  simp[appList_def]
QED

(* Lean: Fragment.appList_cons  EnvModel.lean:76 *)
Theorem appList_cons:
  SetLib L ==> appList L f (v :: vs) = appList L (L.app f v) vs
Proof
  simp[appList_def]
QED

(* Lean: Fragment.appList_append  EnvModel.lean:78 *)
Theorem appList_append:
  SetLib L ==> appList L f (vs ++ ws) = appList L (appList L f vs) ws
Proof
  simp[appList_def, FOLDL_APPEND]
QED

(* Lean: Fragment.TeleFitV_nil  EnvModel.lean:91 *)
Theorem TeleFitV_nil:
  SetLib L ==> TeleFitV L M phi rho e []
Proof
  Cases_on `e` >> simp[TeleFitV_def]
QED

(* Lean: Fragment.TeleFitV_pi_cons  EnvModel.lean:95 *)
Theorem TeleFitV_pi_cons:
  SetLib L ==>
  (TeleFitV L M phi rho (Expr_pi A B) (v :: vs) <=>
   L.Mem v (interp L M phi rho A) /\ TeleFitV L M phi (cons v rho) B vs)
Proof
  simp[TeleFitV_def]
QED

(* Lean: Fragment.piBodyV_nil  EnvModel.lean:109 *)
Theorem piBodyV_nil:
  piBodyV rho TT [] = SOME (TT, rho)
Proof
  Cases_on `TT` >> simp[piBodyV_def]
QED

(* Lean: Fragment.SpineOk  EnvModel.lean:112 *)
Definition SpineOk_def:
  (SpineOk (L : 'V lib) (f : 'V) [] <=> T) /\
  (SpineOk L f (v :: vs) <=> SetLib_AppliesTo L f v /\ SpineOk L (L.app f v) vs)
End

(* Lean: Fragment.RecRuleLaw  EnvModel.lean:121 *)
Definition RecRuleLaw_def:
  RecRuleLaw L M c (ci : ConstInfo) numParams numBefore majorIdx (rl : RecRule) (cij : ConstInfo) <=>
    !phi rho us usj xs ys.
      LENGTH us = LENGTH ci.lparams ==> LENGTH usj = LENGTH cij.lparams ==>
      LENGTH xs = majorIdx ==> LENGTH ys = numParams + rl.nfields ==>
      TeleFitV L M phi rho (Expr_instL ci.lparams us ci.type)
        (xs ++ [appList L (M rl.ctor (MAP (Level_eval phi) usj)) ys]) ==>
      TeleFitV L M phi rho (Expr_instL cij.lparams usj cij.type) ys ==>
      MAP (Level_eval phi) usj = MAP (Level_eval phi) (DROP (LENGTH us - LENGTH usj) us) ==>
      (!p. MEM p (ZIP (TAKE numParams ys, TAKE numParams xs)) ==>
           FST p <> L.pt ==> SND p <> L.pt ==> FST p = SND p) ==>
      (!B rho' II lsI rps ridx.
        piBodyV rho (Expr_instL cij.lparams usj cij.type) ys = SOME (B, rho') ==>
        B = Expr_mkAppN (Expr_const II lsI) (rps ++ ridx) ==> LENGTH rps = numParams ==>
        !p. MEM p (ZIP (MAP (interp L M phi rho') ridx, DROP numBefore xs)) ==>
            FST p <> L.pt ==> SND p <> L.pt ==> FST p = SND p) ==>
      appList L (M c (MAP (Level_eval phi) us))
        (xs ++ [appList L (M rl.ctor (MAP (Level_eval phi) usj)) ys]) <> L.pt ==>
      appList L (M c (MAP (Level_eval phi) us))
        (xs ++ [appList L (M rl.ctor (MAP (Level_eval phi) usj)) ys]) =
        appList L (interp L M phi rho (Expr_instL ci.lparams us rl.rhs))
          (TAKE numBefore xs ++ DROP numParams ys) /\
      WellDenoted L M phi rho (Expr_instL ci.lparams us rl.rhs) /\
      SpineOk L (interp L M phi rho (Expr_instL ci.lparams us rl.rhs))
        (TAKE numBefore xs ++ DROP numParams ys)
End

(* Lean: Fragment.RecRuleLawK  EnvModel.lean:190 *)
Definition RecRuleLawK_def:
  RecRuleLawK L M c (ci : ConstInfo) numBefore majorIdx (rl : RecRule) <=>
    !phi rho us vs.
      LENGTH us = LENGTH ci.lparams ==> LENGTH vs = majorIdx + 1 ==>
      TeleFitV L M phi rho (Expr_instL ci.lparams us ci.type) vs ==>
      appList L (M c (MAP (Level_eval phi) us)) vs <> L.pt ==>
      appList L (M c (MAP (Level_eval phi) us)) vs =
        appList L (interp L M phi rho (Expr_instL ci.lparams us rl.rhs)) (TAKE numBefore vs) /\
      WellDenoted L M phi rho (Expr_instL ci.lparams us rl.rhs) /\
      SpineOk L (interp L M phi rho (Expr_instL ci.lparams us rl.rhs)) (TAKE numBefore vs)
End

(* Lean: Fragment.RecRuleLawN  EnvModel.lean:218 *)
Definition RecRuleLawN_def:
  RecRuleLawN L M c (ci : ConstInfo) nPc numBefore majorIdx (rl : RecRule) (cij : ConstInfo) <=>
    !phi rho us usj xs ys.
      LENGTH us = LENGTH ci.lparams ==> LENGTH usj = LENGTH cij.lparams ==>
      LENGTH xs = majorIdx ==> LENGTH ys = nPc + rl.nfields ==>
      TeleFitV L M phi rho (Expr_instL ci.lparams us ci.type)
        (xs ++ [appList L (M rl.ctor (MAP (Level_eval phi) usj)) ys]) ==>
      TeleFitV L M phi rho (Expr_instL cij.lparams usj cij.type) ys ==>
      (!B rho' II lsI rps ridx.
        piBodyV rho (Expr_instL cij.lparams usj cij.type) ys = SOME (B, rho') ==>
        B = Expr_mkAppN (Expr_const II lsI) (rps ++ ridx) ==> LENGTH rps = nPc ==>
        !p. MEM p (ZIP (MAP (interp L M phi rho') ridx, DROP numBefore xs)) ==>
            FST p <> L.pt ==> SND p <> L.pt ==> FST p = SND p) ==>
      appList L (M c (MAP (Level_eval phi) us))
        (xs ++ [appList L (M rl.ctor (MAP (Level_eval phi) usj)) ys]) <> L.pt ==>
      appList L (M c (MAP (Level_eval phi) us))
        (xs ++ [appList L (M rl.ctor (MAP (Level_eval phi) usj)) ys]) =
        appList L (interp L M phi rho (Expr_instL ci.lparams us rl.rhs))
          (TAKE numBefore xs ++ DROP nPc ys) /\
      WellDenoted L M phi rho (Expr_instL ci.lparams us rl.rhs) /\
      SpineOk L (interp L M phi rho (Expr_instL ci.lparams us rl.rhs))
        (TAKE numBefore xs ++ DROP nPc ys)
End

(* Lean: Fragment.RecRuleSlotLaw  EnvModel.lean:252 *)
Definition RecRuleSlotLaw_def:
  RecRuleSlotLaw L M c (ci : ConstInfo) majorIdx (rl : RecRule) (cij : ConstInfo) <=>
    !phi rho us usj xs ys.
      LENGTH us = LENGTH ci.lparams ==> LENGTH usj = LENGTH cij.lparams ==>
      LENGTH xs = majorIdx ==>
      TeleFitV L M phi rho (Expr_instL ci.lparams us ci.type) (xs ++ [L.pt]) ==>
      (rl.inst = NONE ==>
       MAP (Level_eval phi) usj = MAP (Level_eval phi) (DROP (LENGTH us - LENGTH usj) us)) ==>
      appList L (M c (MAP (Level_eval phi) us)) (xs ++ [L.pt]) = L.pt \/
      appList L (M rl.ctor (MAP (Level_eval phi) usj)) ys = L.pt
End

(* Lean: Fragment.IndFibLaw  EnvModel.lean:280 *)
Definition IndFibLaw_def:
  IndFibLaw L M II (ci : ConstInfo) nP nI (SS : IndSpec) <=>
    !phi rho ls vs.
      LENGTH ls = LENGTH ci.lparams ==> LENGTH vs = nP + nI ==>
      TeleFitV L M phi rho (Expr_instL ci.lparams ls ci.type) vs ==>
      SetLib_Fib L (Level_eval phi (Level_subst ci.lparams ls SS.toIndBase.sort) = 0)
        (appList L (M II (MAP (Level_eval phi) ls)) vs)
End

(* Lean: Fragment.EnvModel  EnvModel.lean:300 *)
Definition EnvModel_def:
  EnvModel L env M <=>
    (!c ci. Env_findQ env c = SOME ci ==>
      !phi rho ls. LENGTH ls = LENGTH ci.lparams ==>
        WellDenoted L M phi rho (Expr_instL ci.lparams ls ci.type) /\
        SetLib_IsTy L (interp L M phi rho (Expr_instL ci.lparams ls ci.type)) /\
        L.Mem (M c (MAP (Level_eval phi) ls)) (interp L M phi rho (Expr_instL ci.lparams ls ci.type))) /\
    (!c ci v. Env_findQ env c = SOME ci ==> ConstInfo_valueQ ci = SOME v ==>
      !phi rho ls. LENGTH ls = LENGTH ci.lparams ==>
        WellDenoted L M phi rho (Expr_instL ci.lparams ls v) /\
        interp L M phi rho (Expr_instL ci.lparams ls v) = M c (MAP (Level_eval phi) ls)) /\
    (!c ci numParams numMotives numMinors numIndices rules.
      Env_findQ env c = SOME ci ==>
      ci.kind = ConstKind_recursor numParams numMotives numMinors numIndices rules ==>
      !rl. MEM rl rules ==> rl.inst = NONE ==>
      !cij. Env_findQ env rl.ctor = SOME cij ==>
        RecRuleLaw L M c ci numParams (numParams + numMotives + numMinors)
          (numParams + numMotives + numMinors + numIndices) rl cij) /\
    (!c ci numParams numMotives numMinors numIndices rules.
      Env_findQ env c = SOME ci ==>
      ci.kind = ConstKind_recursor numParams numMotives numMinors numIndices rules ==>
      !rl. MEM rl rules ==>
      !lvs pinst. rl.inst = SOME (lvs, pinst) ==>
      !cij II nPc nff. Env_findQ env rl.ctor = SOME cij ==>
      cij.kind = ConstKind_ctor II nPc nff ==>
        RecRuleLawN L M c ci nPc (numParams + numMotives + numMinors)
          (numParams + numMotives + numMinors + numIndices) rl cij) /\
    (!II ci nP nI ctors SS.
      Env_findQ env II = SOME ci ==> ci.kind = ConstKind_induct nP nI ctors SS ==>
        IndFibLaw L M II ci nP nI SS) /\
    (!c ci numParams numMotives numMinors numIndices rules.
      Env_findQ env c = SOME ci ==>
      ci.kind = ConstKind_recursor numParams numMotives numMinors numIndices rules ==>
      !rl. MEM rl rules ==>
      !cij. Env_findQ env rl.ctor = SOME cij ==>
        RecRuleSlotLaw L M c ci (numParams + numMotives + numMinors + numIndices) rl cij) /\
    (!c ci numParams numMotives numMinors numIndices rules.
      Env_findQ env c = SOME ci ==>
      ci.kind = ConstKind_recursor numParams numMotives numMinors numIndices rules ==>
      !rl. MEM rl rules ==> rl.k ==>
        RecRuleLawK L M c ci (numParams + numMotives + numMinors)
          (numParams + numMotives + numMinors + numIndices) rl)
End

(* Lean: Fragment.EnvModel.empty  EnvModel.lean:366 *)
Theorem EnvModel_empty:
  SetLib L ==> EnvModel L Env_empty M
Proof
  simp[EnvModel_def, Env_findQ_def, Env_empty_def, ALOOKUP_def]
QED
