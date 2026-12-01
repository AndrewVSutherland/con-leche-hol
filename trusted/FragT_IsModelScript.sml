Theory FragT_IsModel
Ancestors list arithmetic option pair alist rich_list Frag_Prelude FragT_EnvModel

(* Lean: Fragment.base  whitepaper/Fragment/IsModel.lean:61-63 *)
Definition base_def:
  base (L : 'V lib) = (\i:num. L.pt)
End

(* Lean: Fragment.valOf  whitepaper/Fragment/IsModel.lean:65-68 *)
Definition valOf_def:
  valOf (ps : Name list) (ls : num list) = (\n. Option_getD (ALOOKUP (ZIP (ps, ls)) n) 0)
End

(* Lean: Fragment.Expr.piDom?  whitepaper/Fragment/IsModel.lean:74-79 *)
Definition Expr_piDomQ_def:
  Expr_piDomQ (Expr_pi A _) 0 = SOME A /\
  Expr_piDomQ (Expr_pi _ B) (SUC q) = Expr_piDomQ B q /\
  Expr_piDomQ _ _ = NONE
End

(* Lean: Fragment.Expr.piCount  whitepaper/Fragment/IsModel.lean:81-84 *)
Definition Expr_piCount_def:
  Expr_piCount (Expr_pi _ B) = Expr_piCount B + 1 /\
  Expr_piCount _ = 0
End

(* Lean: Fragment.Expr.piConcl  whitepaper/Fragment/IsModel.lean:86-89 *)
Definition Expr_piConcl_def:
  Expr_piConcl (Expr_pi _ B) = Expr_piConcl B /\
  Expr_piConcl e = e
End

(* Lean: Fragment.Expr.head  whitepaper/Fragment/IsModel.lean:91-94 *)
Definition Expr_head_def:
  Expr_head (Expr_app f _) = Expr_head f /\
  Expr_head e = e
End

(* Lean: Fragment.Expr.args  whitepaper/Fragment/IsModel.lean:96-99 *)
Definition Expr_args_def:
  Expr_args (Expr_app f a) = Expr_args f ++ [a] /\
  Expr_args _ = []
End

(* Lean: Fragment.Expr.headVar?  whitepaper/Fragment/IsModel.lean:101-105 *)
Definition Expr_headVarQ_def:
  Expr_headVarQ (e : Expr) =
    case Expr_head e of
      Expr_bvar k => SOME k
    | _ => NONE
End

(* Lean: Fragment.Expr.motivePos  whitepaper/Fragment/IsModel.lean:107-110 *)
Definition Expr_motivePos_def:
  Expr_motivePos (TT : Expr) =
    OPTION_MAP (\k. Expr_piCount TT - 1 - k) (Expr_headVarQ (Expr_piConcl TT))
End

(* Lean: Fragment.minorsOf  whitepaper/Fragment/IsModel.lean:114-124 *)
Definition minorsOf_def:
  minorsOf (TT : Expr) (numBefore : num) (mot : num) =
    FILTER (\q.
      mot < q /\
        (case Expr_piDomQ TT q of
           SOME D => Expr_headVarQ (Expr_piConcl D) = SOME (Expr_piCount D + (q - 1 - mot))
         | NONE => F))
      (COUNT_LIST numBefore)
End

(* Lean: Fragment.conclV  whitepaper/Fragment/IsModel.lean:126-133 *)
Definition conclV_def:
  conclV (L : 'V lib) (rho : num -> 'V) (Expr_pi _ B) = conclV L (cons L.pt rho) B /\
  conclV L rho e = (e, rho)
End

(* Lean: Fragment.RuleHolds  whitepaper/Fragment/IsModel.lean:137-164 *)
Definition RuleHolds_def:
  RuleHolds (L : 'V lib) (M : Name -> num list -> 'V) (phi : Name -> num) (r : 'V) (TT : Expr)
      (numBefore : num) (i : num) (rl : RecRule) <=>
    !mot q. Expr_motivePos TT = SOME mot ==> oEL i (minorsOf TT numBefore mot) = SOME q ==>
    !xs ys D B CC rhoq rhoc.
      LENGTH xs = numBefore ==> TeleFitV L M phi (base L) TT xs ==>
      piBodyV (base L) TT (TAKE q xs) = SOME (Expr_pi D B, rhoq) ==>
      LENGTH ys = rl.nfields ==> TeleFitV L M phi rhoq D ys ==>
      OPTION_MAP (\p. conclV L (SND p) (FST p)) (piBodyV rhoq D ys) = SOME (CC, rhoc) ==>
      appList L r (xs ++ MAP (interp L M phi rhoc) (Expr_args CC)) =
        appList L (interp L M phi (base L) rl.rhs) (xs ++ ys)
End

(* Lean: Fragment.ModelOf  whitepaper/Fragment/IsModel.lean:166-183 *)
Definition ModelOf_def:
  ModelOf (L : 'V lib) (M : Name -> num list -> 'V) (c : Name) (ci : ConstInfo) <=>
    !vals. LENGTH vals = LENGTH ci.lparams ==>
      L.Mem (M c vals) (interp L M (valOf ci.lparams vals) (base L) ci.type) /\
      (case ci.kind of
         ConstKind_defn v => M c vals = interp L M (valOf ci.lparams vals) (base L) v
       | ConstKind_recursor nP nMot nMin _ rules => !i rl. oEL i rules = SOME rl ==>
           RuleHolds L M (valOf ci.lparams vals) (M c vals) ci.type (nP + nMot + nMin) i rl
       | _ => T)
End

(* Lean: Fragment.IsModel  whitepaper/Fragment/IsModel.lean:186-190 *)
Definition IsModel_def:
  IsModel (L : 'V lib) (M : Name -> num list -> 'V) (CC : Name -> ConstInfo -> bool) <=>
    !c ci. CC c ci ==> ModelOf L M c ci
End
