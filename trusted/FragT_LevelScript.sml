Theory FragT_Level
Ancestors list arithmetic option pair string alist Frag_Prelude

(* Lean: Fragment.Name  whitepaper/Fragment/Level.lean:24-27 *)
Type Name = “:string”

(* Lean: Fragment.Level  whitepaper/Fragment/Level.lean:29-43 *)
Datatype:
  Level =
    Level_zero
  | Level_succ Level
  | Level_max Level Level
  | Level_imax Level Level
  | Level_param Name
End

(* Lean: Fragment.Level.imaxNat  whitepaper/Fragment/Level.lean:47-48 *)
Definition Level_imaxNat_def:
  Level_imaxNat (a:num) (b:num) = if b = 0 then 0 else MAX a b
End

(* Lean: Fragment.Level.eval  whitepaper/Fragment/Level.lean:50-56 *)
Definition Level_eval_def:
  Level_eval (phi : Name -> num) Level_zero = 0 /\
  Level_eval phi (Level_succ l) = Level_eval phi l + 1 /\
  Level_eval phi (Level_max a b) = MAX (Level_eval phi a) (Level_eval phi b) /\
  Level_eval phi (Level_imax a b) = Level_imaxNat (Level_eval phi a) (Level_eval phi b) /\
  Level_eval phi (Level_param n) = phi n
End

(* Lean: Fragment.Level.lookupLevel  whitepaper/Fragment/Level.lean:82-87 *)
Definition Level_lookupLevel_def:
  Level_lookupLevel (ps : Name list) (ls : Level list) (n : Name) =
    case ALOOKUP (ZIP (ps, ls)) n of
      SOME l => l
    | NONE => Level_param n
End

(* Lean: Fragment.Level.subst  whitepaper/Fragment/Level.lean:89-95 *)
Definition Level_subst_def:
  Level_subst (ps : Name list) (ls : Level list) Level_zero = Level_zero /\
  Level_subst ps ls (Level_succ l) = Level_succ (Level_subst ps ls l) /\
  Level_subst ps ls (Level_max a b) = Level_max (Level_subst ps ls a) (Level_subst ps ls b) /\
  Level_subst ps ls (Level_imax a b) = Level_imax (Level_subst ps ls a) (Level_subst ps ls b) /\
  Level_subst ps ls (Level_param n) = Level_lookupLevel ps ls n
End

(* Lean: Fragment.LevelOracle  whitepaper/Fragment/Level.lean:130-143 *)
Datatype:
  oracle = <|
    le : Level -> Level -> bool ;
    eq : Level -> Level -> bool
  |>
End

(* Lean: Fragment.LevelOracle  whitepaper/Fragment/Level.lean:130-143 *)
Definition LevelOracle_def:
  LevelOracle (lo : oracle) <=>
    (!a b. lo.le a b <=> !phi. Level_eval phi a <= Level_eval phi b) /\
    (!a b. lo.eq a b <=> !phi. Level_eval phi a = Level_eval phi b)
End

(* Lean: Fragment.Level.eqList  whitepaper/Fragment/Level.lean:149-154 *)
Definition Level_eqList_def:
  Level_eqList (lo : oracle) [] [] = T /\
  Level_eqList lo (a :: as) (b :: bs) = (lo.eq a b /\ Level_eqList lo as bs) /\
  Level_eqList lo _ _ = F
End
