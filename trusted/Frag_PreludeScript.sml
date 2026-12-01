Theory Frag_Prelude
Ancestors list option

(* Lean: Option.getD  Init/Prelude.lean:3085-3088 *)
Definition Option_getD_def:
  Option_getD opt dflt =
    case opt of
      SOME x => x
    | NONE => dflt
End

(* Lean: List.getD  Init/Data/List/BasicAux.lean:43-44 *)
Definition List_getD_def:
  List_getD as (i:num) fallback = Option_getD (oEL i as) fallback
End

(* Lean: List.filterMap  Init/Data/List/Basic.lean:508-513 *)
Definition List_filterMap_def:
  List_filterMap f [] = [] /\
  List_filterMap f (a :: as) =
    case f a of
      NONE => List_filterMap f as
    | SOME b => b :: List_filterMap f as
End
