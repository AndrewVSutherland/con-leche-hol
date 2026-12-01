Theory Frag_Top
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Main_1 Frag_Consistency_1

(* Umbrella theory of T1: each theorem has EXACTLY the frozen statement of trusted/TOP_STATEMENTS.txt (pasted verbatim) and is
   proved from the theorem of the same name: model_exists (Frag_Main_1) and the three consistency corollaries of
   whitepaper/Fragment/Main.lean:52-95 (Frag_Consistency_1). *)

Theorem model_exists:
!(L : 'V lib) (lo : oracle) (ds : Decl list).
  IndLib L /\ LevelOracle lo /\ Checks lo Env_empty ds ==>
  ?(M : Name -> num list -> 'V). IsModel L M (constantsOf ds)
Proof
  FIRST [ACCEPT_TAC Frag_Main_1Theory.model_exists, MATCH_ACCEPT_TAC Frag_Main_1Theory.model_exists]
QED

Theorem IsModel_no_false:
!(L : 'V lib) (M : Name -> num list -> 'V) (CC : Name -> ConstInfo -> bool)
  (name : Name) (recName : Name) (elim : Name) (t : Name) (ci : ConstInfo).
  IndLib L /\ IsModel L M CC /\
  CC recName
    (IndSpec_recInfo
       <| toIndBase := <| name := name ; lparams := [] ; params := [] ; indices := [] ; sort := Level_zero ;
                          ctors := [] ; recName := recName ; large := T ; elim := elim |> ;
          nest := NONE |>) /\
  CC t ci /\ ci.type = Expr_const name [] ==>
  F
Proof
  FIRST [ACCEPT_TAC Frag_Consistency_1Theory.IsModel_no_false, MATCH_ACCEPT_TAC Frag_Consistency_1Theory.IsModel_no_false]
QED

Theorem no_false_constant:
!(L : 'V lib) (lo : oracle) (ds : Decl list)
  (name : Name) (recName : Name) (elim : Name) (t : Name) (ci : ConstInfo).
  IndLib L /\ LevelOracle lo /\ Checks lo Env_empty ds /\
  constantsOf ds recName
    (IndSpec_recInfo
       <| toIndBase := <| name := name ; lparams := [] ; params := [] ; indices := [] ; sort := Level_zero ;
                          ctors := [] ; recName := recName ; large := T ; elim := elim |> ;
          nest := NONE |>) /\
  constantsOf ds t ci /\ ci.type = Expr_const name [] ==>
  F
Proof
  FIRST [ACCEPT_TAC Frag_Consistency_1Theory.no_false_constant, MATCH_ACCEPT_TAC Frag_Consistency_1Theory.no_false_constant]
QED

Theorem no_empty_prop_inhabitant:
!(L : 'V lib) (lo : oracle) (ds : Decl list) (name : Name) (recName : Name) (elim : Name) (e : Expr).
  IndLib L /\ LevelOracle lo /\ Checks lo Env_empty ds /\
  Env_findQ (FOLDL (\E d. Decl_apply d E) Env_empty ds) recName =
    SOME (IndSpec_recInfo
       <| toIndBase := <| name := name ; lparams := [] ; params := [] ; indices := [] ; sort := Level_zero ;
                          ctors := [] ; recName := recName ; large := T ; elim := elim |> ;
          nest := NONE |>) ==>
  ~ Infer lo (FOLDL (\E d. Decl_apply d E) Env_empty ds) [] e (Expr_const name [])
Proof
  FIRST [ACCEPT_TAC Frag_Consistency_1Theory.no_empty_prop_inhabitant, MATCH_ACCEPT_TAC Frag_Consistency_1Theory.no_empty_prop_inhabitant]
QED
