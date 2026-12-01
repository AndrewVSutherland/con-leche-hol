Theory Frag_Modular_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Spec_1 Frag_WellDenoted_1
  Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_ScopeOfInfer_1 Frag_Decl_1

(* Lean: Fragment.lookup_append_of_none  Modular.lean:51 *)
Theorem lookup_append_of_none:
  !(delta : (string # ConstInfo) list) cs n.
    ALOOKUP delta n = NONE ==> ALOOKUP (delta ++ cs) n = ALOOKUP cs n
Proof
  simp[ALOOKUP_APPEND]
QED

(* Lean: Fragment.lookup_append_of_some  Modular.lean:64 *)
Theorem lookup_append_of_some:
  !(delta : (string # ConstInfo) list) cs n e.
    ALOOKUP delta n = SOME e ==> ALOOKUP (delta ++ cs) n = SOME e
Proof
  simp[ALOOKUP_APPEND]
QED

(* Lean: Fragment.key_of_lookup  Modular.lean:77 *)
Theorem key_of_lookup:
  !(delta : (string # ConstInfo) list) n e.
    ALOOKUP delta n = SOME e ==> MEM (n,e) delta
Proof
  metis_tac[ALOOKUP_MEM]
QED

(* Lean: Fragment.IndSpec.foldl_add_consts  Modular.lean:109 *)
Theorem IndSpec_foldl_add_consts:
  !SS cs pre rest.
    (FOLDL (\e c. Env_add e c.name (IndSpec_ctorInfo SS c))
      <| consts := pre ++ rest |> cs).consts =
    (FOLDL (\e c. Env_add e c.name (IndSpec_ctorInfo SS c))
      <| consts := pre |> cs).consts ++ rest
Proof
  gen_tac >> Induct >> simp[FOLDL, Env_add_def] >>
  rpt gen_tac >> first_x_assum (qspecl_then [`(h.name, IndSpec_ctorInfo SS h) :: pre`, `rest`] mp_tac) >>
  simp[Env_add_def]
QED

(* Lean: Fragment.IndSpec.foldl_add_empty  Modular.lean:116 *)
Theorem IndSpec_foldl_add_empty:
  !SS cs pre.
    (FOLDL (\e c. Env_add e c.name (IndSpec_ctorInfo SS c))
      <| consts := pre |> cs).consts =
    REVERSE (MAP (\c. (c.name, IndSpec_ctorInfo SS c)) cs) ++ pre
Proof
  gen_tac >> Induct >> simp[FOLDL, Env_add_def] >>
  rpt gen_tac >> first_x_assum (qspec_then `(h.name, IndSpec_ctorInfo SS h) :: pre` mp_tac) >>
  simp[Env_add_def, APPEND_ASSOC]
QED

(* Lean: Fragment.IndSpec.install_consts  Modular.lean:124 *)
Theorem IndSpec_install_consts:
  !SS E. (IndSpec_install SS E).consts =
    (IndSpec_install SS Env_empty).consts ++ E.consts
Proof
  rpt gen_tac >>
  `(IndSpec_envCtors SS E).consts =
    (IndSpec_envCtors SS Env_empty).consts ++ E.consts` by
    (qspecl_then [`SS`, `SS.toIndBase.ctors`,
      `[(SS.toIndBase.name, IndSpec_indInfo SS)]`, `E.consts`]
      mp_tac IndSpec_foldl_add_consts >>
     simp[IndSpec_envCtors_def, IndSpec_envInd_def, Env_add_def, Env_empty_def]) >>
  Cases_on `SS.nest` >> simp[IndSpec_install_def, IndSpec_installN_def, Env_add_def]
QED

(* Lean: Fragment.IndSpec.names  Modular.lean:132 *)
Definition IndSpec_names_def:
  IndSpec_names (SS : IndSpec) =
    case SS.nest of
      NONE => SS.toIndBase.name :: SS.toIndBase.recName ::
        MAP (\c. c.name) SS.toIndBase.ctors
    | SOME N => SS.toIndBase.name :: SS.toIndBase.recName :: N.aux ::
        MAP (\c. c.name) SS.toIndBase.ctors
End

(* Lean: Fragment.Decl.names  Modular.lean:178 *)
Definition Decl_names_def:
  Decl_names (Decl_defn c _) = [c] /\
  Decl_names (Decl_thm c _ _) = [c] /\
  Decl_names (Decl_ind SS) = IndSpec_names SS /\
  Decl_names (Decl_hole c _ _) = [c]
End

(* Lean: Fragment.Decl.apply_eq  Modular.lean:189 *)
Theorem Decl_apply_eq:
  !d E. Decl_apply d E = <| consts := Decl_stores d ++ E.consts |>
Proof
  Cases >> simp[Decl_apply_def, Decl_stores_def, Env_add_def, Env_empty_def,
    Env_component_equality, Once IndSpec_install_consts]
QED

(* Lean: Fragment.Decl.mem_names_iff  Modular.lean:199 *)
Theorem Decl_mem_names_iff:
  !d n. MEM n (Decl_names d) <=> ?e. MEM (n,e) (Decl_stores d)
Proof
  Cases >> simp[Decl_names_def, Decl_stores_def, Decl_apply_def, Env_add_def,
    Env_empty_def, EQ_SYM_EQ] >>
  rpt gen_tac >>
  `(IndSpec_envCtors I' Env_empty).consts =
    REVERSE (MAP (\c. (c.name, IndSpec_ctorInfo I' c)) I'.toIndBase.ctors) ++
    [(I'.toIndBase.name, IndSpec_indInfo I')]` by
    (qspecl_then [`I'`, `I'.toIndBase.ctors`, `[(I'.toIndBase.name, IndSpec_indInfo I')]`]
      mp_tac IndSpec_foldl_add_empty >>
     simp[IndSpec_envCtors_def, IndSpec_envInd_def, Env_add_def, Env_empty_def]) >>
  fs[Env_empty_def] >>
  Cases_on `I'.nest` >>
  simp[IndSpec_names_def, IndSpec_install_def, IndSpec_installN_def, Env_add_def,
    MEM_APPEND, MEM_MAP] >> metis_tac[]
QED

(* Lean: Fragment.applyAll  Modular.lean:228 *)
Definition applyAll_def:
  applyAll [] E = E /\
  applyAll (d :: ds) E = applyAll ds (Decl_apply d E)
End
