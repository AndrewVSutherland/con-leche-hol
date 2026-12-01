Theory Frag_Consistency_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Interp_1 Frag_Interp_2 Frag_WellDenoted_1 Frag_EnvModel_1 Frag_Motive_1 Frag_Sound_15
  Frag_IndCommon_1 Frag_Modular_1 Frag_InstallDef_1 Frag_BlockModel_1 Frag_Holds_1 Frag_ModularModel_1
  Frag_ModularModel_2 Frag_Main_1

(* The class projection IndLib -> SetLib (Lean: instance chain IndLib > UnivLib > SetLib). *)
Triviality Cons_set:
  !(L : 'V lib). IndLib L ==> SetLib L
Proof
  simp[IndLib_def, UnivLib_def]
QED

(* Lean: Fragment.cons_succ  Interp.lean, at the index 1 *)
Triviality cons_one:
  !(x : 'V) rho. cons x rho 1 = rho 0
Proof
  rewrite_tac[ONE, cons_def]
QED

(* Lean: Fragment.empty_of_rec_mem  Consistency.lean:59 *)
Theorem empty_of_rec_mem:
  !(L : 'V lib) M SS r x. IndLib L ==>
    SS.toIndBase.ctors = [] ==> SS.toIndBase.params = [] ==>
    SS.toIndBase.indices = [] ==> SS.toIndBase.lparams = [] ==>
    L.Mem r (interp L M (\n. 0) (base L) (IndSpec_recType SS)) ==>
    L.Mem x (M SS.toIndBase.name []) ==> F
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[Cons_set] >>
  (* the elimination level is zero *)
  `Level_eval (\n. 0) (IndSpec_ell SS) = 0` by rw[IndSpec_ell_def, Level_eval_def] >>
  (* the recursor's type, read: !(motive : I -> Sort 0) (t : I), motive t *)
  `interp L M (\n. 0) (base L) (IndSpec_recType SS) =
     SetLib_piV L (SetLib_piV L (M SS.toIndBase.name []) (\x. SetLib_typeU L 0))
       (\mo. SetLib_piV L (M SS.toIndBase.name []) (\t. L.app mo t))` by
    simp[IndSpec_recType_def, IndSpec_famVars_def, IndSpec_famAt_def, IndSpec_indicesAt_def,
         IndSpec_minorsCtx_def, IndSpec_motiveTy_def, IndSpec_n_def, IndSpec_nI_def, IndSpec_nP_def,
         IndSpec_lvls_def, Expr_varsAt_def, COUNT_LIST_def, Expr_liftCtx_def, Expr_mkAppN_def,
         Expr_mkPis_def, interp_def, cons_def, cons_one] >>
  qabbrev_tac `A = M SS.toIndBase.name []` >>
  (* the motive with the empty fibre *)
  qabbrev_tac `mo = SetLib_lamV L A (\x:'V. SetLib_truthVal L F)` >>
  `L.Mem mo (SetLib_piV L A (\x. SetLib_typeU L 0))` by
    (simp[Abbr `mo`] >> irule SetLib_lamV_mem >>
     simp[SetLib_mem_typeU_zero, SetLib_truthVal_mem_univ_zero, SetLib_IsTy_typeU]) >>
  qspecl_then [`L`, `SetLib_piV L A (\x. SetLib_typeU L 0)`, `r`, `mo`,
               `\mo. SetLib_piV L A (\t. L.app mo t)`] mp_tac SetLib_app_mem_piV >>
  qspecl_then [`L`, `A`, `L.app r mo`, `x`, `\t. L.app mo t`] mp_tac SetLib_app_mem_piV >>
  `L.app mo x = SetLib_truthVal L F` by simp[Abbr `mo`, SetLib_app_lamV] >>
  rpt strip_tac >> gvs[] >> metis_tac[SetLib_of_mem_truthVal]
QED

(* Lean: Fragment.closed_infer  Sound.lean:2301 *)
Theorem closed_infer:
  !(L : 'V lib) lo env M phi e TT rho. SetLib L /\ LevelOracle lo ==> EnvModel L env M ==>
    Infer lo env [] e TT ==>
    L.Mem (interp L M phi rho e) (interp L M phi rho TT)
Proof
  rpt strip_tac >>
  `InferSem L env M phi [] e TT` by metis_tac[infer_sound] >>
  `Sat L M phi [] rho` by simp[Sat_nil] >>
  fs[InferSem_def]
QED

(* Lean: Fragment.no_empty_inductive_inhabitant_of_model  Consistency.lean:90 *)
Theorem no_empty_inductive_inhabitant_of_model:
  !(L : 'V lib) lo env M SS e. IndLib L /\ LevelOracle lo ==> EnvModel L env M ==>
    SS.toIndBase.ctors = [] ==> SS.toIndBase.params = [] ==>
    SS.toIndBase.indices = [] ==> SS.toIndBase.lparams = [] ==>
    Env_findQ env SS.toIndBase.recName = SOME (IndSpec_recInfo SS) ==>
    ~Infer lo env [] e (Expr_const SS.toIndBase.name [])
Proof
  rpt strip_tac >>
  `SetLib L` by metis_tac[Cons_set] >>
  (* the recursor at the identity instantiation and the all-zero valuation *)
  `!c ci. Env_findQ env c = SOME ci ==>
     !phi rho ls. LENGTH ls = LENGTH ci.lparams ==>
       L.Mem (M c (MAP (Level_eval phi) ls))
         (interp L M phi rho (Expr_instL ci.lparams ls ci.type))` by
    (qpat_x_assum `EnvModel _ _ _`
       (assume_tac o el 1 o CONJUNCTS o REWRITE_RULE [EnvModel_def]) >>
     rpt strip_tac >> first_x_assum drule >>
     disch_then (qspecl_then [`phi`, `rho`, `ls`] mp_tac) >> asm_rewrite_tac[] >>
     strip_tac) >>
  first_x_assum (qspecl_then [`SS.toIndBase.recName`, `IndSpec_recInfo SS`] mp_tac) >>
  asm_rewrite_tac[] >>
  disch_then (qspecl_then [`\n. 0`, `base L`, `MAP Level_param (IndSpec_recLparams SS)`] mp_tac) >>
  simp[IndSpec_recInfo_def, interp_instL, Level_substVal_self] >>
  strip_tac >>
  `L.Mem (interp L M (\n. 0) (base L) e)
         (interp L M (\n. 0) (base L) (Expr_const SS.toIndBase.name []))` by
    metis_tac[closed_infer] >>
  fs[interp_def] >>
  metis_tac[empty_of_rec_mem]
QED

(* Lean: Fragment.IsModel.no_false  Main.lean:57 *)
Theorem IsModel_no_false:
  !(L : 'V lib) (M : Name -> num list -> 'V) (CC : Name -> ConstInfo -> bool)
    (name : Name) (recName : Name) (elim : Name) (t : Name) (ci : ConstInfo).
    IndLib L /\ IsModel L M CC /\
    CC recName
      (IndSpec_recInfo
         <| toIndBase := <| name := name ; lparams := [] ; params := [] ; indices := [] ;
                            sort := Level_zero ; ctors := [] ; recName := recName ; large := T ;
                            elim := elim |> ;
            nest := NONE |>) /\
    CC t ci /\ ci.type = Expr_const name [] ==>
    F
Proof
  rpt strip_tac >>
  qabbrev_tac `SS = <| toIndBase := <| name := name ; lparams := [] ; params := [] ; indices := [] ;
                            sort := Level_zero ; ctors := [] ; recName := recName ; large := T ;
                            elim := elim |> ;
            nest := NONE |>` >>
  `SS.toIndBase.ctors = [] /\ SS.toIndBase.params = [] /\ SS.toIndBase.indices = [] /\
   SS.toIndBase.lparams = [] /\ SS.toIndBase.name = name` by simp[Abbr `SS`] >>
  `!ps : Name list. valOf ps (MAP (\n. 0) ps) = (\n. 0)` by
    (simp[valOf_map, FUN_EQ_THM]) >>
  `ModelOf L M recName (IndSpec_recInfo SS) /\ ModelOf L M t ci` by fs[IsModel_def] >>
  `L.Mem (M recName (MAP (\n. 0) (IndSpec_recInfo SS).lparams))
     (interp L M (\n. 0) (base L) (IndSpec_recInfo SS).type)` by
    (qpat_x_assum `ModelOf L M recName _` mp_tac >> rewrite_tac[ModelOf_def] >>
     disch_then (qspec_then `MAP (\n. 0) (IndSpec_recInfo SS).lparams` mp_tac) >>
     asm_simp_tac std_ss [LENGTH_MAP]) >>
  `L.Mem (M t (MAP (\n. 0) ci.lparams)) (interp L M (\n. 0) (base L) ci.type)` by
    (qpat_x_assum `ModelOf L M t ci` mp_tac >> rewrite_tac[ModelOf_def] >>
     disch_then (qspec_then `MAP (\n. 0) ci.lparams` mp_tac) >>
     asm_simp_tac std_ss [LENGTH_MAP]) >>
  gvs[IndSpec_recInfo_def, interp_def] >>
  metis_tac[empty_of_rec_mem]
QED

(* Lean: Fragment.no_false_constant  Main.lean:76 *)
Theorem no_false_constant:
  !(L : 'V lib) (lo : oracle) (ds : Decl list)
    (name : Name) (recName : Name) (elim : Name) (t : Name) (ci : ConstInfo).
    IndLib L /\ LevelOracle lo /\ Checks lo Env_empty ds /\
    constantsOf ds recName
      (IndSpec_recInfo
         <| toIndBase := <| name := name ; lparams := [] ; params := [] ; indices := [] ;
                            sort := Level_zero ; ctors := [] ; recName := recName ; large := T ;
                            elim := elim |> ;
            nest := NONE |>) /\
    constantsOf ds t ci /\ ci.type = Expr_const name [] ==>
    F
Proof
  rpt strip_tac >>
  `?M : Name -> num list -> 'V. IsModel L M (constantsOf ds)` by metis_tac[model_exists] >>
  metis_tac[IsModel_no_false]
QED

(* Lean: Fragment.applyAll  Modular.lean:228, as the left fold it is *)
Theorem applyAll_eq_FOLDL:
  !ds E. applyAll ds E = FOLDL (\E d. Decl_apply d E) E ds
Proof
  Induct >> simp[applyAll_def]
QED

(* Lean: Fragment.no_empty_prop_inhabitant  Main.lean:89 *)
Theorem no_empty_prop_inhabitant:
  !(L : 'V lib) (lo : oracle) (ds : Decl list) (name : Name) (recName : Name) (elim : Name)
    (e : Expr).
    IndLib L /\ LevelOracle lo /\ Checks lo Env_empty ds /\
    Env_findQ (FOLDL (\E d. Decl_apply d E) Env_empty ds) recName =
      SOME (IndSpec_recInfo
         <| toIndBase := <| name := name ; lparams := [] ; params := [] ; indices := [] ;
                            sort := Level_zero ; ctors := [] ; recName := recName ; large := T ;
                            elim := elim |> ;
            nest := NONE |>) ==>
    ~ Infer lo (FOLDL (\E d. Decl_apply d E) Env_empty ds) [] e (Expr_const name [])
Proof
  rpt gen_tac >> rewrite_tac[GSYM applyAll_eq_FOLDL] >> rpt strip_tac >>
  `?M' : Name -> num list -> 'V. BlockModel L (applyAll ds Env_empty) M'` by
    (`BlockModel L Env_empty (\n ls. L.pt)` by simp[BlockModel_empty] >>
     `ProofsPt L Env_empty (\n ls. L.pt)` by
       simp[ProofsPt_def, Env_findQ_def, Env_empty_def] >>
     `Holds L Env_empty (\n ls. L.pt)` by simp[Holds_empty] >>
     metis_tac[Checks_blockModel, Env_Scoped_empty]) >>
  `EnvModel L (applyAll ds Env_empty) M'` by fs[BlockModel_def] >>
  qabbrev_tac `SS = <| toIndBase := <| name := name ; lparams := [] ; params := [] ; indices := [] ;
                            sort := Level_zero ; ctors := [] ; recName := recName ; large := T ;
                            elim := elim |> ;
            nest := NONE |>` >>
  `SS.toIndBase.ctors = [] /\ SS.toIndBase.params = [] /\ SS.toIndBase.indices = [] /\
   SS.toIndBase.lparams = [] /\ SS.toIndBase.name = name /\ SS.toIndBase.recName = recName` by
    simp[Abbr `SS`] >>
  metis_tac[no_empty_inductive_inhabitant_of_model]
QED
