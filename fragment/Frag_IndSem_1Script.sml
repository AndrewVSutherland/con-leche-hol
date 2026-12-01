Theory Frag_IndSem_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_LfpSet_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Access_1 Frag_Access_2 Frag_Env_1
  Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3 Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2
  Frag_Tele_3 Frag_Decl_1 Frag_Ctx_1 Frag_Ctx_2 Frag_Ctx_3 Frag_IndCommon_1 Frag_IndCommon_2 Frag_IndCommon_3

(* Lean: Fragment.untuple  IndSem.lean:109 *)
Definition untuple_def:
  untuple (L : 'V lib) t =
    if (?vs. L.tuple vs = t) then (@vs. L.tuple vs = t) else []
End

(* Lean: Fragment.untuple_tuple  IndSem.lean:113 *)
Theorem untuple_tuple:
  IndLib L ==> untuple L (L.tuple vs) = vs
Proof
  rw[untuple_def] >>
  `?ws. L.tuple ws = L.tuple vs` by metis_tac[] >>
  fs[] >>
  `L.tuple (@ws. L.tuple ws = L.tuple vs) = L.tuple vs` by metis_tac[SELECT_AX] >>
  fs[IndLib_def] >> metis_tac[]
QED

(* Lean: Fragment.listUnion  IndSem.lean:119 *)
Definition listUnion_def:
  (listUnion (L : 'V lib) [] = (UnivLib_empty L)) /\
  (listUnion L (A::As) = UnivLib_binUnion L A (listUnion L As))
End

(* Lean: Fragment.mem_listUnion  IndSem.lean:124 *)
Theorem mem_listUnion:
  IndLib L ==> (L.Mem x (listUnion L As) <=> ?A. MEM A As /\ L.Mem x A)
Proof
  strip_tac >> `UnivLib L` by fs[IndLib_def] >>
  Induct_on `As` >> simp[listUnion_def,UnivLib_not_mem_empty,UnivLib_mem_binUnion] >>
  metis_tac[]
QED

(* Lean: Fragment.listUnion_mem_univ  IndSem.lean:130 *)
Theorem listUnion_mem_univ:
  IndLib L ==> n <> 0 ==> (!A. MEM A As ==> L.Mem A (L.univv n)) ==>
    L.Mem (listUnion L As) (L.univv n)
Proof
  `IndLib L ==> UnivLib L` by simp[IndLib_def] >>
  Induct_on `As` >> simp[listUnion_def] >> rpt strip_tac >>
  TRY (irule UnivLib_empty_mem_univ >> metis_tac[]) >>
  irule UnivLib_binUnion_mem_univ >> metis_tac[]
QED

(* Lean: Fragment.ctxSet  IndSem.lean:137 *)
Definition ctxSet_def:
  (ctxSet L M phi rho [] = UnivLib_sing L (L.tuple [])) /\
  (ctxSet L M phi rho (A::Gamma) =
    UnivLib_famUnion L (ctxSet L M phi rho Gamma) (\t.
      UnivLib_famUnion L (interp L M phi (consList (untuple L t) rho) A)
        (\y. UnivLib_sing L (L.tuple (y::untuple L t)))))
End

(* Lean: Fragment.mem_ctxSet  IndSem.lean:144 *)
Theorem mem_ctxSet:
  IndLib L ==> (L.Mem x (ctxSet L M phi rho Gamma) <=>
    ?ys. FitsVals L M phi rho Gamma ys /\ x = L.tuple ys)
Proof
  strip_tac >> `UnivLib L` by fs[IndLib_def] >>
  qid_spec_tac `x` >> Induct_on `Gamma` >> rpt gen_tac >>
  simp[ctxSet_def,UnivLib_mem_famUnion,UnivLib_mem_sing] >-
    (eq_tac >> strip_tac >- (qexists_tac `[]` >> simp[FitsVals_def]) >>
     Cases_on `ys` >> fs[FitsVals_def]) >>
  eq_tac >> strip_tac >-
    (qpat_x_assum `!x. _` (fn th => fs[th]) >> gvs[untuple_tuple] >>
     rename1 `L.Mem y (interp L M phi (consList vs rho) A)` >>
     qexists_tac `y::vs` >> simp[FitsVals_def]) >>
  Cases_on `ys` >> gvs[FitsVals_def] >>
  rename1 `FitsVals L M phi rho Gamma vs` >>
  qexists_tac `L.tuple vs` >> simp[untuple_tuple] >> metis_tac[]
QED

Theorem indsem_univ_trans:
  UnivLib L ==> n <> 0 ==> L.Mem A (L.univv n) ==> L.Mem x A ==> L.Mem x (L.univv n)
Proof
  simp[UnivLib_def] >> metis_tac[]
QED

Theorem indsem_tuple_mem_univ:
  IndLib L ==> n <> 0 ==> (!x. MEM x xs ==> L.Mem x (L.univv n)) ==> L.Mem (L.tuple xs) (L.univv n)
Proof
  simp[IndLib_def] >> metis_tac[]
QED

(* Lean: Fragment.ctxSet_mem_univ  IndSem.lean:169 *)
Theorem ctxSet_mem_univ:
  IndLib L ==> n <> 0 ==>
    (!i A. oEL i Gamma = SOME A ==> !vs. FitsVals L M phi rho (DROP (i + 1) Gamma) vs ==>
      L.Mem (interp L M phi (consList vs rho) A) (L.univv n)) ==>
    L.Mem (ctxSet L M phi rho Gamma) (L.univv n) /\
    (!ys. FitsVals L M phi rho Gamma ys ==> !y. MEM y ys ==> L.Mem y (L.univv n))
Proof
  strip_tac >> strip_tac >>
  `UnivLib L` by fs[IndLib_def] >>
  Induct_on `Gamma` >-
    (disch_tac >> simp[ctxSet_def] >> conj_tac >-
      (irule UnivLib_sing_mem_univ >> simp[] >> irule indsem_tuple_mem_univ >> simp[]) >>
     Cases >> simp[FitsVals_def]) >>
  gen_tac >> rename1 `A::Gamma` >> disch_tac >>
  `!i B. oEL i Gamma = SOME B ==> !vs.
      FitsVals L M phi rho (DROP (i+1) Gamma) vs ==>
      L.Mem (interp L M phi (consList vs rho) B) (L.univv n)` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `!i B. oEL i (A::Gamma) = SOME B ==> _`
       (qspecl_then [`SUC i`,`B`] mp_tac) >> simp[GSYM ADD1,ADD_CLAUSES,DROP_def,oEL_def]) >>
  `!vs. FitsVals L M phi rho Gamma vs ==>
      L.Mem (interp L M phi (consList vs rho) A) (L.univv n)` by
    (qpat_x_assum `!i B. oEL i (A::Gamma) = SOME B ==> _`
       (qspecl_then [`0`,`A`] mp_tac) >> simp[DROP_def,oEL_def]) >>
  qpat_x_assum `_ ==> L.Mem (ctxSet L M phi rho Gamma) _ /\ _` (drule_then strip_assume_tac) >>
  `!ys. FitsVals L M phi rho (A::Gamma) ys ==> !y. MEM y ys ==> L.Mem y (L.univv n)` by
    (Cases >> simp[FitsVals_def] >> rpt strip_tac >> gvs[] >>
     metis_tac[indsem_univ_trans]) >>
  conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >>
  simp[ctxSet_def] >> irule UnivLib_famUnion_mem_univ >> simp[] >>
  simp[mem_ctxSet] >> rpt strip_tac >> gvs[untuple_tuple] >>
  irule UnivLib_famUnion_mem_univ >> simp[] >>
  rpt strip_tac >> irule UnivLib_sing_mem_univ >> simp[] >>
  irule indsem_tuple_mem_univ >> simp[] >>
  qpat_x_assum `!vs. FitsVals L M phi rho (A::Gamma) vs ==> _`
    (qspec_then `a::ys` mp_tac) >> simp[FitsVals_def]
QED

(* Lean: Fragment.ctxSet_congr  IndSem.lean:203 *)
Theorem ctxSet_congr:
  IndLib L ==>
    (!i A. oEL i Gamma = SOME A ==> !vs. FitsVals L M phi rho (DROP (i + 1) Gamma) vs ==>
      interp L M phi (consList vs rho) A = interp L M phi (consList vs rho') A) ==>
    (!ys. FitsVals L M phi rho Gamma ys <=> FitsVals L M phi rho' Gamma ys) /\
    ctxSet L M phi rho Gamma = ctxSet L M phi rho' Gamma
Proof
  strip_tac >>
  `UnivLib L` by fs[IndLib_def] >>
  Induct_on `Gamma` >- (simp[ctxSet_def,oEL_def] >> Cases >> simp[FitsVals_def]) >>
  gen_tac >> rename1 `A::Gamma` >> disch_tac >>
  `!i B. oEL i Gamma = SOME B ==> !vs.
      FitsVals L M phi rho (DROP (i+1) Gamma) vs ==>
      interp L M phi (consList vs rho) B = interp L M phi (consList vs rho') B` by
    (rpt gen_tac >> strip_tac >>
     qpat_x_assum `!i B. oEL i (A::Gamma) = SOME B ==> _`
       (qspecl_then [`SUC i`,`B`] mp_tac) >> simp[GSYM ADD1,ADD_CLAUSES,DROP_def,oEL_def]) >>
  `!vs. FitsVals L M phi rho Gamma vs ==>
      interp L M phi (consList vs rho) A = interp L M phi (consList vs rho') A` by
    (qpat_x_assum `!i B. oEL i (A::Gamma) = SOME B ==> _`
       (qspecl_then [`0`,`A`] mp_tac) >> simp[DROP_def,oEL_def]) >>
  qpat_x_assum `_ ==> (!ys. _) /\ ctxSet L M phi rho Gamma = _` (drule_then strip_assume_tac) >>
  conj_tac >- (Cases >> simp[FitsVals_def] >> metis_tac[]) >>
  simp[ctxSet_def] >> irule UnivLib_famUnion_congr >> simp[mem_ctxSet] >>
  rpt strip_tac >> gvs[untuple_tuple] >> metis_tac[]
QED

(* Lean: Fragment.nat_mem_univ  IndSem.lean:233 *)
Theorem nat_mem_univ:
  IndLib L ==> n <> 0 ==> !k. L.Mem (L.nat k) (L.univv n)
Proof
  strip_tac >> strip_tac >> gen_tac >>
  `UnivLib L` by fs[IndLib_def] >>
  irule indsem_univ_trans >> simp[] >> qexists_tac `L.omega` >> simp[] >>
  fs[UnivLib_def] >> metis_tac[]
QED

(* Lean: Fragment.lamCtx_eta  IndSem.lean:238 *)
Theorem lamCtx_eta:
  IndLib L ==> L.Mem f (piCtx L M phi rho Gamma G) ==>
    (Gamma <> [] ==> !ws. FitsVals L M phi rho Gamma ws ==> SetLib_IsTy L (G (consList ws rho))) ==>
    lamCtx L M phi rho Gamma (\rho'. appList L f (REVERSE (readEnv (LENGTH Gamma) rho'))) = f
Proof
  strip_tac >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  qid_spec_tac `f` >> qid_spec_tac `G` >> Induct_on `Gamma` >-
    simp[lamCtx_def,appList_def,readEnv_def,COUNT_LIST_GENLIST] >>
  rpt gen_tac >> rename1 `A::Gamma` >> simp[piCtx_def,lamCtx_def] >> rpt disch_tac >>
  qabbrev_tac `GG = \r. SetLib_piV L (interp L M phi r A) (\x. G (cons x r))` >>
  qpat_x_assum `!G f. _` (qspecl_then [`GG`,`f`] mp_tac) >>
  impl_tac >- (simp[Abbr`GG`]) >>
  impl_tac >- simp[Abbr`GG`,SetLib_IsTy_piV] >>
  disch_then (fn th => CONV_TAC (RAND_CONV (REWR_CONV (GSYM th)))) >>
  irule lamCtx_congr >> simp[] >> rpt strip_tac >>
  `LENGTH vs = LENGTH Gamma` by metis_tac[FitsVals_length] >>
  `readEnv (LENGTH Gamma) (consList vs rho) = vs` by metis_tac[readEnv_consList] >>
  simp[] >>
  `L.Mem (appList L f (REVERSE vs)) (GG (consList vs rho))` by
    (irule appList_mem_of_piCtx >> metis_tac[]) >>
  fs[Abbr`GG`] >>
  `SetLib_lamV L (interp L M phi (consList vs rho) A)
     (\x. L.app (appList L f (REVERSE vs)) x) = appList L f (REVERSE vs)` by
    (irule SetLib_lamV_eta >> simp[] >>
     qexists_tac `\x. G (cons x (consList vs rho))` >> simp[] >>
     rpt strip_tac >>
     qpat_x_assum `!ws. FitsVals L M phi rho (A::Gamma) ws ==> _`
       (qspec_then `x::vs` mp_tac) >> simp[FitsVals_def,consList_def]) >>
  pop_assum (fn th => once_rewrite_tac [GSYM th]) >>
  irule SetLib_lamV_congr >> simp[] >> rpt strip_tac >>
  `LENGTH (x::vs) = SUC (LENGTH Gamma)` by simp[] >>
  drule_then (qspec_then `rho` mp_tac) readEnv_consList >>
  simp[consList_def,REVERSE_DEF,appList_def,FOLDL_APPEND]
QED

(* Lean: Fragment.piCtx_retype  IndSem.lean:259 *)
Theorem piCtx_retype:
  IndLib L ==> L.Mem f (piCtx L M phi rho Gamma G) ==>
    (Gamma <> [] ==> !ys. FitsVals L M phi rho Gamma ys ==> SetLib_IsTy L (G (consList ys rho))) ==>
    (!ys. FitsVals L M phi rho Gamma ys ==> L.Mem (appList L f (REVERSE ys)) (G' (consList ys rho))) ==>
    (Gamma <> [] ==> !ys. FitsVals L M phi rho Gamma ys ==> SetLib_IsTy L (G' (consList ys rho))) ==>
    L.Mem f (piCtx L M phi rho Gamma G')
Proof
  strip_tac >>
  `SetLib L` by fs[IndLib_def,UnivLib_def] >>
  Cases_on `Gamma` >-
    (simp[piCtx_def] >> rpt strip_tac >>
     qpat_x_assum `!ys. FitsVals L M phi rho [] ys ==> _` (qspec_then `[]` mp_tac) >>
     simp[FitsVals_def,consList_def,appList_def]) >>
  rpt strip_tac >>
  drule_all_then (fn th => CONV_TAC (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM th))))) lamCtx_eta >>
  irule lamCtx_mem_piCtx >> simp[] >> rpt strip_tac >>
  `LENGTH vs = LENGTH (h::t)` by metis_tac[FitsVals_length] >>
  `readEnv (SUC (LENGTH t)) (consList vs rho) = vs` by fs[readEnv_consList] >>
  simp[]
QED

(* Lean: Fragment.IndSpec.fieldSet  IndSem.lean:282 *)
Definition IndSpec_fieldSet_def:
  (IndSpec_fieldSet L SS M ls WW ps fs (Field_ordinary A) = interp L M (IndSpec_psi SS ls) (consList fs (envP L ps)) A) /\
  (IndSpec_fieldSet L SS M ls WW ps fs (Field_reflexive tele es) =
    piCtx L M (IndSpec_psi SS ls) (consList fs (envP L ps)) tele (\rho'. IndSpec_reflBody L SS ls tele (WW (IndSpec_idxVals L SS M ls rho' es)))) /\
  (IndSpec_fieldSet L SS M ls WW ps fs Field_container =
    case SS.nest of SOME N => IndSpec_classSet L SS M ls N ps (WW (IndSpec_memberIdx L SS M ls N ps)) | NONE => (UnivLib_empty L))
End

(* Lean: Fragment.IndSpec.fieldSet_container  IndSem.lean:304 *)
Theorem IndSpec_fieldSet_container:
  IndLib L ==> SS.nest = SOME N ==> !WW ps fs.
    IndSpec_fieldSet L SS M ls WW ps fs Field_container = IndSpec_classSet L SS M ls N ps (WW (IndSpec_memberIdx L SS M ls N ps))
Proof
  simp[IndSpec_fieldSet_def]
QED

(* Lean: Fragment.IndSpec.fieldSet_container_none  IndSem.lean:309 *)
Theorem IndSpec_fieldSet_container_none:
  IndLib L ==> SS.nest = NONE ==> !WW ps fs. IndSpec_fieldSet L SS M ls WW ps fs Field_container = (UnivLib_empty L)
Proof
  simp[IndSpec_fieldSet_def]
QED

(* Lean: Fragment.IndSpec.FitsFields  IndSem.lean:314 *)
Definition IndSpec_FitsFields_def:
  (IndSpec_FitsFields L SS M ls WW ps [] [] <=> T) /\
  (IndSpec_FitsFields L SS M ls WW ps (f::fields) (v::vs) <=> IndSpec_FitsFields L SS M ls WW ps fields vs /\ L.Mem v (IndSpec_fieldSet L SS M ls WW ps vs f)) /\
  (IndSpec_FitsFields L SS M ls WW ps _ _ <=> F)
End

(* Lean: Fragment.IndSpec.FitsFields_length  IndSem.lean:322 *)
Theorem IndSpec_FitsFields_length:
  IndLib L ==> IndSpec_FitsFields L SS M ls WW ps fields fs ==> LENGTH fs = LENGTH fields
Proof
  qid_spec_tac `fs` >> Induct_on `fields` >> Cases_on `fs` >>
  simp[IndSpec_FitsFields_def] >> metis_tac[]
QED

(* Lean: Fragment.IndSpec.FitsFields_get  IndSem.lean:329 *)
Theorem IndSpec_FitsFields_get:
  IndLib L ==> IndSpec_FitsFields L SS M ls WW ps fields fs ==> !k f.
    oEL (LENGTH fields - 1 - k) fields = SOME f ==> k < LENGTH fields ==> L.Mem (IndSpec_fieldVal L fs k) (IndSpec_fieldSet L SS M ls WW ps (IndSpec_earlier fs k) f)
Proof
  qid_spec_tac `fs` >> Induct_on `fields` >> Cases_on `fs` >>
  simp[IndSpec_FitsFields_def] >> rpt strip_tac >>
  rename1 `IndSpec_fieldVal L (v::fs) k` >>
  `LENGTH fs = LENGTH fields` by metis_tac[IndSpec_FitsFields_length] >>
  Cases_on `k = LENGTH fields` >-
    (gvs[oEL_def,IndSpec_fieldVal_def,IndSpec_earlier_def,List_getD_def,Option_getD_def,DROP_def]) >>
  `k < LENGTH fields` by decide_tac >>
  `LENGTH fields - k = SUC (LENGTH fields - 1 - k)` by decide_tac >>
  fs[oEL_def] >> simp[IndSpec_fieldVal_cons,IndSpec_earlier_cons] >>
  metis_tac[]
QED

(* Lean: Fragment.IndSpec.FitsFields_earlier  IndSem.lean:355 *)
Theorem IndSpec_FitsFields_earlier:
  IndLib L ==> IndSpec_FitsFields L SS M ls WW ps fields fs ==> !k. k <= LENGTH fields ==>
    IndSpec_FitsFields L SS M ls WW ps (DROP (LENGTH fields - k) fields) (IndSpec_earlier fs k)
Proof
  qid_spec_tac `fs` >> Induct_on `fields` >> Cases_on `fs` >>
  simp[IndSpec_FitsFields_def,IndSpec_earlier_def] >> rpt strip_tac >>
  rename1 `IndSpec_FitsFields L SS M ls WW ps (DROP _ (_::fields)) (DROP _ (v::fs))` >>
  `LENGTH fs = LENGTH fields` by metis_tac[IndSpec_FitsFields_length] >>
  Cases_on `k = SUC (LENGTH fields)` >-
    gvs[IndSpec_FitsFields_def] >>
  `k <= LENGTH fields` by decide_tac >>
  `SUC (LENGTH fields) - k = SUC (LENGTH fields - k)` by decide_tac >>
  `IndSpec_FitsFields L SS M ls WW ps (DROP (LENGTH fields - k) fields)
     (IndSpec_earlier fs k)` by metis_tac[] >>
  gvs[DROP_def,IndSpec_earlier_def]
QED
