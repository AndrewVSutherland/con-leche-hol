Theory Frag_IndCommon_1
Ancestors
  list rich_list arithmetic option pair string alist sum combin relation pred_set FragT_Decl FragT_Env
  FragT_EnvModel FragT_IndLib FragT_Interp FragT_IsModel FragT_Level FragT_Lib FragT_Modular FragT_Rules
  FragT_Scope FragT_Spec FragT_Syntax FragT_Univ Frag_Prelude Frag_Level_1 Frag_Lib_1 Frag_Lib_2 Frag_Lib_3
  Frag_Lib_4 Frag_Lib_5 Frag_Syntax_1 Frag_Syntax_2 Frag_Interp_1 Frag_Interp_2 Frag_Univ_1 Frag_Univ_2
  Frag_IndLib_1 Frag_Spec_1 Frag_WellDenoted_1 Frag_Env_1 Frag_Hygiene_1 Frag_Hygiene_2 Frag_Hygiene_3
  Frag_EnvModel_1 Frag_ScopeOfInfer_1 Frag_Tele_1 Frag_Tele_2 Frag_Tele_3 Frag_Decl_1

(* Lean: Fragment.appList_pt  IndCommon.lean:35 *)
Theorem appList_pt:
  IndLib L ==> !vs. appList L L.pt vs = L.pt
Proof
  strip_tac >>
  `!a. L.app L.pt a = L.pt` by fs[IndLib_def, UnivLib_def, SetLib_def] >>
  simp[appList_def] >> Induct >> simp[]
QED

(* Lean: Fragment.ListRel  IndCommon.lean:39 *)
Definition ListRel_def:
  (ListRel R [] [] <=> T) /\
  (ListRel R (a :: as) (b :: bs) <=> R a b /\ ListRel R as bs) /\
  (ListRel R [] (b :: bs) <=> F) /\
  (ListRel R (a :: as) [] <=> F)
End

(* Lean: Fragment.ListRel.mono  IndCommon.lean:45 *)
Theorem ListRel_mono:
  (!a b. R a b ==> R' a b) ==> !l1 l2. ListRel R l1 l2 ==> ListRel R' l1 l2
Proof
  strip_tac >> Induct >> Cases_on `l2` >> simp[ListRel_def] >> metis_tac[]
QED

(* Lean: Fragment.ListRel.map  IndCommon.lean:52 *)
Theorem ListRel_map:
  (!a. MEM a l1 ==> R a (f a)) ==> ListRel R l1 (MAP f l1)
Proof
  Induct_on `l1` >> simp[ListRel_def] >> metis_tac[]
QED

(* Lean: Fragment.ListRel.unique  IndCommon.lean:57 *)
Theorem ListRel_unique:
  (!a b b'. R a b ==> R' a b' ==> b = b') ==>
  !l bs bs'. ListRel R l bs ==> ListRel R' l bs' ==> bs = bs'
Proof
  strip_tac >> Induct >> Cases_on `bs` >> Cases_on `bs'` >>
  simp[ListRel_def] >> metis_tac[]
QED

(* Lean: Fragment.lookup_zip_map  IndCommon.lean:67 *)
Theorem lookup_zip_map:
  !ps (f : Name -> num) n.
    ALOOKUP (ZIP (ps, MAP f ps)) n = if MEM n ps then SOME (f n) else NONE
Proof
  Induct >> simp[ZIP_def, ALOOKUP_def] >> rw[] >> gvs[]
QED

(* Lean: Fragment.valOf_map  IndCommon.lean:78 *)
Theorem valOf_map:
  !ps f. valOf ps (MAP f ps) = (\n. if MEM n ps then f n else 0)
Proof
  simp[valOf_def, FUN_EQ_THM, lookup_zip_map] >> rw[Option_getD_def]
QED

(* Lean: Fragment.lookup_zip_none  IndCommon.lean:84 *)
Theorem lookup_zip_none:
  ~MEM (n : Name) ps ==> !ls. ALOOKUP (ZIP (ps, ls)) n = NONE
Proof
  qsuff_tac `!ps ls. ~MEM n ps ==> ALOOKUP (ZIP (ps, ls)) n = NONE`
  >- metis_tac[] >>
  Induct >> Cases_on `ls` >> simp[ZIP_def, ALOOKUP_def] >> metis_tac[]
QED

(* Lean: Fragment.valOf_map_valOf  IndCommon.lean:98 *)
Theorem valOf_map_valOf:
  !ps ls. valOf ps (MAP (valOf ps ls) ps) = valOf ps ls
Proof
  simp[valOf_map, FUN_EQ_THM] >> rw[] >>
  simp[valOf_def, lookup_zip_none, Option_getD_def]
QED

(* Lean: Fragment.valOf_map_eval  IndCommon.lean:117 *)
Theorem valOf_map_eval:
  !phi ps ls. LENGTH ls = LENGTH ps ==> !n. MEM n ps ==>
    valOf ps (MAP (Level_eval phi) ls) n = Level_substVal phi ps ls n
Proof
  gen_tac >> simp[valOf_def, Level_substVal_def, Level_lookupLevel_def] >>
  Induct >> Cases_on `ls` >> simp[ZIP_def, ALOOKUP_def, Option_getD_def] >>
  rw[] >> IF_CASES_TAC >> gvs[Option_getD_def] >> metis_tac[]
QED

(* Lean: Fragment.RecP  IndCommon.lean:135 *)
Type RecP = “:'V list -> 'V -> 'V list -> 'V list -> 'V -> 'V -> bool”

(* Lean: Fragment.envP  IndCommon.lean:139 *)
Definition envP_def:
  envP (L : 'V lib) ps = consList ps (base L)
End

(* Lean: Fragment.IndSpec.ψ  IndCommon.lean:146 *)
Definition IndSpec_psi_def:
  IndSpec_psi (SS : IndSpec) ls = valOf SS.toIndBase.lparams ls
End

(* Lean: Fragment.IndSpec.u₀  IndCommon.lean:149 *)
Definition IndSpec_u0_def:
  IndSpec_u0 (SS : IndSpec) ls = Level_eval (IndSpec_psi SS ls) SS.toIndBase.sort
End

(* Lean: Fragment.IndSpec.z  IndCommon.lean:152 *)
Definition IndSpec_z_def:
  IndSpec_z SS ls <=> IndSpec_u0 SS ls = 0
End

(* Lean: Fragment.IndSpec.z_iff  IndCommon.lean:155 *)
Theorem IndSpec_z_iff:
  !SS ls. IndSpec_z SS ls <=> IndSpec_u0 SS ls = 0
Proof
  simp[IndSpec_z_def]
QED

(* Lean: Fragment.IndSpec.idxVals  IndCommon.lean:157 *)
Definition IndSpec_idxVals_def:
  IndSpec_idxVals L SS M ls env es = REVERSE (MAP (interp L M (IndSpec_psi SS ls) env) es)
End

(* Lean: Fragment.IndSpec.classArgsV  IndCommon.lean:172 *)
Definition IndSpec_classArgsV_def:
  IndSpec_classArgsV L SS M ls (N : NestInfo) ps X =
    MAP (interp L M (IndSpec_psi SS ls) (envP L ps)) (TAKE N.p N.args) ++ [X] ++
    MAP (interp L M (IndSpec_psi SS ls) (envP L ps)) (DROP N.p N.args)
End

(* Lean: Fragment.IndSpec.lsK  IndCommon.lean:179 *)
Definition IndSpec_lsK_def:
  IndSpec_lsK SS ls (N : NestInfo) = MAP (Level_eval (IndSpec_psi SS ls)) N.lsK
End

(* Lean: Fragment.IndSpec.adm  IndCommon.lean:182 *)
Definition IndSpec_adm_def:
  IndSpec_adm (L : 'V lib) SS ls X =
    if IndSpec_z SS ls then X else L.sep X (\x. x <> L.pt /\ ~L.Mem x L.pt)
End

(* Lean: Fragment.IndSpec.classSet  IndCommon.lean:191 *)
Definition IndSpec_classSet_def:
  IndSpec_classSet L SS M ls (N : NestInfo) ps X =
    appList L (M N.K.name (IndSpec_lsK SS ls N))
      (IndSpec_classArgsV L SS M ls N ps (IndSpec_adm L SS ls X))
End

(* Lean: Fragment.IndSpec.mem_adm  IndCommon.lean:197 *)
Theorem IndSpec_mem_adm:
  IndLib L ==> !SS ls X x.
    L.Mem x (IndSpec_adm L SS ls X) <=>
    L.Mem x X /\ (~IndSpec_z SS ls ==> x <> L.pt /\ ~L.Mem x L.pt)
Proof
  strip_tac >>
  `!A P z. L.Mem z (L.sep A P) <=> L.Mem z A /\ P z`
    by fs[IndLib_def, UnivLib_def, SetLib_def] >>
  rpt gen_tac >> Cases_on `IndSpec_z SS ls` >> simp[IndSpec_adm_def]
QED

(* Lean: Fragment.IndSpec.adm_true  IndCommon.lean:203 *)
Theorem IndSpec_adm_true:
  IndLib L ==> !SS ls. IndSpec_z SS ls ==> !X. IndSpec_adm L SS ls X = X
Proof
  rw[IndSpec_adm_def]
QED

(* Lean: Fragment.IndSpec.adm_sub  IndCommon.lean:206 *)
Theorem IndSpec_adm_sub:
  IndLib L ==> !SS ls X. SetLib_Sub L (IndSpec_adm L SS ls X) X
Proof
  strip_tac >> simp[SetLib_Sub_def, IndSpec_mem_adm]
QED

(* Lean: Fragment.IndSpec.adm_mono  IndCommon.lean:208 *)
Theorem IndSpec_adm_mono:
  IndLib L ==> !SS ls X Y. SetLib_Sub L X Y ==>
    SetLib_Sub L (IndSpec_adm L SS ls X) (IndSpec_adm L SS ls Y)
Proof
  strip_tac >> simp[SetLib_Sub_def, IndSpec_mem_adm] >> metis_tac[]
QED
