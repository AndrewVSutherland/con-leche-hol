Theory CL3_Verify_Inductives_NestScope_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Prelude CLT_Kernel_Expr
  CLT_Kernel_Name CLT_Verify_Shift CLT_Kernel_ExprOps CLT3_Kernel_Inductives_Positivity CL_Verify_Leaves_1
  CL_Verify_Shift_2 CLT_Kernel_Env CL3_Kernel_Inductives_Positivity_1 CL3_Verify_Inductives_ReplaceApps_1
  CL3_Verify_Inductives_ReplaceApps_2 CL3_Verify_Inductives_ReplaceApps_3 CL3_Verify_Inductives_ReplaceApps_4
  CL3_Verify_Inductives_NestScope_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.fvarLeaves_replaceApps_replaceFVars_whole  Verify_Inductives_NestScope.lean:261 *)
Theorem CL_fvarLeaves_replaceApps_replaceFVars_whole:
  !(f:CL_Name -> CL_Level list -> CL_Expr option) (g:num -> CL_Expr option) (b:num) (k:num) (n:num).
    (!(c:CL_Name) (us:CL_Level list) (h:CL_Expr).
       f c us = SOME h ==> (?(i:num) (ty:CL_Expr). h = CL_Expr_fvar i ty /\ IS_SOME (g i))) ==>
    (!(i:num). i < n ==> IS_SOME (g i)) ==>
    (!(x:CL_Expr).
       CL_Expr_fvarsBelow n x ==>
       (!(l:num # CL_Expr).
          MEM l (CL_Expr_fvarLeaves (CL_Expr_replaceFVars g (CL_Expr_replaceApps f b k x))) ==>
          (?(i:num) (a:CL_Expr). g i = SOME a /\ MEM l (CL_Expr_fvarLeaves a))))
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  `!i. IS_SOME (g i) ==> !ty l.
    MEM l (CL_Expr_fvarLeaves (CL_Option_getD (g i) (CL_Expr_fvar i ty))) ==>
    ?j a. g j = SOME a /\ MEM l (CL_Expr_fvarLeaves a)` by
    (gen_tac >> Cases_on `g i` >> simp [CL_Option_getD_def] >> metis_tac []) >>
  `!e h. CL_Expr_appHoleQ f b k e = SOME h ==> !l.
    MEM l (CL_Expr_fvarLeaves (CL_Expr_replaceFVars g h)) ==>
    ?j a. g j = SOME a /\ MEM l (CL_Expr_fvarLeaves a)` by
    (rpt gen_tac >> disch_then (strip_assume_tac o MATCH_MP CL_Expr_appHoleQ_some) >>
     `?i ty. h = CL_Expr_fvar i ty /\ IS_SOME (g i)` by metis_tac [] >>
     gvs [CL_Expr_replaceFVars_def] >> metis_tac []) >>
  Induct >> simp [CL_Expr_replaceApps_app, CL_Expr_replaceApps_const] >>
  simp [CL_Expr_replaceApps_def, CL_Expr_fvarsBelow_def, CL_Expr_replaceFVars_def,
        CL_Expr_fvarLeaves_def, MEM_APPEND] >>
  rpt strip_tac >>
  TRY (qpat_x_assum `MEM _ _` mp_tac >> BasicProvers.TOP_CASE_TAC >>
       simp [CL_Expr_replaceFVars_def, CL_Expr_fvarLeaves_def, MEM_APPEND] >> rpt strip_tac) >>
  metis_tac []
QED

Theorem nestScope_keyMap_mem[local]:
  !params holes i a. CL_nestKeyMap params holes i = SOME a ==>
    MEM a params \/ MEM a holes
Proof
  rw [CL_nestKeyMap_def] >> fs [oEL_EQ_EL, EL_MEM]
QED

(* Lean: ConLeche.nestSeedOf_ds  Verify_Inductives_NestScope.lean:325 *)
Theorem CL_nestSeedOf_ds:
  !(ctx:CL_NestCtx) (holes:CL_Expr list).
    CL_nestHoles ctx = SOME holes ==>
    LENGTH ctx.params = ctx.nP ==>
    (!(II:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (nPc:num).
       (!(x:CL_Expr). MEM x ds ==> CL_Expr_fvarsBelow ctx.nP x) ==>
       (!(y:CL_Expr).
          MEM y (FST (CL_nestSeedOf ctx holes II us ds nPc)).ds ==>
          (!(l:num # CL_Expr).
             MEM l (CL_Expr_fvarLeaves y) ==>
             (?(a:CL_Expr). MEM a (ctx.params ++ holes) /\ MEM l (CL_Expr_fvarLeaves a))) /\
          ((!(x:CL_Expr). MEM x holes ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0) x) ==>
           (!(x:CL_Expr). MEM x ctx.params ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0) x) ==>
           CL_Expr_WScoped (CL_NestCtx_hiAt ctx 0) y)))
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  `LENGTH holes = LENGTH ctx.names` by metis_tac [CL_nestHoles_length] >>
  `!i. i < ctx.nP ==> IS_SOME (CL_nestKeyMap ctx.params holes i)` by
    fs [CL_nestKeyMap_def, oEL_THM] >>
  `!c v h. CL_nestCanonSub ctx.names (MAP CL_Level_param ctx.lps) ctx.nP c v = SOME h ==>
    ?i ty. h = CL_Expr_fvar i ty /\ IS_SOME (CL_nestKeyMap ctx.params holes i)` by
    (rpt gen_tac >> disch_then (strip_assume_tac o MATCH_MP CL_nestCanonSub_some) >>
     qexistsl_tac [`ctx.nP + m`, `CL_Expr_sort CL_Level_zero`] >>
     conj_tac >- asm_rewrite_tac [] >>
     `~(ctx.nP + m < LENGTH ctx.params)` by (fs [] >> decide_tac) >>
     fs [CL_nestKeyMap_def, oEL_THM]) >>
  rpt gen_tac >> disch_tac >> simp [CL_nestSeedOf_def, MEM_MAP, PULL_EXISTS] >>
  rw [] >> rename1 `MEM x ds` >>
  `CL_Expr_fvarsBelow ctx.nP x` by metis_tac [] >>
  `!l. MEM l (CL_Expr_fvarLeaves
    (CL_Expr_replaceFVars (CL_nestKeyMap ctx.params holes)
     (CL_Expr_replaceApps (CL_nestCanonSub ctx.names (MAP CL_Level_param ctx.lps) ctx.nP)
      0 ctx.nP x))) ==>
      ?a. MEM a (ctx.params ++ holes) /\ MEM l (CL_Expr_fvarLeaves a)` by
    (qx_gen_tac `leaf` >> disch_tac >>
     mp_tac (Q.SPECL
       [`CL_nestCanonSub ctx.names (MAP CL_Level_param ctx.lps) ctx.nP`,
        `CL_nestKeyMap (ctx:CL_NestCtx).params holes`, `0`,
        `(ctx:CL_NestCtx).nP`, `(ctx:CL_NestCtx).nP`]
       CL_fvarLeaves_replaceApps_replaceFVars_whole) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `x` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     disch_then (qspec_then `leaf` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >>
     strip_tac >> metis_tac [nestScope_keyMap_mem, MEM_APPEND]) >>
  TRY (irule CL_Expr_WScoped_of_leaves) >>
  metis_tac [CL_Expr_WScoped_leaves, MEM_APPEND]
QED

(* Lean: ConLeche.looseBVarsBounded_replaceFVars  Verify_Inductives_NestScope.lean:363 *)
Theorem CL_looseBVarsBounded_replaceFVars:
  !(g:num -> CL_Expr option).
    (!(i:num) (r:CL_Expr). g i = SOME r ==> CL_Expr_looseBVarsBounded 0 r) ==>
    (!(e:CL_Expr) (k:num).
       CL_Expr_looseBVarsBounded k e ==> CL_Expr_looseBVarsBounded k (CL_Expr_replaceFVars g e))
Proof
  gen_tac >> disch_tac >> Induct >>
  simp [CL_Expr_replaceFVars_def, CL_Expr_looseBVarsBounded_def] >>
  rpt strip_tac >>
  TRY (rename1 `CL_Option_getD (g i) (CL_Expr_fvar i ty)` >>
       Cases_on `g i` >> simp [CL_Option_getD_def, CL_Expr_looseBVarsBounded_def]) >>
  metis_tac [CL_Expr_looseBVarsBounded_mono, ZERO_LESS_EQ]
QED

(* Lean: ConLeche.nestSeedOf_closed  Verify_Inductives_NestScope.lean:406 *)
Theorem CL_nestSeedOf_closed:
  !(ctx:CL_NestCtx) (holes:CL_Expr list).
    CL_nestHoles ctx = SOME holes ==>
    (!(a:CL_Expr). MEM a ctx.params ==> (?(i:num) (ty:CL_Expr). a = CL_Expr_fvar i ty)) ==>
    (!(II:CL_Name) (us:CL_Level list) (ds:CL_Expr list) (nPc:num).
       (!(x:CL_Expr). MEM x ds ==> CL_Expr_looseBVarsBounded 0 x) ==>
       (!(y:CL_Expr).
          MEM y (FST (CL_nestSeedOf ctx holes II us ds nPc)).ds ==> CL_Expr_looseBVarsBounded 0 y))
Proof
  rpt gen_tac >> disch_tac >> disch_tac >>
  `!i r. CL_nestKeyMap ctx.params holes i = SOME r ==> CL_Expr_looseBVarsBounded 0 r` by
    (rpt gen_tac >> disch_then (strip_assume_tac o MATCH_MP nestScope_keyMap_mem) >>
     metis_tac [CL_nestHoles_mem, CL_Expr_looseBVarsBounded_def]) >>
  `!c v r. CL_nestCanonSub ctx.names (MAP CL_Level_param ctx.lps) ctx.nP c v = SOME r ==>
    CL_Expr_looseBVarsBounded 0 r` by
    (rpt gen_tac >> disch_then (strip_assume_tac o MATCH_MP CL_nestCanonSub_some) >>
     gvs [CL_Expr_looseBVarsBounded_def]) >>
  rpt gen_tac >> disch_tac >> simp [CL_nestSeedOf_def, MEM_MAP, PULL_EXISTS] >>
  rw [] >> rename1 `MEM x ds` >>
  `CL_Expr_looseBVarsBounded 0 x` by metis_tac [] >>
  `CL_Expr_looseBVarsBounded 0
    (CL_Expr_replaceApps (CL_nestCanonSub ctx.names (MAP CL_Level_param ctx.lps) ctx.nP)
     0 ctx.nP x)` by
    (irule CL_Expr_looseBVarsBounded_replaceApps >> metis_tac []) >>
  irule CL_looseBVarsBounded_replaceFVars >> metis_tac []
QED
