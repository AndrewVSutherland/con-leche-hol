Theory CL3_Model_Inductives_BlockHoleRead_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Prelude CLT_Kernel_Expr
  CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_ExprOps CL_Kernel_Expr_1 CLT_Term_Syntax
  CL_Verify_Denote_Lemmas_1 CLT_Kernel_CoreDefs CLT_Semantics_Tower_TowerKit CLT_Kernel_Env CL_Kernel_ExprOps_1
  CLT_Verify_Denote CL_Verify_Subst_1 CL_Verify_Shift_1 CLT_Verify_Shift CL3_Kernel_Inductives_Positivity_1
  CL3_Verify_Inductives_DirectGen_1 CL3_Verify_Inductives_DirectGen_2 CL3_Verify_Inductives_ReplaceApps_1
  CL3_Verify_Inductives_ReplaceApps_2 CL3_Verify_Inductives_ReplaceApps_3 CL3_Verify_Inductives_ReplaceApps_4
  CL3_Model_Inductives_BlockHoleRead_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Model.holeAbs_memberApp  Model_Inductives_BlockHoleRead.lean:260 *)
Theorem CL_Model_holeAbs_memberApp:
  !(ctx:CL_NestCtx).
    ALL_DISTINCT ctx.names ==>
    (!(t:num).
       t < LENGTH ctx.names ==>
       (!(fvsP:CL_Expr list).
          LENGTH fvsP = ctx.nP ==>
          (!(p:num) (x:CL_Expr). oEL p fvsP = SOME x ==> (?(ty:CL_Expr). x = CL_Expr_fvar p ty)) ==>
          (!(rest:CL_Expr list).
             CL_Model_holeAbs ctx
               (CL_Expr_mkAppN
                  (CL_Expr_const (CL_List_getD ctx.names t CL_Name_anonymous) (MAP CL_Level_param ctx.lps))
                  (fvsP ++ rest)) =
               CL_Expr_mkAppN (CL_Expr_fvar (ctx.nP + t) (CL_Expr_sort CL_Level_zero))
                 (MAP (CL_Model_holeAbs ctx) rest))))
Proof
  rpt strip_tac >>
  qabbrev_tac `us = MAP CL_Level_param ctx.lps` >>
  qabbrev_tac `c = CL_List_getD ctx.names t CL_Name_anonymous` >>
  qabbrev_tac `f = CL_nestCanonSub ctx.names us ctx.nP` >>
  qabbrev_tac `sh = CL_Expr_shiftFromN ctx.nP (LENGTH ctx.names)` >>
  `f c us = SOME (CL_Expr_fvar (ctx.nP + t) (CL_Expr_sort CL_Level_zero))` by
    (simp [Abbr`f`, CL_nestCanonSub_def, Abbr`c`] >>
     metis_tac [CL_Model_findIdxQ_beq_of_nodup, OPTION_MAP_DEF]) >>
  sg `CL_Expr_phAppQ 0 (CL_Expr_mkAppN (CL_Expr_const c us) (MAP sh fvsP)) ctx.nP = SOME (c,us)` >-
    (irule CL_Model_phAppQ_mkAppN_params >> simp [] >>
     rpt gen_tac >> simp [oEL_THM] >> rw [] >>
     `oEL p fvsP = SOME (EL p fvsP)` by simp [oEL_THM] >>
     qpat_x_assum `!p x. oEL p fvsP = SOME x ==> _` drule >> strip_tac >>
     simp [EL_MAP, Abbr`sh`] >>
     mp_tac (Q.SPECL [`(ctx:CL_NestCtx).nP`, `LENGTH (ctx:CL_NestCtx).names`, `p`, `ty`]
       CL_Expr_shiftFromN_fvar) >> simp []) >>
  simp [CL_Model_holeAbs_def, CL_Model_Expr_shiftFromN_mkAppN,
    CL_Model_Expr_shiftFromN_const, MAP_APPEND] >>
  unabbrev_all_tac >>
  drule_all CL_Expr_replaceApps_mkAppN_hit >>
  simp [MAP_MAP_o, combinTheory.o_DEF, GSYM CL_Model_holeAbs_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp []
QED

(* Lean: ConLeche.Model.denote_peel  Model_Inductives_BlockHoleRead.lean:287 *)
Theorem CL_Model_denote_peel:
  !(acval:CL_Name -> (CL_Name -> num) -> CL_Term_Term) (env:CL_Env) (phi:CL_Name -> num) (n:num) (e:CL_Expr) (D:num) (xs:CL_Expr list) (rest:CL_Expr) (gds:CL_Term_Term list) (B:CL_Term_Term).
    CL_openPisAtFvars n e D = SOME (xs, rest) ==>
    LENGTH gds = n ==>
    CL_Verify_denote acval env phi D e = SOME (CL_Semantics_mkPisAV gds B) ==>
    CL_Verify_denote acval env phi (D + n) rest = SOME B /\
    (!(l:num) (x:CL_Expr).
       oEL l xs = SOME x ==>
       CL_Verify_denote acval env phi (D + l) (CL_Expr_fvarTypeD x) =
         SOME (CL_List_getD gds l CL_Term_instInhabitedTerm))
Proof
  ntac 3 gen_tac >> Induct_on `n` >-
    (rw [CL_openPisAtFvars_def] >> gvs [CL_Semantics_mkPisAV_def, oEL_def]) >>
  rpt gen_tac >> Cases_on `e` >> simp [CL_openPisAtFvars_def, AllCaseEqs()] >>
  ntac 3 strip_tac >> Cases_on `gds` >> gvs [CL_Semantics_mkPisAV_def] >>
  drule CL_Verify_denote_forallE_inv >> simp [] >> strip_tac >> gvs [] >>
  first_x_assum drule >> disch_then (qspecl_then [`t`, `B`] mp_tac) >>
  simp [GSYM ADD_ASSOC, ADD1] >> strip_tac >> simp [] >>
  rpt gen_tac >> Cases_on `l` >>
  rw [oEL_def, CL_List_getD_def, CL_Option_getD_def, CL_Expr_fvarTypeD_def,
      ADD1] >>
  gvs [CL_Expr_fvarTypeD_def, CL_List_getD_def]
QED

(* Lean: ConLeche.Model.instPisWith_of_openPis  Model_Inductives_BlockHoleRead.lean:326 *)
Theorem CL_Model_instPisWith_of_openPis:
  !(n:num) (e:CL_Expr) (i:num) (fvs:CL_Expr list) (r:CL_Expr).
    CL_openPisAtFvars n e i = SOME (fvs, r) ==> CL_instPisWith fvs e = SOME r
Proof
  Induct >> simp [CL_openPisAtFvars_def, CL_instPisWith_def] >>
  rpt gen_tac >> Cases_on `e` >> simp [CL_openPisAtFvars_def, AllCaseEqs()] >>
  rw [] >> simp [CL_instPisWith_def] >> metis_tac []
QED

(* Lean: ConLeche.Model.instPisWith_erasedEq  Model_Inductives_BlockHoleRead.lean:346 *)
Theorem CL_Model_instPisWith_erasedEq:
  !(ass:CL_Expr list) (bs:CL_Expr list) (e:CL_Expr) (e':CL_Expr) (r:CL_Expr).
    CL_Model_Expr_ErasedEqL ass bs ==>
    CL_Expr_ErasedEq e e' ==>
    CL_instPisWith ass e = SOME r ==>
    (?(r':CL_Expr). CL_instPisWith bs e' = SOME r' /\ CL_Expr_ErasedEq r r')
Proof
  Induct >> Cases_on `bs` >> simp [CL_Model_Expr_ErasedEqL_def, CL_instPisWith_def] >>
  rpt gen_tac >> Cases_on `e` >> simp [CL_instPisWith_def] >>
  Cases_on `e'` >> simp [CL_Expr_ErasedEq_def, CL_instPisWith_def] >>
  rpt strip_tac >> first_x_assum irule >>
  metis_tac [CL_Expr_ErasedEq_instantiate1]
QED

(* Lean: ConLeche.Model.Expr.shiftFromN_eq_self_of_fvarsBelow  Model_Inductives_BlockHoleRead.lean:363 *)
Theorem CL_Model_Expr_shiftFromN_eq_self_of_fvarsBelow:
  !(p:num) (n:num) (e:CL_Expr). CL_Expr_fvarsBelow p e ==> CL_Expr_shiftFromN p n e = e
Proof
  gen_tac >> Induct >> simp [CL_Expr_shiftFromN_def, CL_Expr_shiftFrom_eq_self]
QED
