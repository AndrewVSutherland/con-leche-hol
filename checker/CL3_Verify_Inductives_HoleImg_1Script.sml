Theory CL3_Verify_Inductives_HoleImg_1
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Kernel_Expr
  CLT_Kernel_Name CLT3_Kernel_Inductives_Positivity CLT_Kernel_ExprOps CL3_Kernel_Inductives_Positivity_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.nestHoleImg_root_lt_nP  Verify_Inductives_HoleImg.lean:23 *)
Theorem CL_nestHoleImg_root_lt_nP:
  !(ctx:CL_NestCtx) (v:num). v < ctx.nP ==> CL_nestHoleImg ctx [] v = NONE
Proof
  rw [CL_nestHoleImg_def] >> decide_tac
QED

(* Lean: ConLeche.nestHoleImg_lt_nP  Verify_Inductives_HoleImg.lean:27 *)
Theorem CL_nestHoleImg_lt_nP:
  !(ctx:CL_NestCtx) (prog:CL_NestHole list) (v:num). v < ctx.nP ==> CL_nestHoleImg ctx prog v = NONE
Proof
  gen_tac >> Induct_on `prog` >- simp [CL_nestHoleImg_root_lt_nP] >>
  rpt strip_tac >>
  `v <> CL_NestCtx_hiAt ctx (LENGTH prog)` by
    (simp [CL_NestCtx_hiAt_def] >> decide_tac) >>
  simp [CL_nestHoleImg_def]
QED

(* Lean: ConLeche.nestHoleImg_ge  Verify_Inductives_HoleImg.lean:35 *)
Theorem CL_nestHoleImg_ge:
  !(ctx:CL_NestCtx) (prog:CL_NestHole list) (v:num).
    CL_NestCtx_hiAt ctx (LENGTH prog) <= v ==> CL_nestHoleImg ctx prog v = NONE
Proof
  gen_tac >> Induct_on `prog` >-
    (rw [CL_nestHoleImg_def] >> decide_tac) >>
  simp [LENGTH, CL_NestCtx_hiAt_def] >> rpt strip_tac >>
  `v <> CL_NestCtx_hiAt ctx (LENGTH prog)` by
    (simp [CL_NestCtx_hiAt_def] >> decide_tac) >>
  `ctx.nP + LENGTH ctx.names + LENGTH prog <= v` by decide_tac >>
  simp [CL_nestHoleImg_def] >>
  first_x_assum irule >> simp [CL_NestCtx_hiAt_def]
QED

(* Lean: ConLeche.nestHoleImg_suffix  Verify_Inductives_HoleImg.lean:46 *)
Theorem CL_nestHoleImg_suffix:
  !(ctx:CL_NestCtx) (X:CL_NestHole list) (anc:CL_NestHole list) (v:num).
    v < CL_NestCtx_hiAt ctx (LENGTH anc) ==> CL_nestHoleImg ctx (X ++ anc) v = CL_nestHoleImg ctx anc v
Proof
  gen_tac >> Induct_on `X` >> simp [] >> rpt strip_tac >>
  `v <> CL_NestCtx_hiAt ctx (LENGTH (X ++ anc))` by
    (fs [CL_NestCtx_hiAt_def, LENGTH_APPEND] >> decide_tac) >>
  simp [CL_nestHoleImg_def]
QED

(* Lean: ConLeche.nestHoleImg_frame  Verify_Inductives_HoleImg.lean:56 *)
Theorem CL_nestHoleImg_frame:
  !(ctx:CL_NestCtx) (prog:CL_NestHole list) (j:num) (h:CL_NestHole).
    oEL j (REVERSE prog) = SOME h ==>
    CL_nestHoleImg ctx prog (CL_NestCtx_hiAt ctx j) =
      SOME
        (CL_Expr_mkAppN (CL_Expr_const h.key.cname h.key.lvls)
           (MAP (\(x:CL_Expr). CL_Expr_replaceFVars (CL_nestHoleImg ctx (DROP (LENGTH prog - j) prog)) x)
              h.key.ds))
Proof
  gen_tac >> Induct_on `prog` >- simp [oEL_def] >>
  rpt strip_tac >>
  rename1 `CL_nestHoleImg ctx (hd::prog) (CL_NestCtx_hiAt ctx j)` >>
  Cases_on `j < LENGTH prog`
  >- (`oEL j (REVERSE prog) = SOME h'` by fs [oEL_EQ_EL, EL_APPEND_EQN] >>
      `CL_NestCtx_hiAt ctx j <> CL_NestCtx_hiAt ctx (LENGTH prog)` by
        (simp [CL_NestCtx_hiAt_def] >> decide_tac) >>
      `SUC (LENGTH prog) - j = SUC (LENGTH prog - j)` by decide_tac >>
      simp [CL_nestHoleImg_def, DROP_def]) >>
  `j = LENGTH prog` by (fs [oEL_EQ_EL] >> decide_tac) >>
  `h' = hd` by fs [oEL_EQ_EL, EL_APPEND_EQN] >>
  gvs [CL_nestHoleImg_def, DROP_def]
QED

(* Lean: ConLeche.nestHoleImg_hole  Verify_Inductives_HoleImg.lean:84 *)
Theorem CL_nestHoleImg_hole:
  !(ctx:CL_NestCtx) (prog:CL_NestHole list) (v:num).
    ctx.nP <= v ==>
    v < CL_NestCtx_hiAt ctx (LENGTH prog) ==>
    (?(e:CL_Expr). CL_nestHoleImg ctx prog v = SOME e)
Proof
  gen_tac >> Induct_on `prog` >- simp [CL_nestHoleImg_def] >>
  simp [] >> rpt strip_tac >>
  Cases_on `v = CL_NestCtx_hiAt ctx (LENGTH prog)` >> simp [CL_nestHoleImg_def] >>
  first_x_assum irule >>
  fs [CL_NestCtx_hiAt_def] >> decide_tac
QED

(* Lean: ConLeche.nestHoleImg_spine  Verify_Inductives_HoleImg.lean:103 *)
Theorem CL_nestHoleImg_spine:
  !(ctx:CL_NestCtx) (prog:CL_NestHole list) (v:num) (e:CL_Expr).
    CL_nestHoleImg ctx prog v = SOME e ==>
    (?(c:CL_Name) (us:CL_Level list) (args:CL_Expr list). e = CL_Expr_mkAppN (CL_Expr_const c us) args)
Proof
  gen_tac >> Induct_on `prog` >>
  rw [CL_nestHoleImg_def] >> gvs [AllCaseEqs()] >> metis_tac []
QED

(* Lean: ConLeche.Expr.mkAppN_ne_forallE  Verify_Inductives_HoleImg.lean:121 *)
Theorem CL_Expr_mkAppN_ne_forallE:
  !(args:CL_Expr list) (f:CL_Expr).
    (!(a:CL_Expr) (b:CL_Expr). f <> CL_Expr_forallE a b) ==>
    (!(a:CL_Expr) (b:CL_Expr). CL_Expr_mkAppN f args <> CL_Expr_forallE a b)
Proof
  Induct_on `args` >> simp [CL_Expr_mkAppN_def] >> metis_tac [CL_Expr_distinct]
QED
