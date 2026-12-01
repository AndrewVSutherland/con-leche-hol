Theory CL3_BlockUnique
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CLT3_Cached_CoreC CLT3_Cached_StateC CLT3_Kernel_Core CL_T3Lemmas
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* ---- tactic machinery for CL_Cached_block_unique ---- *)
val bu_members = ["reduceNatI","iotaCertsFullIAux","iotaCertsFullI","defEqListI","iotaIndexOkI","defeqSpineI",
  "proofIrrelI","propIrrelI","structEtaCertWithI","structEtaFullI","structEtaExpandI","structEtaCertI",
  "isPropTypeI","unitLikeFieldsI","unitLikeStructI","unitLikeLoopI","structUnitCertI","etaCertI",
  "stuckIrrelI","formerSortLoopI","formerNeverZeroI","familyNeverZeroI","iotaCase3I","majorToCtorI",
  "litMajorToCtorI","projLitToCtorI","prepareMajorI","iotaRecI","reduceProjCoreI","whnfAppI","whnfStuckI",
  "whnfCoreStepI","whnfCoreLoopI","whnfCoreBodyI","defeqArgI","inferSpineI","inferSpineIOI","whnfLoopI",
  "whnfBodyI","ensureSortI","checkGuardRowsI","projGuardSortI","checkProjRowsI","checkProjGuardI",
  "inferLamsLeafI","inferLamsI","inferPisLeafI","inferPisI","inferBodyI","inferBodyIOI",
  "defeqBindersInnerI","defeqDomainI","defeqBindersI","quickDefEqI","defeqOffsetI","tryUnfoldProjAppI",
  "deltaQuickI","lazyDeltaStepI","lazyDeltaReductionI","lazyDeltaProjReductionI","defeqProjPairI",
  "defeqStuckI","defeqLazyI","defeqBodyI"];
val bu_entries = ["whnfCoreI","whnfI","inferI","defeqI","defeqEI"];
(* structurally recursive members: index (1-based, after lv) of the decreasing argument *)
val bu_rec = [("defEqListI",2),("structEtaExpandI",1),("formerSortLoopI",2),("whnfCoreLoopI",3),
  ("inferSpineI",5),("inferSpineIOI",4),("whnfLoopI",2),("checkGuardRowsI",2),("inferLamsI",3),
  ("inferPisI",3),("defeqBindersI",2),("lazyDeltaReductionI",2),("lazyDeltaProjReductionI",4)];

fun bu_cl f = prim_mk_const {Thy = "CLT3_Cached_CoreC", Name = "CL_Cached_" ^ f};
fun bu_def f = DB.fetch "CLT3_Cached_CoreC" ("CL_Cached_" ^ f ^ "_def");
val bu_lv = mk_var ("lv", numSyntax.num);

(* goal "!mode fe eager y1..ym. X mode fe eager N y1..ym = CL mode fe eager N y1..ym" *)
fun bu_goal X C N =
  let val (dom, _) = strip_fun (type_of X)
      val mode = mk_var ("mode", el 1 dom) and fe = mk_var ("fe", el 2 dom) and eager = mk_var ("eager", el 3 dom)
      (* drop the state argument (last) *)
      val ytys = List.take (List.drop (dom, 4), length dom - 5)
      val ys = mapi (fn i => fn ty => mk_var ("y" ^ Int.toString (i + 1), ty)) ytys
      val pre = [mode, fe, eager, N]
  in list_mk_forall ([mode, fe, eager] @ ys, mk_eq (list_mk_comb (X, pre @ ys), list_mk_comb (C, pre @ ys))) end;

(* !mode fe eager ys. A ys = B ys  ==>  !mode fe eager. A = B *)
fun bu_ext th =
  let val (vs, _) = strip_forall (concl th)
      val (pre, ys) = (List.take (vs, 3), List.drop (vs, 3))
      val th1 = SPECL vs th
  in GENL pre (foldr (fn (y, t) => EXT (GEN y t)) th1 ys) end;

fun bu_Induct (g as (_, w)) =
  (HO_MATCH_MP_TAC (if listSyntax.is_list_type (type_of (fst (dest_forall w))) then listTheory.list_induction
                    else numTheory.INDUCTION) >> CONJ_TAC) g;
fun bu_top f (g as (asl, _)) = f (ASSUME (hd asl)) g;
fun bu_ihtac f = gen_tac >> disch_then f;
fun bu_unfold eqf deff =
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [eqf])) >> CONV_TAC (RAND_CONV (ONCE_REWRITE_CONV [deff]));
fun bu_simp ths = SIMP_TAC bool_ss [LET_THM, pairTheory.UNCURRY_DEF] >> SIMP_TAC (srw_ss ()) ths;
fun bu_nonrec eqf deff ths = rpt gen_tac >> bu_unfold eqf deff >> REWRITE_TAC ths;

(* induction on the j-th quantified variable of the goal *)
fun bu_rec_tac j eqf deff ths : tactic = fn (asl, w) =>
  let val (vs, _) = strip_forall w
      val yj = el j vs
      val others = filter (fn v => v !~ yj) vs
      val step = rpt gen_tac >> bu_unfold eqf deff
  in (rpt gen_tac >> MAP_EVERY (fn v => SPEC_TAC (v, v)) (rev others) >> SPEC_TAC (yj, yj) >>
      bu_Induct >| [step >> bu_simp ths,
                 bu_ihtac (fn ih => step >> bu_simp (ih :: ths))]) (asl, w)
  end;

(* iotaCertsFullIAux: induction on the argument list; the [] accumulator case first *)
fun bu_iota_tac eqf deff ths : tactic = fn (asl, w) =>
  let val (vs, _) = strip_forall w
      val yj = el 7 vs   (* mode fe eager depth ty acc args *)
      val others = filter (fn v => v !~ yj) vs
      val step = rpt gen_tac >> bu_unfold eqf deff
      fun nil_goal (_, w) =
        let val (vs, b) = strip_forall w
            val acc = List.last vs
        in list_mk_forall (filter (fn v => v !~ acc) vs, subst [acc |-> mk_const ("NIL", type_of acc)] b) end
  in (rpt gen_tac >> MAP_EVERY (fn v => SPEC_TAC (v, v)) (rev others) >> SPEC_TAC (yj, yj) >>
      bu_Induct >| [step >> bu_simp ths,
                 bu_ihtac (fn ih => fn g =>
                   (SUBGOAL_THEN (nil_goal g) (fn lem => step >> bu_simp (lem :: ih :: ths))
                    >- (step >> bu_simp (ih :: ths))) g)]) (asl, w)
  end;

(* whnfAppI: induction on LENGTH args - i *)
val bu_lt0 = DECIDE ``!a b. a - b = 0 ==> ~(b < a)``;
val bu_ltS = DECIDE ``!a b k. a - b = SUC k ==> b < a /\ (a - (b + 1) = k)``;
fun bu_app_tac eqf deff ths : tactic = fn (asl, w) =>
  let val (vs, b) = strip_forall w   (* mode fe eager depth v args i *)
      val args = el 6 vs and i = el 7 vs
      val k = mk_var ("k", numSyntax.num)
      val d = numSyntax.mk_minus (listSyntax.mk_length args, i)
      val w' = mk_forall (k, list_mk_forall (vs, mk_imp (mk_eq (d, k), b)))
      val step = bu_unfold eqf deff
      val lem = TAC_PROOF ((asl, w'),
        bu_Induct >| [rpt gen_tac >> disch_then (fn c => step >> bu_simp (MATCH_MP bu_lt0 c :: ths)),
                   bu_ihtac (fn ih => rpt gen_tac >> disch_then (fn c =>
                     let val [c1, c2] = CONJUNCTS (MATCH_MP bu_ltS c)
                     in step >> bu_simp (EQT_INTRO c1 :: c2 :: ih :: ths) end))])
      val th = GENL vs (MP (SPECL (d :: vs) lem) (REFL d))
  in ACCEPT_TAC th (asl, w) end;

(* the unitLike group: !f. Loop f /\ Fields f /\ Struct f  (mode fe eager outermost) *)
fun bu_unitlike Xs eqs ths asl =
  let val [XF, XS, XL] = Xs and [eF, eS, eL] = eqs
      val [dF, dS, dL] = map bu_def ["unitLikeFieldsI", "unitLikeStructI", "unitLikeLoopI"]
      val [CF, CS, CL] = map bu_cl ["unitLikeFieldsI", "unitLikeStructI", "unitLikeLoopI"]
      val gF = bu_goal XF CF bu_lv and gS = bu_goal XS CS bu_lv and gL = bu_goal XL CL bu_lv
      val (mfe, bF) = strip_forall gF
      val [mode, fe, eager, ulf, n, dp, t] = mfe
      val f = mk_var ("f", numSyntax.num)
      fun inst g = let val (vs, b) = strip_forall g
                       val (v4, rest) = (el 4 vs, List.drop (vs, 4))
                   in list_mk_forall (rest, subst [v4 |-> f] b) end
      val gL' = inst gL and gF' = inst gF and gS' = inst gS
      val big = list_mk_forall ([mode, fe, eager], mk_forall (f, list_mk_conj [gL', gF', gS']))
      fun body ihs =
        conj_asm1_tac >- (rpt gen_tac >> bu_unfold eL dL >> bu_simp (ihs @ ths)) >>
        bu_top (fn la =>
          conj_asm1_tac >- bu_rec_tac 1 eF dF (la :: ths) >>
          bu_top (fn lb => rpt gen_tac >> bu_unfold eS dS >> bu_simp (la :: lb :: ths)))
      val lem = TAC_PROOF ((asl, big),
        ntac 3 gen_tac >> bu_Induct >| [body [], bu_ihtac (fn ih => body [ih])])
      val [l1, l2, l3] = CONJUNCTS (SPEC_ALL lem)
      fun fix l = GENL [mode, fe, eager] (GEN f l)
  in (fix l1, fix l2, fix l3) end;

fun bu_flgoal X C N =
  let val (vs, _) = strip_forall (bu_goal X C N)
      val m = List.take (vs, 3)
  in list_mk_forall (m, mk_eq (list_mk_comb (X, m @ [N]), list_mk_comb (C, m @ [N]))) end;

fun bu_say s = (print (s ^ "\n"); TextIO.flushOut TextIO.stdOut);

fun bu_main (asl, w) =
  let val concs = strip_conj w
      fun xof f = lhs (valOf (List.find (fn c => #Name (dest_thy_const (rhs c)) = "CL_Cached_" ^ f) concs))
      fun eqof X = ASSUME (valOf (List.find (fn h =>
                     (let val b = snd (strip_forall h) in fst (strip_comb (lhs b)) ~~ X end) handle HOL_ERR _ => false) asl))
      val Elv = list_mk_conj (map (fn e => bu_flgoal (xof e) (bu_cl e) bu_lv) bu_entries)
      val asl' = Elv :: asl
      val eths = CONJUNCTS (ASSUME Elv)
      fun go [] ths = ths
        | go (f :: fs) ths =
          if f = "unitLikeStructI" orelse f = "unitLikeLoopI" then go fs ths
          else if f = "unitLikeFieldsI" then
            let val Xs = map xof ["unitLikeFieldsI", "unitLikeStructI", "unitLikeLoopI"]
                val (a, b, c) = (bu_unitlike Xs (map eqof Xs) ths asl' handle e => (bu_say ("FAIL unitLike: " ^ exnMessage e); raise e))
            in bu_say f; go fs (map bu_ext [a, b, c] @ ths) end
          else
            let val X = xof f and C = bu_cl f
                val eqf = eqof X and deff = bu_def f
                val tac = case List.find (fn (n, _) => n = f) bu_rec of
                            SOME (_, j) => bu_rec_tac (j + 3) eqf deff ths
                          | NONE => if f = "iotaCertsFullIAux" then bu_iota_tac eqf deff ths
                                    else if f = "whnfAppI" then bu_app_tac eqf deff ths
                                    else bu_nonrec eqf deff ths
                val t0 = Time.now ()
                val th = TAC_PROOF ((asl', bu_goal X C bu_lv), tac) handle e => (bu_say ("FAIL " ^ f ^ ": " ^ exnMessage e); raise e)
            in bu_say (f ^ " " ^ Time.toString (Time.- (Time.now (), t0))); go fs (bu_ext th :: ths) end
      val mths = go bu_members eths
      fun entry N ths e =
        let val X = xof e
        in bu_ext (TAC_PROOF ((asl', bu_goal X (bu_cl e) N),
                      rpt gen_tac >> bu_unfold (eqof X) (bu_def e) >> bu_simp ths)) end
      val E0 = LIST_CONJ (map (entry numSyntax.zero_tm []) bu_entries)
      val _ = bu_say "E0"
      val ES = LIST_CONJ (map (entry (numSyntax.mk_suc bu_lv) mths) bu_entries)
      val _ = bu_say "ES"
      val Eall = TAC_PROOF ((asl, mk_forall (bu_lv, Elv)),
                   bu_Induct >| [ACCEPT_TAC E0, MATCH_ACCEPT_TAC (GEN bu_lv (DISCH Elv ES))])
      val ElvT = SPEC bu_lv Eall
      fun final th =
        let val th1 = SPEC_ALL (PROVE_HYP ElvT th)  (* X mode fe eager lv = C mode fe eager lv *)
            val (X, args) = strip_comb (lhs (concl th1))
        in foldr (fn (v, t) => EXT (GEN v t)) th1 args end
      val finals = map final (mths @ map (fn e => e) (CONJUNCTS (ASSUME Elv)))
  in REWRITE_TAC finals (asl, w) end;


(* Secondary top statement (trusted_t3/TOP_STATEMENTS.txt): the 69 recursion equations of the checker's mutual block
   determine the functions.  Do not change the statement. *)
Theorem CL_Cached_block_unique:
!(X_reduceNatI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr option # CL_Cached_CState) CL_Except)
 (X_iotaCertsFullIAux : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_iotaCertsFullI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_defEqListI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_iotaIndexOkI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> num -> num -> CL_Expr -> CL_Expr list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_defeqSpineI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_proofIrrelI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_propIrrelI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_structEtaCertWithI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_structEtaFullI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_structEtaExpandI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_structEtaCertI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_isPropTypeI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_unitLikeFieldsI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_unitLikeStructI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_unitLikeLoopI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_structUnitCertI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_etaCertI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_stuckIrrelI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_formerSortLoopI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Level option # CL_Cached_CState) CL_Except)
 (X_formerNeverZeroI : CL_CheckMode -> CL_FEnv -> bool -> num -> CL_ConstantVal -> CL_IndCaps -> CL_Level list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_familyNeverZeroI : CL_CheckMode -> CL_FEnv -> bool -> num -> CL_ConstantVal -> CL_IndCaps -> CL_Level list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_iotaCase3I : CL_CheckMode -> CL_FEnv -> bool -> num -> (CL_Name -> CL_ConstantInfo option) -> bool -> CL_Name -> CL_Level list -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_majorToCtorI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Name -> bool -> CL_RecRule list -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Cached_MajorView # CL_Cached_CState) CL_Except)
 (X_litMajorToCtorI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
 (X_projLitToCtorI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
 (X_prepareMajorI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Name -> bool -> CL_RecRule list -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Cached_MajorView # CL_Cached_CState) CL_Except)
 (X_iotaRecI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Name -> CL_Level list -> CL_ConstantVal -> num -> num -> bool -> CL_RecRule list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, CL_Expr option # CL_Cached_CState) CL_Except)
 (X_reduceProjCoreI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Name -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr option # CL_Cached_CState) CL_Except)
 (X_whnfAppI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr list -> num -> CL_Cached_CState -> (CL_CheckError, CL_WhnfStep # CL_Cached_CState) CL_Except)
 (X_whnfStuckI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_WhnfStep # CL_Cached_CState) CL_Except)
 (X_whnfCoreStepI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_WhnfStep # CL_Cached_CState) CL_Except)
 (X_whnfCoreLoopI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> num -> CL_Expr list -> CL_Expr list -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
 (X_whnfCoreBodyI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
 (X_defeqArgI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_inferSpineI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> CL_Expr -> CL_Expr list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
 (X_inferSpineIOI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
 (X_whnfLoopI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
 (X_whnfBodyI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
 (X_ensureSortI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Level # CL_Cached_CState) CL_Except)
 (X_checkGuardRowsI : CL_CheckMode -> CL_FEnv -> bool -> num -> CL_Level -> (num # CL_Expr) list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
 (X_projGuardSortI : CL_CheckMode -> CL_FEnv -> bool -> num -> CL_ConstantVal -> CL_IndCaps -> CL_Level list -> CL_Cached_CState -> (CL_CheckError, CL_Level option # CL_Cached_CState) CL_Except)
 (X_checkProjRowsI : CL_CheckMode -> CL_FEnv -> bool -> num -> CL_ProjEntry -> CL_Level list -> CL_Level -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
 (X_checkProjGuardI : CL_CheckMode -> CL_FEnv -> bool -> num -> CL_ProjEntry -> CL_Level list -> CL_Cached_CState -> (CL_CheckError, unit # CL_Cached_CState) CL_Except)
 (X_inferLamsLeafI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> CL_Expr -> num -> CL_Expr list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
 (X_inferLamsI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> num -> CL_Expr -> num -> CL_Expr list -> CL_Expr list -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
 (X_inferPisLeafI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> CL_Expr -> num -> CL_Expr list -> CL_Level list -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
 (X_inferPisI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> num -> CL_Expr -> num -> CL_Expr list -> CL_Level list -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
 (X_inferBodyI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
 (X_inferBodyIOI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
 (X_defeqBindersInnerI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_defeqDomainI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr list -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_defeqBindersI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> num -> CL_Expr list -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_quickDefEqI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool option # CL_Cached_CState) CL_Except)
 (X_defeqOffsetI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool option # CL_Cached_CState) CL_Except)
 (X_tryUnfoldProjAppI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr option # CL_Cached_CState) CL_Except)
 (X_deltaQuickI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_DeltaStep # CL_Cached_CState) CL_Except)
 (X_lazyDeltaStepI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_DeltaStep # CL_Cached_CState) CL_Except)
 (X_lazyDeltaReductionI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_LazyRes # CL_Cached_CState) CL_Except)
 (X_lazyDeltaProjReductionI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Name -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_defeqProjPairI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_defeqStuckI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_defeqLazyI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_defeqBodyI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_whnfCoreI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
 (X_whnfI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
 (X_inferI : CL_CheckMode -> CL_FEnv -> bool -> num -> bool -> num -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, CL_Expr # CL_Cached_CState) CL_Except)
 (X_defeqI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except)
 (X_defeqEI : CL_CheckMode -> CL_FEnv -> bool -> num -> num -> CL_Expr -> CL_Expr -> CL_Cached_CState -> (CL_CheckError, bool # CL_Cached_CState) CL_Except).
  (!a b c cn depth e eager err f1 f2 fe lv maxNatSize mode n n1 n2 opp r r1 us w w1 w2 w3 w4 w5 w6 w7 x xdo_jp xr.
     X_reduceNatI mode (fe:CL_FEnv) eager lv depth e =
       (case e of
          CL_Expr_app f1 b =>
              (case f1 of
                 CL_Expr_const c us =>
                     (case us of
                        w1 :: w2 => CL_StateT_pure NONE
                      | [] =>
                            CL_StateT_bind (CL_StateT_pure c) (\cn.
                            if cn = CL_natSuccName /\ fe.natLit then
                              CL_StateT_bind (X_whnfI mode fe eager lv depth b) (\w.
                              CL_StateT_bind (CL_StateT_pure (CL_Cached_rawNatLitCQ w)) (\r.
                              case r of
                                SOME n =>
                                    CL_StateT_bind CL_Cached_maxNatSizeM (\maxNatSize.
                                    let xdo_jp = (\xr.
                                             CL_StateT_bind (CL_StateT_pure (CL_Expr_lit (CL_Literal_natVal (n + 1)))) (\r1.
                                             CL_StateT_pure (SOME r1))) in
                                    if CL_Cached_natSizeBytes (n + 1) > maxNatSize then
                                      CL_StateT_bind (CL_StateT_throw CL_Cached_natNumeralTooBig) (\xr.
                                      xdo_jp xr)
                                    else
                                      xdo_jp ())
                              | NONE => CL_StateT_pure NONE))
                            else
                              CL_StateT_pure NONE))
               | CL_Expr_app f2 a =>
                     (case f2 of
                        CL_Expr_const c us =>
                            (case us of
                               w3 :: w4 => CL_StateT_pure NONE
                             | [] =>
                                   (case CL_Cached_NatBinOp_ofNameQ c of
                                      SOME opp =>
                                          CL_StateT_bind (X_whnfI mode fe eager lv depth a) (\w1.
                                          CL_StateT_bind (CL_StateT_pure (CL_Cached_rawNatLitCQ w1)) (\r.
                                          case r of
                                            SOME n1 =>
                                                CL_StateT_bind (X_whnfI mode fe eager lv depth b) (\w2.
                                                CL_StateT_bind (CL_StateT_pure (CL_Cached_rawNatLitCQ w2)) (\r1.
                                                case r1 of
                                                  SOME n2 =>
                                                      CL_StateT_bind CL_Cached_maxNatSizeM (\maxNatSize.
                                                      case CL_Cached_natOpRefusal maxNatSize opp n1 n2 of
                                                        SOME err => CL_StateT_throw err
                                                      | NONE =>
                                                            CL_StateT_bind (CL_StateT_pure
                                                                 (CL_Cached_NatBinOp_result opp n1 n2)) (\x.
                                                            let xdo_jp = (\xr. CL_StateT_pure (SOME x)) in
                                                            if CL_Cached_natResultRefused maxNatSize opp x then
                                                              CL_StateT_bind (CL_StateT_throw CL_Cached_natNumeralTooBig) (\xr.
                                                              xdo_jp xr)
                                                            else
                                                              xdo_jp ()))
                                                | NONE => CL_StateT_pure NONE))
                                          | NONE => CL_StateT_pure NONE))
                                    | NONE => CL_StateT_pure NONE))
                      | w5 => CL_StateT_pure NONE)
               | w6 => CL_StateT_pure NONE)
        | w7 => CL_StateT_pure NONE)) /\
  (!acc arg body depth dom dom' eager fe lv mode r rest ta ty ty' w1 w2 w3 w4 w5 w6 x x1 x2.
     X_iotaCertsFullIAux mode (fe:CL_FEnv) eager lv depth x x1 x2 =
       (case (x, x1, x2) of
          (w1, w2, []) => CL_StateT_pure T
        | (ty, acc, arg :: rest) =>
              (case ty of
                 CL_Expr_forallE dom body =>
                     CL_StateT_bind (CL_Cached_instListM dom acc 0) (\dom'.
                     CL_StateT_bind (X_inferI mode fe eager lv F depth arg) (\ta.
                     CL_StateT_bind (X_defeqI mode fe eager lv depth ta dom') (\r.
                     if r then
                       X_iotaCertsFullIAux mode fe eager lv depth body (arg :: acc) rest
                     else
                       CL_StateT_pure F)))
               | CL_Expr_bvar w3 =>
                     (case acc of
                        [] => CL_StateT_pure F
                      | w4 :: w5 =>
                            CL_StateT_bind (CL_Cached_instListM ty acc 0) (\ty'.
                            X_iotaCertsFullIAux mode fe eager lv depth ty' [] (arg :: rest)))
               | w6 => CL_StateT_pure F))) /\
  (!args depth eager fe lv mode ty.
     X_iotaCertsFullI mode (fe:CL_FEnv) eager lv depth ty args =
       X_iotaCertsFullIAux mode fe eager lv depth ty [] args) /\
  (!a ass b bs depth eager fe lv mode r w1 w2 x x1.
     X_defEqListI mode (fe:CL_FEnv) eager lv depth x x1 =
       (case (x, x1) of
          ([], []) => CL_StateT_pure T
        | (a :: ass, b :: bs) =>
              CL_StateT_bind (X_defeqI mode fe eager lv depth a b) (\r.
              if r then X_defEqListI mode fe eager lv depth ass bs else CL_StateT_pure F)
        | (w1, w2) => CL_StateT_pure F)) /\
  (!cnP depth eager fe idx lv mI margs mode r rP resArgs residual tyCtor.
     X_iotaIndexOkI mode (fe:CL_FEnv) eager lv depth mI rP cnP tyCtor margs idx =
       (if mI = rP then
          CL_StateT_pure T
        else
          CL_StateT_bind (CL_Cached_piResidualM tyCtor margs) (\r.
          case r of
            SOME residual =>
                CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC residual)) (\resArgs.
                X_defEqListI mode fe eager lv depth (DROP cnP resArgs) idx)
          | NONE => CL_StateT_pure F))) /\
  (!a aargs b bargs depth eager fe lv mode n n' r us us' w1 w2 w3.
     X_defeqSpineI mode (fe:CL_FEnv) eager lv depth a b =
       (case CL_Expr_getAppFn a of
          CL_Expr_const n us =>
              (case CL_Expr_getAppFn b of
                 CL_Expr_const n' us' =>
                     CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC a)) (\aargs.
                     CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC b)) (\bargs.
                     if n = n' /\ LENGTH aargs = LENGTH bargs then
                       CL_StateT_bind (CL_Cached_isEquivListLM us us') (\r.
                       case r of
                         SOME T => X_defEqListI mode fe eager lv depth (REVERSE aargs) (REVERSE bargs)
                       | w1 => CL_StateT_pure F)
                     else
                       CL_StateT_pure F))
               | w2 => CL_StateT_pure F)
        | w3 => CL_StateT_pure F)) /\
  (!a b depth eager fe lv mode okA okB r r1 ta tb tta ttb uT vT w1 w2 wtta wttb z z1.
     X_proofIrrelI mode (fe:CL_FEnv) eager lv depth a b =
       CL_StateT_bind (X_inferI mode fe eager lv T depth a) (\ta.
       CL_StateT_bind (X_inferI mode fe eager lv T depth ta) (\tta.
       CL_StateT_bind (X_whnfI mode fe eager lv depth tta) (\wtta.
       case wtta of
         CL_Expr_sort uT =>
             CL_StateT_bind (CL_StateT_pure CL_Level_zero) (\z.
             CL_StateT_bind (CL_Cached_isEquivLM uT z) (\r.
             CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r) (\okA.
             CL_StateT_bind (X_inferI mode fe eager lv T depth b) (\tb.
             CL_StateT_bind (X_inferI mode fe eager lv T depth tb) (\ttb.
             CL_StateT_bind (X_whnfI mode fe eager lv depth ttb) (\wttb.
             case wttb of
               CL_Expr_sort vT =>
                   CL_StateT_bind (CL_StateT_pure CL_Level_zero) (\z1.
                   CL_StateT_bind (CL_Cached_isEquivLM vT z1) (\r1.
                   CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r1) (\okB.
                   CL_StateT_pure (okA /\ okB))))
             | w1 => CL_StateT_pure F))))))
       | w2 => CL_StateT_pure F)))) /\
  (!a b depth eager fe lv mode okA okB r r1 ta tb tta ttb uT vT w1 w2 wtta wttb z z1.
     X_propIrrelI mode (fe:CL_FEnv) eager lv depth a b =
       (if CL_notProofFast (CL_FEnv_findQ fe) (CL_FEnv_findTableQ fe) a \/
           CL_notProofFast (CL_FEnv_findQ fe) (CL_FEnv_findTableQ fe) b then
          CL_StateT_pure F
        else if CL_isProofFast (CL_FEnv_findQ fe) (CL_FEnv_findTableQ fe) a /\
           CL_isProofFast (CL_FEnv_findQ fe) (CL_FEnv_findTableQ fe) b then
          CL_StateT_pure T
        else
          CL_StateT_bind (X_inferI mode fe eager lv T depth a) (\ta.
          CL_StateT_bind (X_inferI mode fe eager lv T depth ta) (\tta.
          CL_StateT_bind (X_whnfI mode fe eager lv depth tta) (\wtta.
          case wtta of
            CL_Expr_sort uT =>
                CL_StateT_bind (CL_StateT_pure CL_Level_zero) (\z.
                CL_StateT_bind (CL_Cached_isEquivLM uT z) (\r.
                CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r) (\okA.
                CL_StateT_bind (X_inferI mode fe eager lv T depth b) (\tb.
                CL_StateT_bind (X_inferI mode fe eager lv T depth tb) (\ttb.
                CL_StateT_bind (X_whnfI mode fe eager lv depth ttb) (\wttb.
                case wttb of
                  CL_Expr_sort vT =>
                      CL_StateT_bind (CL_StateT_pure CL_Level_zero) (\z1.
                      CL_StateT_bind (CL_Cached_isEquivLM vT z1) (\r1.
                      CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r1) (\okB.
                      CL_StateT_pure (okA /\ okB))))
                | w1 => CL_StateT_pure F))))))
          | w2 => CL_StateT_pure F))))) /\
  (!TT Tn a aargs b c caps cn cnF cnP cvT cvc depth eager fe lv mode projs r r1 r2 targs tbl us us' w1 w2 w3 w4 w5 wtb.
     X_structEtaCertWithI mode (fe:CL_FEnv) eager lv depth a b wtb =
       (case CL_Expr_getAppFn a of
          CL_Expr_const c us =>
              CL_StateT_bind (CL_StateT_pure c) (\cn.
              case CL_FEnv_findQ fe cn of
                SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF w1) =>
                    CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC a)) (\aargs.
                    if LENGTH aargs = cnP + cnF then
                      case CL_Expr_getAppFn wtb of
                        CL_Expr_const TT us' =>
                            CL_StateT_bind (CL_StateT_pure TT) (\Tn.
                            case CL_FEnv_findQ fe Tn of
                              SOME (CL_ConstantInfo_indInfo cvT caps) =>
                                  (case CL_FEnv_findTableQ fe Tn of
                                     SOME (tbl:CL_ProjTable) =>
                                         CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC wtb)) (\targs.
                                         if caps.eta /\
                                            tbl.ctor = cn /\
                                            LENGTH targs = tbl.numParams /\
                                            LENGTH us' = LENGTH cvT.levelParams /\
                                            cvc.levelParams = cvT.levelParams then
                                           CL_StateT_bind (CL_Cached_isEquivListLM us us') (\r.
                                           CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r) (\r1.
                                           if r1 then
                                             CL_StateT_bind (X_defEqListI mode fe eager lv depth
                                                  (TAKE tbl.numParams aargs)
                                                  targs) (\r2.
                                             if r2 then
                                               CL_StateT_bind (CL_Cached_projNodesI TT b (COUNT_LIST tbl.numFields)) (\projs.
                                               X_defEqListI mode fe eager lv depth
                                                 (DROP tbl.numParams aargs)
                                                 projs)
                                             else
                                               CL_StateT_pure F)
                                           else
                                             CL_StateT_pure F))
                                         else
                                           CL_StateT_pure F)
                                   | NONE => CL_StateT_pure F)
                            | w2 => CL_StateT_pure F)
                      | w3 => CL_StateT_pure F
                    else
                      CL_StateT_pure F)
              | w4 => CL_StateT_pure F)
        | w5 => CL_StateT_pure F)) /\
  (!a b depth eager fe lv mode sh tb wtb.
     X_structEtaFullI mode (fe:CL_FEnv) eager lv depth a b =
       CL_StateT_bind (CL_StateT_pure (CL_Cached_etaCtorShapeC fe a)) (\sh.
       if sh then
         CL_StateT_bind (X_inferI mode fe eager lv T depth b) (\tb.
         CL_StateT_bind (X_whnfI mode fe eager lv depth tb) (\wtb.
         X_structEtaCertWithI mode fe eager lv depth a b wtb))
       else
         CL_StateT_pure F)) /\
  (!a b body body' depth dom eager fe fv k lv mode w1 w2 w3 w4 w5 w6 x x1 x2 x3 x4.
     X_structEtaExpandI mode (fe:CL_FEnv) eager lv x x1 x2 x3 x4 =
       (case (x, x1, x2, x3, x4) of
          (0, depth, a, b, w1) => X_structEtaFullI mode fe eager lv depth a b
        | (SUC k, depth, a, b, CL_Expr_forallE dom body) =>
              CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth dom)) (\fv.
              CL_StateT_bind (CL_Cached_inst1M body fv 0) (\body'.
              X_structEtaExpandI mode fe eager lv k (depth + 1) (CL_Expr_app a fv) (CL_Expr_app b fv) body'))
        | (SUC w2, w3, w4, w5, w6) => CL_StateT_pure F)) /\
  (!a b depth eager fe k lv mode r sh ta tb.
     X_structEtaCertI mode (fe:CL_FEnv) eager lv depth a b =
       CL_StateT_bind (CL_StateT_pure (CL_Cached_etaCtorShapeC fe a)) (\sh.
       if sh then
         X_structEtaFullI mode fe eager lv depth a b
       else
         case CL_Cached_etaCtorPartialC fe a of
           SOME k =>
               (if ~CL_Expr_ioNeutral b then
                  CL_StateT_pure F
                else
                  CL_StateT_bind (X_inferI mode fe eager lv T depth a) (\ta.
                  CL_StateT_bind (X_inferI mode fe eager lv T depth b) (\tb.
                  CL_StateT_bind (X_defeqI mode fe eager lv depth tb ta) (\r.
                  if r then X_structEtaExpandI mode fe eager lv k depth a b ta else CL_StateT_pure F))))
         | NONE => CL_StateT_pure F)) /\
  (!TT depth eager fe lv mode r tt u w w1 z.
     X_isPropTypeI mode (fe:CL_FEnv) eager lv depth TT =
       CL_StateT_bind (X_inferI mode fe eager lv T depth TT) (\tt.
       CL_StateT_bind (X_whnfI mode fe eager lv depth tt) (\w.
       case w of
         CL_Expr_sort u =>
             CL_StateT_bind (CL_StateT_pure CL_Level_zero) (\z.
             CL_StateT_bind (CL_Cached_isEquivLM u z) (\r. CL_liftFueled (CL_Str "level comparison") r))
       | w1 => CL_StateT_pure F))) /\
  (!body body' depth dom eager fe lv mode n r r1 ulf w1 w2 w3 w4 w5 x x1 x2.
     X_unitLikeFieldsI mode (fe:CL_FEnv) eager lv ulf x x1 x2 =
       (case (x, x1, x2) of
          (0, w1, w2) => CL_StateT_pure T
        | (SUC n, depth, CL_Expr_forallE dom body) =>
              CL_StateT_bind (X_isPropTypeI mode fe eager lv depth dom) (\r.
              if r then
                CL_StateT_bind (CL_Cached_inst1M body (CL_Expr_fvar depth dom) 0) (\body'.
                X_unitLikeFieldsI mode fe eager lv ulf n (depth + 1) body')
              else
                CL_StateT_bind (X_unitLikeLoopI mode fe eager lv ulf depth dom) (\r1.
                if r1 then
                  CL_StateT_bind (CL_Cached_inst1M body (CL_Expr_fvar depth dom) 0) (\body'.
                  X_unitLikeFieldsI mode fe eager lv ulf n (depth + 1) body')
                else
                  CL_StateT_pure F))
        | (SUC w3, w4, w5) => CL_StateT_pure F)) /\
  (!depth eager fe lv mode n tele ulf w.
     X_unitLikeStructI mode (fe:CL_FEnv) eager lv ulf depth w =
       (case CL_Cached_unitLikeShapeF fe w of
          SOME (tele, n) => X_unitLikeFieldsI mode fe eager lv ulf n depth tele
        | NONE => CL_StateT_pure F)) /\
  (!TT body body' depth dom eager fe fuel lv mode w w1 w2 w3 x x1 x2.
     X_unitLikeLoopI mode (fe:CL_FEnv) eager lv x x1 x2 =
       (case (x, x1, x2) of
          (0, w1, w2) => CL_StateT_pure F
        | (SUC fuel, depth, TT) =>
              CL_StateT_bind (X_whnfI mode fe eager lv depth TT) (\w.
              case w of
                CL_Expr_forallE dom body =>
                    CL_StateT_bind (CL_Cached_inst1M body (CL_Expr_fvar depth dom) 0) (\body'.
                    X_unitLikeLoopI mode fe eager lv fuel (depth + 1) body')
              | w3 => X_unitLikeStructI mode fe eager lv fuel depth w))) /\
  (!a b depth eager fe lv mode r ta tb wta wtb.
     X_structUnitCertI mode (fe:CL_FEnv) eager lv depth a b =
       CL_StateT_bind (X_inferI mode fe eager lv T depth a) (\ta.
       CL_StateT_bind (X_whnfI mode fe eager lv depth ta) (\wta.
       if CL_Expr_isForallE wta /\ ~CL_Expr_ioNeutral a then
         CL_StateT_pure F
       else
         CL_StateT_bind (X_unitLikeLoopI mode fe eager lv CL_unitLikeFuel depth wta) (\r.
         if r then
           CL_StateT_bind (X_inferI mode fe eager lv T depth b) (\tb.
           CL_StateT_bind (X_whnfI mode fe eager lv depth tb) (\wtb.
           if CL_Expr_isForallE wtb /\ ~CL_Expr_ioNeutral b then
             CL_StateT_pure F
           else
             X_defeqI mode fe eager lv depth wta wtb))
         else
           CL_StateT_pure F)))) /\
  (!b b1 ba body1 cod2 depth eager fe fv lv mode r r1 r2 t1 t2 tb ty1 ty2 w1 wtb xdo_jp xr.
     X_etaCertI mode (fe:CL_FEnv) eager lv depth ty1 body1 b =
       (if ~CL_Expr_ioNeutral b then
          CL_StateT_pure F
        else
          CL_StateT_bind (X_inferI mode fe eager lv T depth b) (\tb.
          CL_StateT_bind (X_whnfI mode fe eager lv depth tb) (\wtb.
          case wtb of
            CL_Expr_forallE ty2 cod2 =>
                CL_StateT_bind (X_defeqI mode fe eager lv depth ty2 ty1) (\r.
                if r then
                  CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth ty1)) (\fv.
                  CL_StateT_bind (CL_Cached_inst1M body1 fv 0) (\b1.
                  CL_StateT_bind (CL_StateT_pure (CL_Expr_app b fv)) (\ba.
                  CL_StateT_bind (X_defeqI mode fe eager lv (depth + 1) b1 ba) (\r1.
                  if r1 then
                    let xdo_jp = (\xr. CL_StateT_pure T) in
                    if CL_CheckMode_verifiedChecks mode then
                      CL_StateT_bind (X_inferI mode fe eager lv F (depth + 1) b1) (\t1.
                      CL_StateT_bind (CL_Cached_inst1M cod2 fv 0) (\t2.
                      CL_StateT_bind (X_defeqI mode fe eager lv (depth + 1) t1 t2) (\r2.
                      if r2 then xdo_jp () else CL_StateT_pure F)))
                    else
                      xdo_jp ()
                  else
                    CL_StateT_pure F))))
                else
                  CL_StateT_pure F)
          | w1 => CL_StateT_pure F)))) /\
  (!a b depth eager fe lv mode r r1 r2.
     X_stuckIrrelI mode (fe:CL_FEnv) eager lv depth a b =
       CL_StateT_bind (X_structEtaCertI mode fe eager lv depth a b) (\r.
       if r then
         CL_StateT_pure T
       else
         CL_StateT_bind (X_structEtaCertI mode fe eager lv depth b a) (\r1.
         if r1 then
           CL_StateT_pure T
         else
           CL_StateT_bind (X_structUnitCertI mode fe eager lv depth a b) (\r2.
           if r2 then CL_StateT_pure T else X_proofIrrelI mode fe eager lv depth a b)))) /\
  (!b b' d dom e eager fe lv mode n s w w1 w2 x x1 x2.
     X_formerSortLoopI mode (fe:CL_FEnv) eager lv x x1 x2 =
       (case (x, x1, x2) of
          (d, 0, e) =>
              CL_StateT_bind (X_whnfI mode fe eager lv d e) (\w.
              case w of CL_Expr_sort s => CL_StateT_pure (SOME s) | w1 => CL_StateT_pure NONE)
        | (d, SUC n, e) =>
              CL_StateT_bind (X_whnfI mode fe eager lv d e) (\w.
              case w of
                CL_Expr_forallE dom b =>
                    CL_StateT_bind (CL_Cached_inst1M b (CL_Expr_fvar d dom) 0) (\b'.
                    X_formerSortLoopI mode fe eager lv (d + 1) n b')
              | w2 => CL_StateT_pure NONE))) /\
  (!caps cvT eager fe lv mode oo s ty us w1.
     X_formerNeverZeroI mode (fe:CL_FEnv) eager lv (cvT:CL_ConstantVal) (caps:CL_IndCaps) us =
       (case CL_formerResSort cvT.type of
          SOME w1 => CL_StateT_pure (CL_formerNeverZero cvT us)
        | NONE =>
              CL_StateT_bind (CL_Cached_instLevelParamsM cvT.levelParams us cvT.type) (\ty.
              CL_StateT_bind (X_formerSortLoopI mode fe eager lv 0 (caps.nparams + caps.nIdx) ty) (\oo.
              case oo of
                SOME s => CL_StateT_pure (CL_PropWhen_isNever (CL_Level_zeronessOf s))
              | NONE => CL_StateT_pure F)))) /\
  (!caps cvT eager fe lv mode us.
     X_familyNeverZeroI mode (fe:CL_FEnv) eager lv (cvT:CL_ConstantVal) (caps:CL_IndCaps) us =
       (if caps.neverZero then CL_StateT_pure T else X_formerNeverZeroI mode fe eager lv cvT caps us)) /\
  (!caps cvT eager fe findQ induct isK lv mode nz us.
     X_iotaCase3I mode (fe:CL_FEnv) eager lv findQ isK induct us =
       (if isK then
          CL_StateT_pure F
        else
          case CL_ctorFamily findQ induct of
            SOME ((cvT:CL_ConstantVal), (caps:CL_IndCaps)) =>
                (if LENGTH cvT.levelParams = LENGTH us then
                   CL_StateT_bind (X_formerNeverZeroI mode fe eager lv cvT caps us) (\nz.
                   CL_StateT_pure (~nz))
                 else
                   CL_StateT_pure T)
          | NONE => CL_StateT_pure T)) /\
  (!T' TI TT caps cnP ctorI cvT cvj depth eager fab fe h isK lv major margs mode projs r r1 r2 r3 rl rules tbl tfab tmaj tmaj0 ust ustL v w1 w2 w3 w4 w5 w6 w7 xrecName.
     X_majorToCtorI mode (fe:CL_FEnv) eager lv depth xrecName isK (rules:CL_RecRule list) major =
       CL_StateT_bind (CL_StateT_pure (CL_Cached_ctorViewC fe major)) (\v.
       if CL_Cached_MajorView_isCtor v then
         CL_StateT_pure v
       else
         case rules of
           [(rl:CL_RecRule)] =>
               (case CL_FEnv_findQ fe rl.ctor of
                  SOME (CL_ConstantInfo_ctorInfo cvj cnP w1 TT) =>
                      (case CL_FEnv_findQ fe TT of
                         SOME (CL_ConstantInfo_indInfo cvT caps) =>
                             (if isK then
                                CL_StateT_bind (X_inferI mode fe eager lv T depth major) (\tmaj0.
                                CL_StateT_bind (X_whnfI mode fe eager lv depth tmaj0) (\tmaj.
                                case CL_Expr_getAppFn tmaj of
                                  CL_Expr_const T' ust =>
                                      CL_StateT_bind (CL_StateT_pure (T' = TT)) (\r.
                                      if r /\ LENGTH cvj.levelParams = LENGTH ust then
                                        CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC tmaj)) (\margs.
                                        if cnP <= LENGTH margs then
                                          CL_StateT_bind (CL_StateT_pure rl.ctor) (\ctorI.
                                          CL_StateT_bind (CL_StateT_pure (CL_Expr_const ctorI ust)) (\h.
                                          CL_StateT_bind (CL_Cached_mkAppNM h (TAKE cnP margs)) (\fab.
                                          CL_StateT_bind (CL_StateT_pure
                                               ((CL_Expr_wscopedBC depth fab /\
                                                 CL_Expr_looseBVarsBounded 0 fab) /\
                                                CL_Expr_leafGuard fab major)) (\r1.
                                          if r1 then
                                            CL_StateT_bind (X_inferI mode fe eager lv T depth fab) (\tfab.
                                            CL_StateT_bind (X_defeqI mode fe eager lv depth tmaj tfab) (\r2.
                                            if r2 then
                                              CL_StateT_bind (CL_Cached_certAtI mode
                                                   (X_proofIrrelI mode fe eager lv depth fab major)) (\r3.
                                              if r3 then
                                                CL_StateT_pure (CL_Cached_ctorViewC fe fab)
                                              else
                                                CL_StateT_pure (CL_Cached_MajorView_stuck major))
                                            else
                                              CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                                          else
                                            CL_StateT_pure (CL_Cached_MajorView_stuck major)))))
                                        else
                                          CL_StateT_pure (CL_Cached_MajorView_stuck major))
                                      else
                                        CL_StateT_pure (CL_Cached_MajorView_stuck major))
                                | w2 => CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                              else
                                case CL_etaRescueTableQ (CL_FEnv_findTableQ fe TT) rl.ctor cvj cvT caps of
                                  SOME (tbl:CL_ProjTable) =>
                                      CL_StateT_bind (X_inferI mode fe eager lv T depth major) (\tmaj0.
                                      CL_StateT_bind (X_whnfI mode fe eager lv depth tmaj0) (\tmaj.
                                      case CL_Expr_getAppFn tmaj of
                                        CL_Expr_const T' ust =>
                                            CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC tmaj)) (\margs.
                                            CL_StateT_bind (CL_StateT_pure ust) (\ustL.
                                            CL_StateT_bind (CL_StateT_pure (T' = TT)) (\r.
                                            if r /\
                                               LENGTH margs = tbl.numParams /\
                                               LENGTH ust = LENGTH cvT.levelParams then
                                              CL_StateT_bind (X_familyNeverZeroI mode fe eager lv cvT caps ustL) (\r1.
                                              if r1 then
                                                CL_StateT_bind (CL_StateT_pure TT) (\TI.
                                                CL_StateT_bind (CL_Cached_projNodesI TI major (COUNT_LIST tbl.numFields)) (\projs.
                                                CL_StateT_bind (CL_StateT_pure tbl.ctor) (\ctorI.
                                                CL_StateT_bind (CL_StateT_pure (CL_Expr_const ctorI ust)) (\h.
                                                CL_StateT_bind (CL_Cached_mkAppNM h (margs ++ projs)) (\fab.
                                                CL_StateT_bind (CL_StateT_pure
                                                     ((CL_Expr_wscopedBC depth fab /\
                                                       CL_Expr_looseBVarsBounded 0 fab) /\
                                                      CL_Expr_leafGuard fab major)) (\r2.
                                                if r2 then
                                                  CL_StateT_pure (CL_Cached_ctorViewC fe fab)
                                                else
                                                  CL_StateT_pure (CL_Cached_MajorView_stuck major)))))))
                                              else
                                                CL_StateT_pure (CL_Cached_MajorView_stuck major))
                                            else
                                              CL_StateT_pure (CL_Cached_MajorView_stuck major))))
                                      | w3 => CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                                | NONE =>
                                      (if TT = CL_andName then
                                         CL_StateT_bind (X_inferI mode fe eager lv T depth major) (\tmaj0.
                                         CL_StateT_bind (X_whnfI mode fe eager lv depth tmaj0) (\tmaj.
                                         case CL_Expr_getAppFn tmaj of
                                           CL_Expr_const T' ust =>
                                               CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC tmaj)) (\margs.
                                               CL_StateT_bind (CL_StateT_pure (T' = TT)) (\r.
                                               if r /\
                                                  LENGTH margs = cnP /\
                                                  LENGTH cvj.levelParams = LENGTH ust /\
                                                  CL_FEnv_andRescueSlotsF fe rl.ctor cnP then
                                                 CL_StateT_bind (CL_StateT_pure TT) (\TI.
                                                 CL_StateT_bind (CL_Cached_projNodesI TI major [0; 1]) (\projs.
                                                 CL_StateT_bind (CL_StateT_pure rl.ctor) (\ctorI.
                                                 CL_StateT_bind (CL_StateT_pure (CL_Expr_const ctorI ust)) (\h.
                                                 CL_StateT_bind (CL_Cached_mkAppNM h (margs ++ projs)) (\fab.
                                                 CL_StateT_bind (CL_StateT_pure
                                                      ((CL_Expr_wscopedBC depth fab /\
                                                        CL_Expr_looseBVarsBounded 0 fab) /\
                                                       CL_Expr_leafGuard fab major)) (\r1.
                                                 if r1 then
                                                   CL_StateT_bind (X_inferI mode fe eager lv T depth fab) (\tfab.
                                                   CL_StateT_bind (X_defeqI mode fe eager lv depth tmaj tfab) (\r2.
                                                   if r2 then
                                                     CL_StateT_bind (CL_Cached_certAtI mode
                                                          (X_proofIrrelI mode fe eager lv depth fab major)) (\r3.
                                                     if r3 then
                                                       CL_StateT_pure (CL_Cached_ctorViewC fe fab)
                                                     else
                                                       CL_StateT_pure (CL_Cached_MajorView_stuck major))
                                                   else
                                                     CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                                                 else
                                                   CL_StateT_pure (CL_Cached_MajorView_stuck major)))))))
                                               else
                                                 CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                                         | w4 => CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                                       else
                                         CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                       | w5 => CL_StateT_pure (CL_Cached_MajorView_stuck major))
                | w6 => CL_StateT_pure (CL_Cached_MajorView_stuck major))
         | w7 => CL_StateT_pure (CL_Cached_MajorView_stuck major))) /\
  (!depth e eager fe lv mode s w1 x.
     X_litMajorToCtorI mode (fe:CL_FEnv) eager lv depth e =
       (case e of
          CL_Expr_lit (CL_Literal_strVal s) =>
              (if fe.strLit then
                 CL_StateT_bind (CL_StateT_pure (CL_strLitToConstructor s)) (\x.
                 X_whnfI mode fe eager lv depth x)
               else
                 CL_StateT_pure e)
        | w1 => CL_Cached_litToCtorIfNatI fe e)) /\
  (!depth e eager fe lv mode s w1 x.
     X_projLitToCtorI mode (fe:CL_FEnv) eager lv depth e =
       (case e of
          CL_Expr_lit (CL_Literal_strVal s) =>
              (if fe.strLit then
                 CL_StateT_bind (CL_StateT_pure (CL_strLitToConstructor s)) (\x.
                 X_whnfI mode fe eager lv depth x)
               else
                 CL_StateT_pure e)
        | w1 => CL_StateT_pure e)) /\
  (!depth eager fe isK lv major major0 major1 mode recName rules vE xdo_jp.
     X_prepareMajorI mode (fe:CL_FEnv) eager lv depth recName isK (rules:CL_RecRule list) major =
       (if isK then
          X_majorToCtorI mode fe eager lv depth recName isK rules major
        else
          let xdo_jp = (\vE.
                   if CL_Cached_MajorView_isCtor vE /\ ~CL_Expr_isNatSuccApp (CL_Cached_MajorView_expr vE) then
                     CL_StateT_pure vE
                   else
                     CL_StateT_bind (X_whnfI mode fe eager lv depth (CL_Cached_MajorView_expr vE)) (\major0.
                     CL_StateT_bind (X_litMajorToCtorI mode fe eager lv depth major0) (\major1.
                     X_majorToCtorI mode fe eager lv depth recName isK rules major1))) in
          if CL_Expr_isStrLit major then
            CL_StateT_bind (CL_StateT_pure (CL_Cached_MajorView_stuck major)) (\vE. xdo_jp vE)
          else
            CL_StateT_bind (X_majorToCtorI mode fe eager lv depth recName isK rules major) (\vE. xdo_jp vE))) /\
  (!args argsL body c cj cmpArgs cmpLvls cnP cv cvj depth eager fe induct isK lv lvls mI major margs margsL mode oL pins r r' r1 r2 r3 r4 rP rl rules tyCtor us usj w1 w2 w3 w4 w5 xdo_jp.
     X_iotaRecI mode (fe:CL_FEnv) eager lv depth c us (cv:CL_ConstantVal) mI rP isK (rules:CL_RecRule list)
       args =
       (if IS_SOME (CL_Expr_peelPis (mI + 1) cv.type) then
          CL_StateT_bind (X_prepareMajorI mode fe eager lv depth c isK rules (CL_Cached_spineArg args mI)) (\r.
          case r of
            CL_Cached_MajorView_ctor major cj usj cvj cnP w1 induct =>
                (case FIND (\(r':CL_RecRule). r'.ctor = cj) rules of
                   SOME (rl:CL_RecRule) =>
                       CL_StateT_bind (CL_StateT_pure (CL_Cached_getAppArgsArr major)) (\margs.
                       if LENGTH margs = cnP + rl.nfields then
                         CL_StateT_bind (CL_Cached_certAtI mode
                              (if CL_iotaNoCert (CL_FEnv_findQ fe) isK induct
                                    (CL_recFireLevelCount rl cvj.levelParams) then
                                 CL_StateT_pure T
                               else
                                 let xdo_jp = (\cmpLvls.
                                          CL_StateT_bind (X_iotaCase3I mode fe eager lv (CL_FEnv_findQ fe) isK induct
                                               cmpLvls) (\r1.
                                          if r1 then
                                            CL_StateT_bind (CL_Cached_isEquivListLM usj cmpLvls) (\oL.
                                            CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") oL) (\r2.
                                            if r2 then
                                              CL_StateT_bind (CL_StateT_pure (TAKE (mI + 1) args)) (\argsL.
                                              CL_StateT_bind (CL_StateT_pure margs) (\margsL.
                                              let xdo_jp = (\cmpArgs.
                                                       CL_StateT_bind (X_defEqListI mode fe eager lv depth
                                                            (TAKE cnP margsL)
                                                            cmpArgs) (\r3.
                                                       if r3 then
                                                         CL_StateT_bind (CL_Cached_constTyAtM fe cj cj usj) (\tyCtor.
                                                         CL_StateT_bind (X_iotaCertsFullI mode fe eager lv depth tyCtor
                                                              margsL) (\r4.
                                                         if r4 then
                                                           X_iotaIndexOkI mode fe eager lv depth mI rP cnP
                                                             tyCtor
                                                             margsL
                                                             (DROP rP (TAKE mI argsL))
                                                         else
                                                           CL_StateT_pure F))
                                                       else
                                                         CL_StateT_pure F)) in
                                              case rl.fire of
                                                CL_RecRuleFire_nested w2 pins =>
                                                    CL_StateT_bind (CL_Cached_pinArgsI cv.levelParams us (TAKE rP argsL)
                                                         (rP - 1)
                                                         pins) (\cmpArgs.
                                                    xdo_jp cmpArgs)
                                              | CL_RecRuleFire_plain =>
                                                    CL_StateT_bind (CL_StateT_pure (TAKE cnP argsL)) (\cmpArgs.
                                                    xdo_jp cmpArgs)
                                              | CL_RecRuleFire_levels w3 =>
                                                    CL_StateT_bind (CL_StateT_pure (TAKE cnP argsL)) (\cmpArgs.
                                                    xdo_jp cmpArgs)))
                                            else
                                              CL_StateT_pure F))
                                          else
                                            CL_StateT_pure T)) in
                                 case rl.fire of
                                   CL_RecRuleFire_nested lvls w4 =>
                                       CL_StateT_bind (CL_Cached_substLevelTreesM cv.levelParams us lvls) (\cmpLvls.
                                       xdo_jp cmpLvls)
                                 | CL_RecRuleFire_plain =>
                                       CL_StateT_bind (CL_Cached_substLevelTreesM cv.levelParams us
                                            (MAP CL_Level_param cvj.levelParams)) (\cmpLvls.
                                       xdo_jp cmpLvls)
                                 | CL_RecRuleFire_levels lvls =>
                                       CL_StateT_bind (CL_Cached_substLevelTreesM cv.levelParams us lvls) (\cmpLvls.
                                       xdo_jp cmpLvls))) (\r1.
                         if r1 then
                           CL_StateT_bind (CL_Cached_ruleBodyAtM fe c cj c cj us) (\body.
                           CL_StateT_pure
                             (SOME
                                (CL_Expr_instantiateRev body
                                   (CL_Cached_iotaVals args (MIN rP (mI + 1)) margs cnP)
                                   0)))
                         else
                           CL_StateT_pure NONE)
                       else
                         CL_StateT_pure NONE)
                 | NONE => CL_StateT_pure NONE)
          | CL_Cached_MajorView_stuck w5 => CL_StateT_pure NONE)
        else
          CL_StateT_pure NONE)) /\
  (!arg args bvar0 c depth e' eager entry fe i k lv mode r sn snn us w1.
     X_reduceProjCoreI mode (fe:CL_FEnv) eager lv depth sn i c =
       CL_StateT_bind (X_projLitToCtorI mode fe eager lv depth c) (\e'.
       CL_StateT_bind (CL_StateT_pure sn) (\snn.
       case CL_FEnv_findProjQ fe snn i of
         SOME (entry:CL_ProjEntry) =>
             (case CL_Expr_getAppFn e' of
                CL_Expr_const k us =>
                    CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC e')) (\args.
                    CL_StateT_bind (CL_StateT_pure (k = entry.ctor)) (\r.
                    if r /\
                       i < entry.numFields /\
                       LENGTH args = entry.numParams + entry.numFields /\
                       LENGTH us = LENGTH entry.levelParams then
                      CL_StateT_bind (CL_StateT_pure (CL_Expr_mkBvar 0)) (\bvar0.
                      let arg = CL_List_getD args (entry.numParams + i) bvar0 in
                      if CL_Cached_projCertAtF fe (CL_CheckMode_verifiedChecks mode) k args then
                        CL_StateT_pure (SOME arg)
                      else
                        CL_StateT_pure NONE)
                    else
                      CL_StateT_pure NONE))
              | w1 => CL_StateT_pure NONE)
       | NONE => CL_StateT_pure NONE))) /\
  (!args body c cv depth e'' eager fa fe i isK lv mI mode r rP rules us v w1 w2 w3 w4.
     X_whnfAppI mode (fe:CL_FEnv) eager lv depth v args i =
       (if i < LENGTH args then
          case v of
            CL_Expr_lam w1 body => CL_Cached_betaPeelI mode fe eager lv depth body i args (i + 1)
          | w2 =>
                CL_StateT_bind (CL_StateT_pure (CL_Expr_app v (EL i args))) (\fa.
                case CL_Expr_getAppFn fa of
                  CL_Expr_const c us =>
                      (case CL_FEnv_findQ fe c of
                         SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) =>
                             (if CL_Cached_iotaNumArgs fa 0 = mI + 1 /\ LENGTH us = LENGTH cv.levelParams then
                                CL_StateT_bind (X_iotaRecI mode fe eager lv depth c us cv mI rP isK rules
                                     (CL_Cached_getAppArgsArr fa)) (\r.
                                case r of
                                  SOME e'' =>
                                      CL_StateT_pure
                                        (CL_WhnfStep_cont
                                           (CL_Cached_mkAppRange e'' args (i + 1) (LENGTH args)))
                                | NONE => X_whnfAppI mode fe eager lv depth fa args (i + 1))
                              else
                                X_whnfAppI mode fe eager lv depth fa args (i + 1))
                       | w3 => X_whnfAppI mode fe eager lv depth fa args (i + 1))
                | w4 => X_whnfAppI mode fe eager lv depth fa args (i + 1))
        else
          CL_StateT_pure (CL_WhnfStep_done v))) /\
  (!args c cv depth e e'' eager fe h isK lv mI mode r rP rules us w1 w2.
     X_whnfStuckI mode (fe:CL_FEnv) eager lv depth h e =
       (case h of
          CL_Expr_const c us =>
              (case CL_FEnv_findQ fe c of
                 SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) =>
                     (if LENGTH us = LENGTH cv.levelParams /\ mI + 1 <= CL_Cached_iotaNumArgs e 0 then
                        CL_StateT_bind (CL_StateT_pure (CL_Cached_getAppArgsArr e)) (\args.
                        CL_StateT_bind (X_iotaRecI mode fe eager lv depth c us cv mI rP isK rules args) (\r.
                        case r of
                          SOME e'' =>
                              CL_StateT_pure
                                (CL_WhnfStep_cont (CL_Cached_mkAppRange e'' args (mI + 1) (LENGTH args)))
                        | NONE => CL_StateT_pure (CL_WhnfStep_done e)))
                      else
                        CL_StateT_pure (CL_WhnfStep_done e))
               | w1 => CL_StateT_pure (CL_WhnfStep_done e))
        | w2 => CL_StateT_pure (CL_WhnfStep_done e))) /\
  (!args b c cheap depth e e' eager fe h i lv m' mode pe r sn v w1 w10 w11 w12 w13 w14 w2 w3 w4 w5 w6 w7 w8 w9 xdo_jp.
     X_whnfCoreStepI mode (fe:CL_FEnv) eager lv cheap depth h e =
       (case e of
          CL_Expr_sort w1 => CL_StateT_pure (CL_WhnfStep_done e)
        | CL_Expr_fvar w2 w3 => CL_StateT_pure (CL_WhnfStep_done e)
        | CL_Expr_forallE w4 w5 => CL_StateT_pure (CL_WhnfStep_done e)
        | CL_Expr_lam w6 w7 => CL_StateT_pure (CL_WhnfStep_done e)
        | CL_Expr_const w8 w9 => CL_StateT_pure (CL_WhnfStep_done e)
        | CL_Expr_lit w10 => CL_StateT_pure (CL_WhnfStep_done e)
        | CL_Expr_app w11 w12 =>
              (if CL_Cached_isStuckHeadC h then
                 X_whnfStuckI mode fe eager lv depth h e
               else
                 CL_StateT_bind (CL_StateT_pure (CL_Cached_getAppArgsArr e)) (\args.
                 CL_StateT_bind (X_whnfCoreI mode fe eager lv cheap depth h) (\v.
                 X_whnfAppI mode fe eager lv depth v args 0)))
        | CL_Expr_proj sn i pe =>
              (let xdo_jp = (\c.
                        CL_StateT_bind (X_reduceProjCoreI mode fe eager lv depth sn i c) (\r.
                        case r of
                          SOME m' => CL_StateT_pure (CL_WhnfStep_cont m')
                        | NONE => CL_StateT_pure (CL_WhnfStep_done e))) in
               if cheap then
                 CL_StateT_bind (X_whnfCoreI mode fe eager lv T depth pe) (\c. xdo_jp c)
               else
                 CL_StateT_bind (X_whnfI mode fe eager lv depth pe) (\c. xdo_jp c))
        | CL_Expr_letE w13 v b =>
              CL_StateT_bind (CL_Cached_inst1M b v 0) (\e'. CL_StateT_pure (CL_WhnfStep_cont e'))
        | CL_Expr_bvar w14 =>
              CL_StateT_throw (CL_CheckError_notImplemented (CL_Str "whnf beyond the supported fragment")))) /\
  (!cheap depth e e' eager fe h key lv mode n pend pendC r r1 safe st v w1 w2 w3 x x1 x2 x3 xr.
     X_whnfCoreLoopI mode (fe:CL_FEnv) eager lv cheap depth x x1 x2 x3 =
       (case (x, x1, x2, x3) of
          (0, w1, w2, w3) =>
              CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: whnfCore loop"))
        | (SUC n, pend, pendC, e) =>
              (if CL_Cached_whnfCoreEasy e then
                 CL_StateT_bind (CL_Cached_storeChainI cheap pend pendC e) (\xr. CL_StateT_pure e)
               else
                 let h = CL_Expr_getAppFn e in
                 let key = CL_Cached_whnfCoreKeyC h e in
                 CL_StateT_bind (if key then CL_Cached_whnfCoreLookupI cheap e else CL_StateT_pure NONE) (\r.
                 case r of
                   SOME r1 =>
                       CL_StateT_bind (CL_Cached_storeChainI cheap pend [] r1) (\xr. CL_StateT_pure r1)
                 | NONE =>
                       (let safe = CL_Cached_whnfCoreCheapSafeC h e in
                        CL_StateT_bind (X_whnfCoreStepI mode fe eager lv cheap depth h e) (\r1.
                        case r1 of
                          CL_WhnfStep_done v =>
                              (let st = (~cheap /\ CL_Cached_whnfCoreStoresDone key e v) in
                               CL_StateT_bind (CL_Cached_storeChainI cheap (CL_Cached_pushKey st e pend)
                                    (CL_Cached_pushCheapKey safe st e pendC)
                                    v) (\xr.
                               CL_StateT_pure v))
                        | CL_WhnfStep_cont e' =>
                              (let st = (~cheap /\ key) in
                               X_whnfCoreLoopI mode fe eager lv cheap depth n (CL_Cached_pushKey st e pend)
                                 (CL_Cached_pushCheapKey safe st e pendC)
                                 e'))))))) /\
  (!cheap depth e eager fe lv mode.
     X_whnfCoreBodyI mode (fe:CL_FEnv) eager lv cheap depth e =
       X_whnfCoreLoopI mode fe eager lv cheap depth CL_whnfCoreLoopFuel [] [] e) /\
  (!a depth eager fe lv mode ta ty.
     X_defeqArgI mode (fe:CL_FEnv) eager lv depth a ta ty =
       (if CL_Expr_isEagerReduce a then
          X_defeqEI mode fe eager lv depth ta ty
        else
          X_defeqI mode fe eager lv depth ta ty)) /\
  (!a acc body depth dom dom' eager fe io lv mode r rest ta ty ty' w w1 w2 x x1 x2 xdo_jp xr.
     X_inferSpineI mode (fe:CL_FEnv) eager lv io depth x x1 x2 =
       (case (x, x1, x2) of
          (ty, acc, []) => CL_Cached_instListRevM ty acc 0
        | (ty, acc, a :: rest) =>
              (case ty of
                 CL_Expr_forallE dom body =>
                     CL_StateT_bind (CL_Cached_instListRevM dom acc 0) (\dom'.
                     CL_StateT_bind (X_inferI mode fe eager lv io depth a) (\ta.
                     CL_StateT_bind (X_defeqArgI mode fe eager lv depth a ta dom') (\r.
                     let xdo_jp = (\xr. X_inferSpineI mode fe eager lv io depth body (SNOC a acc) rest) in
                     if r then
                       xdo_jp ()
                     else
                       CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "application type mismatch"))) (\xr.
                       xdo_jp xr))))
               | w1 =>
                     CL_StateT_bind (CL_Cached_instListRevM ty acc 0) (\ty'.
                     CL_StateT_bind (X_whnfI mode fe eager lv depth ty') (\w.
                     case w of
                       CL_Expr_forallE dom body =>
                           CL_StateT_bind (X_inferI mode fe eager lv io depth a) (\ta.
                           CL_StateT_bind (X_defeqArgI mode fe eager lv depth a ta dom) (\r.
                           let xdo_jp = (\xr. X_inferSpineI mode fe eager lv io depth body [a] rest) in
                           if r then
                             xdo_jp ()
                           else
                             CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "application type mismatch"))) (\xr.
                             xdo_jp xr)))
                     | w2 => CL_StateT_throw (CL_CheckError_invalid (CL_Str "function expected"))))))) /\
  (!a acc body depth eager fe lv mode rest ty ty' w w1 w2 w3 w4 x x1 x2.
     X_inferSpineIOI mode (fe:CL_FEnv) eager lv depth x x1 x2 =
       (case (x, x1, x2) of
          (ty, acc, []) => CL_Cached_instListRevM ty acc 0
        | (ty, acc, a :: rest) =>
              (case ty of
                 CL_Expr_forallE w1 body => X_inferSpineIOI mode fe eager lv depth body (SNOC a acc) rest
               | w2 =>
                     CL_StateT_bind (CL_Cached_instListRevM ty acc 0) (\ty'.
                     CL_StateT_bind (X_whnfI mode fe eager lv depth ty') (\w.
                     case w of
                       CL_Expr_forallE w3 body => X_inferSpineIOI mode fe eager lv depth body [a] rest
                     | w4 => CL_StateT_throw (CL_CheckError_invalid (CL_Str "function expected"))))))) /\
  (!depth e e1 e2 eager fe lv mode n r r1 w1 x x1.
     X_whnfLoopI mode (fe:CL_FEnv) eager lv depth x x1 =
       (case (x, x1) of
          (0, w1) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: whnf loop"))
        | (SUC n, e) =>
              CL_StateT_bind (X_whnfCoreI mode fe eager lv F depth e) (\e1.
              CL_StateT_bind (X_reduceNatI mode fe eager lv depth e1) (\r.
              case r of
                SOME e2 =>
                    (if CL_Expr_isLit e2 then
                       CL_StateT_pure e2
                     else
                       X_whnfLoopI mode fe eager lv depth n e2)
              | NONE =>
                    CL_StateT_bind (CL_Cached_unfoldDefinitionI fe e1) (\r1.
                    case r1 of
                      SOME e2 => X_whnfLoopI mode fe eager lv depth n e2
                    | NONE => CL_StateT_pure e1))))) /\
  (!depth e eager fe lv mode.
     X_whnfBodyI mode (fe:CL_FEnv) eager lv depth e = X_whnfLoopI mode fe eager lv depth CL_whnfLoopFuel e) /\
  (!depth e eager fe lv mode u w w1.
     X_ensureSortI mode (fe:CL_FEnv) eager lv depth e =
       CL_StateT_bind (X_whnfI mode fe eager lv depth e) (\w.
       case w of
         CL_Expr_sort u => CL_StateT_pure u
       | w1 => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort")))) /\
  (!d dom eager fe guardSort lv mode rest t u w w1 x xdo_jp xr.
     X_checkGuardRowsI mode (fe:CL_FEnv) eager lv guardSort x =
       (case x of
          [] => CL_StateT_pure ()
        | (d, dom) :: rest =>
              CL_StateT_bind (X_inferI mode fe eager lv T d dom) (\t.
              CL_StateT_bind (X_whnfI mode fe eager lv d t) (\w.
              case w of
                CL_Expr_sort u =>
                    (let xdo_jp = (\xr. X_checkGuardRowsI mode fe eager lv guardSort rest) in
                     if CL_Level_zeroWhereZero guardSort u then
                       xdo_jp ()
                     else
                       CL_StateT_bind (CL_StateT_throw
                            (CL_CheckError_invalid
                               (CL_Str "projection from a propositional structure must be a proposition"))) (\xr.
                       xdo_jp xr))
              | w1 => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort")))))) /\
  (!caps cvT eager fe lv mode oo s ty us.
     X_projGuardSortI mode (fe:CL_FEnv) eager lv (cvT:CL_ConstantVal) (caps:CL_IndCaps) us =
       (case CL_formerResSort cvT.type of
          SOME s => CL_StateT_pure (if CL_Level_isAlwaysZero s then SOME CL_Level_zero else NONE)
        | NONE =>
              CL_StateT_bind (CL_Cached_instLevelParamsM cvT.levelParams us cvT.type) (\ty.
              CL_StateT_bind (X_formerSortLoopI mode fe eager lv 0 (caps.nparams + caps.nIdx) ty) (\oo.
              case oo of
                SOME s =>
                    CL_StateT_pure (if CL_PropWhen_isNever (CL_Level_zeronessOf s) then NONE else SOME s)
              | NONE =>
                    CL_StateT_throw
                      (CL_CheckError_invalid
                         (CL_Str "projection from a structure whose type reaches no sort")))))) /\
  (!cty eager entry fe guardSort lv mode rows us w1.
     X_checkProjRowsI mode (fe:CL_FEnv) eager lv (entry:CL_ProjEntry) us guardSort =
       (case CL_FEnv_findQ fe entry.ctor of
          SOME w1 =>
              CL_StateT_bind (CL_Cached_constTyAtM fe entry.ctor entry.ctor us) (\cty.
              case CL_projGuardRowsC entry.numParams entry.idx cty of
                SOME rows => X_checkGuardRowsI mode fe eager lv guardSort rows
              | NONE =>
                    CL_StateT_throw
                      (CL_CheckError_invalid
                         (CL_Str "projection from a propositional structure must be a proposition")))
        | NONE =>
              CL_StateT_throw
                (CL_CheckError_invalid
                   (CL_Str "projection from a propositional structure must be a proposition")))) /\
  (!bQ caps cvT eager entry fe guardSort lv mode us w1.
     X_checkProjGuardI mode (fe:CL_FEnv) eager lv (entry:CL_ProjEntry) us =
       (case CL_FEnv_findQ fe entry.structName of
          SOME (CL_ConstantInfo_indInfo cvT caps) =>
              CL_StateT_bind (X_projGuardSortI mode fe eager lv cvT caps us) (\bQ.
              case bQ of
                NONE => CL_StateT_pure ()
              | SOME guardSort => X_checkProjRowsI mode fe eager lv entry us guardSort)
        | w1 =>
              CL_StateT_throw
                (CL_CheckError_invalid
                   (CL_Str "projection from a propositional structure must be a proposition")))) /\
  (!bt cur d eager fe fvs io k lv mode ob stk t.
     X_inferLamsLeafI mode (fe:CL_FEnv) eager lv io d t k fvs stk =
       CL_StateT_bind (CL_Cached_instListRevM t fvs 0) (\ob.
       CL_StateT_bind (X_inferI mode fe eager lv io (d + k) ob) (\bt.
       CL_StateT_bind (CL_Cached_abstractRangeM bt d k) (\cur. CL_Cached_inferLamsOutI d stk (k - 1) cur)))) /\
  (!body d eager fe fuel fv fvs io k lv mode stk t tty ty tyo w1 w2 w3 wtty x x1 x2 x3 x4.
     X_inferLamsI mode (fe:CL_FEnv) eager lv io d x x1 x2 x3 x4 =
       (case (x, x1, x2, x3, x4) of
          (SUC fuel, t, k, fvs, stk) =>
              (case t of
                 CL_Expr_lam ty body =>
                     CL_StateT_bind (CL_Cached_instListRevM ty fvs 0) (\tyo.
                     CL_StateT_bind (X_inferI mode fe eager lv io (d + k) tyo) (\tty.
                     CL_StateT_bind (X_whnfI mode fe eager lv (d + k) tty) (\wtty.
                     case wtty of
                       CL_Expr_sort w1 =>
                           CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar (d + k) tyo)) (\fv.
                           X_inferLamsI mode fe eager lv io d fuel body (k + 1) (SNOC fv fvs) (tyo :: stk))
                     | w2 => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort")))))
               | w3 => X_inferLamsLeafI mode fe eager lv io d t k fvs stk)
        | (0, t, k, fvs, stk) => X_inferLamsLeafI mode fe eager lv io d t k fvs stk)) /\
  (!bt d eager fe fvs io iv k lv mode ob stk t v w1 wbt.
     X_inferPisLeafI mode (fe:CL_FEnv) eager lv io d t k fvs stk =
       CL_StateT_bind (CL_Cached_instListRevM t fvs 0) (\ob.
       CL_StateT_bind (X_inferI mode fe eager lv io (d + k) ob) (\bt.
       CL_StateT_bind (X_whnfI mode fe eager lv (d + k) bt) (\wbt.
       case wbt of
         CL_Expr_sort v =>
             CL_StateT_bind (CL_Cached_inferPisOutI stk v) (\iv. CL_StateT_pure (CL_Expr_sort iv))
       | w1 => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort")))))) /\
  (!body d eager fe fuel fv fvs io k lv mode stk t tty ty tyo u w1 w2 wtty x x1 x2 x3 x4.
     X_inferPisI mode (fe:CL_FEnv) eager lv io d x x1 x2 x3 x4 =
       (case (x, x1, x2, x3, x4) of
          (SUC fuel, t, k, fvs, stk) =>
              (case t of
                 CL_Expr_forallE ty body =>
                     CL_StateT_bind (CL_Cached_instListRevM ty fvs 0) (\tyo.
                     CL_StateT_bind (X_inferI mode fe eager lv io (d + k) tyo) (\tty.
                     CL_StateT_bind (X_whnfI mode fe eager lv (d + k) tty) (\wtty.
                     case wtty of
                       CL_Expr_sort u =>
                           CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar (d + k) tyo)) (\fv.
                           X_inferPisI mode fe eager lv io d fuel body (k + 1) (SNOC fv fvs) (u :: stk))
                     | w1 => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort")))))
               | w2 => X_inferPisLeafI mode fe eager lv io d t k fvs stk)
        | (0, t, k, fvs, stk) => X_inferPisLeafI mode fe eager lv io d t k fvs stk)) /\
  (!TT Tn args b body ci cv depth e eager entry fe fuel fv h i idx io lv maxNatSize mode n ni nm ob pe r si sn su targs te tf tpe tty tv ty u us v w1 w2 w3 w4 w5 w6 w7 w8 wtty xdo_jp xr xr1 xr2 xx.
     X_inferBodyI mode (fe:CL_FEnv) eager lv io depth e =
       (case e of
          CL_Expr_sort u =>
              CL_StateT_bind (CL_StateT_pure (CL_Level_succ u)) (\su. CL_StateT_pure (CL_Expr_sort su))
        | CL_Expr_fvar idx ty =>
              (if idx < depth then
                 CL_StateT_pure ty
               else
                 CL_StateT_throw (CL_CheckError_invalid (CL_Str "free variable out of scope")))
        | CL_Expr_const n us =>
              CL_StateT_bind (CL_StateT_pure n) (\nm.
              case CL_FEnv_findQ fe nm of
                NONE => CL_StateT_throw (CL_unknownConstError nm)
              | SOME ci =>
                    (let cv = CL_ConstantInfo_toConstantVal ci in
                     let xdo_jp = (\xr. CL_Cached_constTyAtM fe n nm us) in
                     if LENGTH us = LENGTH cv.levelParams then
                       xdo_jp ()
                     else
                       CL_StateT_bind (CL_StateT_throw
                            (CL_CheckError_invalid
                               (I (CL_Str "incorrect number of universe levels for ") ++ CL_Name_render nm))) (\xr.
                       xdo_jp xr)))
        | CL_Expr_lit (CL_Literal_natVal n) =>
              (if fe.natLit then
                 CL_StateT_bind CL_Cached_maxNatSizeM (\maxNatSize.
                 let xdo_jp = (\xr.
                          CL_StateT_bind (CL_StateT_pure CL_natName) (\ni.
                          CL_StateT_pure (CL_Expr_const ni []))) in
                 if CL_Cached_natSizeBytes n > maxNatSize then
                   CL_StateT_bind (CL_StateT_throw CL_Cached_natNumeralTooBig) (\xr. xdo_jp xr)
                 else
                   xdo_jp ())
               else
                 CL_StateT_throw
                   (CL_CheckError_invalid (CL_Str "Nat literal without the Nat basis declarations")))
        | CL_Expr_lit (CL_Literal_strVal w1) =>
              (if fe.strLit then
                 CL_StateT_bind (CL_StateT_pure CL_stringName) (\si. CL_StateT_pure (CL_Expr_const si []))
               else
                 CL_StateT_throw
                   (CL_CheckError_notImplemented
                      (CL_Str "string literals before the String support declarations")))
        | CL_Expr_forallE ty body =>
              CL_StateT_bind (X_inferI mode fe eager lv io depth ty) (\tty.
              CL_StateT_bind (X_whnfI mode fe eager lv depth tty) (\wtty.
              case wtty of
                CL_Expr_sort u =>
                    CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth ty)) (\fv.
                    CL_StateT_bind CL_Cached_peelFuelM (\fuel.
                    X_inferPisI mode fe eager lv io depth fuel body 1 [fv] [u]))
              | w2 => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort"))))
        | CL_Expr_lam ty body =>
              CL_StateT_bind (X_inferI mode fe eager lv io depth ty) (\tty.
              CL_StateT_bind (X_whnfI mode fe eager lv depth tty) (\wtty.
              case wtty of
                CL_Expr_sort w3 =>
                    CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth ty)) (\fv.
                    CL_StateT_bind CL_Cached_peelFuelM (\fuel.
                    X_inferLamsI mode fe eager lv io depth fuel body 1 [fv] [ty]))
              | w4 => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort"))))
        | CL_Expr_app w5 w6 =>
              CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppFn e)) (\h.
              CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC e)) (\args.
              CL_StateT_bind (X_inferI mode fe eager lv io depth h) (\tf.
              X_inferSpineI mode fe eager lv io depth tf [] args)))
        | CL_Expr_proj sn i pe =>
              CL_StateT_bind (X_inferI mode fe eager lv io depth pe) (\tpe.
              CL_StateT_bind (X_whnfI mode fe eager lv depth tpe) (\te.
              case CL_Expr_getAppFn te of
                CL_Expr_const TT us =>
                    CL_StateT_bind (CL_StateT_pure TT) (\Tn.
                    case CL_FEnv_findProjQ fe Tn i of
                      SOME (entry:CL_ProjEntry) =>
                          CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC te)) (\targs.
                          let xdo_jp = (\xr.
                                   let xdo_jp = (\xr1.
                                            if LENGTH us = LENGTH entry.levelParams then
                                              CL_StateT_bind (X_checkProjGuardI mode fe eager lv entry us) (\xr2.
                                              CL_StateT_pure (CL_ProjEntry_typeAtI entry us targs pe))
                                            else
                                              CL_StateT_throw
                                                (CL_CheckError_notImplemented
                                                   (CL_Str "projection without a native entry"))) in
                                   if LENGTH targs = entry.numParams then
                                     xdo_jp ()
                                   else
                                     CL_StateT_bind (CL_StateT_throw
                                          (CL_CheckError_invalid (CL_Str "projection parameter mismatch"))) (\xr1.
                                     xdo_jp xr1)) in
                          if TT = sn then
                            xdo_jp ()
                          else
                            CL_StateT_bind (CL_StateT_throw
                                 (CL_CheckError_invalid
                                    (CL_Str "invalid projection: the node names another structure"))) (\xr.
                            xdo_jp xr))
                    | NONE =>
                          CL_StateT_throw
                            (CL_projMissError (CL_FEnv_findQ fe) (IS_SOME (CL_FEnv_findTableQ fe Tn)) Tn sn i
                               (LENGTH (CL_Expr_getAppArgsC te))))
              | w7 =>
                    CL_StateT_throw
                      (CL_CheckError_invalid
                         (CL_Str "invalid projection: not a structure-like type, or no such field"))))
        | CL_Expr_letE ty v b =>
              CL_StateT_bind (X_inferI mode fe eager lv io depth ty) (\tty.
              CL_StateT_bind (X_ensureSortI mode fe eager lv depth tty) (\xx.
              CL_StateT_bind (X_inferI mode fe eager lv io depth v) (\tv.
              CL_StateT_bind (X_defeqI mode fe eager lv depth tv ty) (\r.
              let xdo_jp = (\xr.
                       CL_StateT_bind (CL_Cached_inst1M b v 0) (\ob. X_inferI mode fe eager lv io depth ob)) in
              if r then
                xdo_jp ()
              else
                CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "let value type mismatch"))) (\xr.
                xdo_jp xr)))))
        | CL_Expr_bvar w8 =>
              CL_StateT_throw
                (CL_CheckError_notImplemented (CL_Str "inferType beyond the supported fragment")))) /\
  (!args b bAbs body bt depth e eager fe fv h iu lv mode ob tf tty ty u v w1 w2 w3 w4 w5 wtty.
     X_inferBodyIOI mode (fe:CL_FEnv) eager lv depth e =
       (case e of
          CL_Expr_app w1 w2 =>
              CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppFn e)) (\h.
              CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC e)) (\args.
              CL_StateT_bind (X_inferI mode fe eager lv T depth h) (\tf.
              X_inferSpineIOI mode fe eager lv depth tf [] args)))
        | CL_Expr_forallE ty body =>
              CL_StateT_bind (X_inferI mode fe eager lv T depth ty) (\tty.
              CL_StateT_bind (X_whnfI mode fe eager lv depth tty) (\wtty.
              case wtty of
                CL_Expr_sort u =>
                    CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth ty)) (\fv.
                    CL_StateT_bind (CL_Cached_inst1M body fv 0) (\ob.
                    CL_StateT_bind (X_inferI mode fe eager lv T (depth + 1) ob) (\bt.
                    CL_StateT_bind (X_ensureSortI mode fe eager lv (depth + 1) bt) (\v.
                    CL_StateT_bind (CL_StateT_pure (CL_Level_imax u v)) (\iu.
                    CL_StateT_pure (CL_Expr_sort iu))))))
              | w3 => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort"))))
        | CL_Expr_lam ty body =>
              CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth ty)) (\fv.
              CL_StateT_bind (CL_Cached_inst1M body fv 0) (\ob.
              CL_StateT_bind (X_inferI mode fe eager lv T (depth + 1) ob) (\bt.
              CL_StateT_bind (CL_Cached_abstract1M bt depth) (\bAbs.
              CL_StateT_pure (CL_Expr_forallE ty bAbs)))))
        | CL_Expr_letE w4 v b =>
              CL_StateT_bind (CL_Cached_inst1M b v 0) (\ob. X_inferI mode fe eager lv T depth ob)
        | w5 => X_inferBodyI mode fe eager lv T depth e)) /\
  (!b1 b2 depth eager fe lam lv mode r r1 t1 t2 xdo_jp xr.
     X_defeqBindersInnerI mode (fe:CL_FEnv) eager lv lam depth b1 b2 =
       CL_StateT_bind (X_defeqI mode fe eager lv (depth + 1) b1 b2) (\r.
       if r then
         let xdo_jp = (\xr. CL_StateT_pure T) in
         if lam /\ CL_CheckMode_verifiedChecks mode then
           CL_StateT_bind (X_inferI mode fe eager lv F (depth + 1) b1) (\t1.
           CL_StateT_bind (X_inferI mode fe eager lv F (depth + 1) b2) (\t2.
           CL_StateT_bind (X_defeqI mode fe eager lv (depth + 1) t1 t2) (\r1.
           if r1 then xdo_jp () else CL_StateT_pure F)))
         else
           xdo_jp ()
       else
         CL_StateT_pure F)) /\
  (!depth dom1 dom2 eager fe fvs lv mode ty1 ty2.
     X_defeqDomainI mode (fe:CL_FEnv) eager lv depth fvs ty1 ty2 dom2 =
       (if ty1 = ty2 then
          CL_StateT_pure T
        else
          CL_StateT_bind (CL_Cached_instListRevM ty1 fvs 0) (\dom1.
          X_defeqI mode fe eager lv depth dom1 dom2))) /\
  (!b1 b2 body1 body1' body2 body2' depth dom2 eager fe fuel fuel1 fvs fvs' lam lv mode r ty1 ty1' ty2 ty2' w1 w2 x x1 x2 x3 x4 x5 x6.
     X_defeqBindersI mode (fe:CL_FEnv) eager lv lam x x1 x2 x3 x4 x5 x6 =
       (let (fuel, depth, fvs, ty1, body1, ty2, body2) = (x, x1, x2, x3, x4, x5, x6) in
        CL_StateT_bind (CL_Cached_instListRevM ty2 fvs 0) (\dom2.
        CL_StateT_bind (X_defeqDomainI mode fe eager lv depth fvs ty1 ty2 dom2) (\r.
        if r then
          CL_StateT_bind (CL_StateT_pure (SNOC (CL_Expr_fvar depth dom2) fvs)) (\fvs'.
          case (fuel, CL_Expr_binderPairQ lam body1 body2) of
            (SUC fuel1, SOME (ty1', (body1', (ty2', body2')))) =>
                X_defeqBindersI mode fe eager lv lam fuel1 (depth + 1) fvs' ty1' body1' ty2' body2'
          | (w1, w2) =>
                CL_StateT_bind (CL_Cached_instListRevM body1 fvs' 0) (\b1.
                CL_StateT_bind (CL_Cached_instListRevM body2 fvs' 0) (\b2.
                X_defeqBindersInnerI mode fe eager lv lam depth b1 b2)))
        else
          CL_StateT_pure F)))) /\
  (!a b body1 body2 depth eager fe l1 l2 lv mode ok r ty1 ty2 u v w1 w2.
     X_quickDefEqI mode (fe:CL_FEnv) eager lv depth a b =
       (if a = b then
          CL_StateT_pure (SOME T)
        else
          case (a, b) of
            (CL_Expr_sort u, CL_Expr_sort v) =>
                CL_StateT_bind (CL_Cached_isEquivLM u v) (\r.
                CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r) (\ok. CL_StateT_pure (SOME ok)))
          | (CL_Expr_lit l1, CL_Expr_lit l2) => CL_StateT_pure (SOME (l1 = l2))
          | (CL_Expr_forallE ty1 body1, CL_Expr_forallE ty2 body2) =>
                CL_StateT_bind (X_defeqBindersI mode fe eager lv F CL_bindersFuel depth [] ty1 body1 ty2 body2) (\ok.
                CL_StateT_pure (SOME ok))
          | (CL_Expr_lam ty1 body1, CL_Expr_lam ty2 body2) =>
                CL_StateT_bind (X_defeqBindersI mode fe eager lv T CL_bindersFuel depth [] ty1 body1 ty2 body2) (\ok.
                CL_StateT_pure (SOME ok))
          | (w1, w2) => CL_StateT_pure NONE)) /\
  (!a b depth eager fe lv mode ok w1 w2 x y.
     X_defeqOffsetI mode (fe:CL_FEnv) eager lv depth a b =
       (if CL_Expr_isNatZero a /\ CL_Expr_isNatZero b then
          CL_StateT_pure (SOME T)
        else if CL_Expr_isLit a /\ CL_Expr_isLit b then
          CL_StateT_pure NONE
        else
          case (CL_Expr_natPredQ a, CL_Expr_natPredQ b) of
            (SOME x, SOME y) =>
                CL_StateT_bind (X_defeqI mode fe eager lv depth x y) (\ok. CL_StateT_pure (SOME ok))
          | (w1, w2) => CL_StateT_pure NONE)) /\
  (!depth e e' eager fe lv mode.
     X_tryUnfoldProjAppI mode (fe:CL_FEnv) eager lv depth e =
       (if CL_Expr_headIsProj e then
          CL_StateT_bind (X_whnfCoreI mode fe eager lv F depth e) (\e'.
          if e' = e then CL_StateT_pure NONE else CL_StateT_pure (SOME e'))
        else
          CL_StateT_pure NONE)) /\
  (!a b depth eager fe lv mode r.
     X_deltaQuickI mode (fe:CL_FEnv) eager lv depth a b =
       CL_StateT_bind (X_quickDefEqI mode fe eager lv depth a b) (\r.
       case r of
         SOME T => CL_StateT_pure CL_DeltaStep_eq
       | SOME F => CL_StateT_pure CL_DeltaStep_diff
       | NONE => CL_StateT_pure (CL_DeltaStep_cont a b))) /\
  (!a a2 a3 b b2 b3 depth eager fe ha hb lv mode r r1 r2 r3 r4 r5 w1 w2.
     X_lazyDeltaStepI mode (fe:CL_FEnv) eager lv depth a b =
       CL_StateT_bind (CL_StateT_pure (CL_Cached_unfoldableHeadC fe a)) (\r.
       CL_StateT_bind (CL_StateT_pure (CL_Cached_unfoldableHeadC fe b)) (\r1.
       case (r, r1) of
         (F, F) => CL_StateT_pure CL_DeltaStep_unknown
       | (T, F) =>
             CL_StateT_bind (X_tryUnfoldProjAppI mode fe eager lv depth b) (\r2.
             case r2 of
               SOME b2 => X_deltaQuickI mode fe eager lv depth a b2
             | NONE =>
                   CL_StateT_bind (CL_Cached_unfoldDefinitionI fe a) (\r3.
                   case r3 of
                     SOME a2 =>
                         CL_StateT_bind (X_whnfCoreI mode fe eager lv T depth a2) (\a3.
                         X_deltaQuickI mode fe eager lv depth a3 b)
                   | NONE => CL_StateT_pure CL_DeltaStep_unknown))
       | (F, T) =>
             CL_StateT_bind (X_tryUnfoldProjAppI mode fe eager lv depth a) (\r2.
             case r2 of
               SOME a2 => X_deltaQuickI mode fe eager lv depth a2 b
             | NONE =>
                   CL_StateT_bind (CL_Cached_unfoldDefinitionI fe b) (\r3.
                   case r3 of
                     SOME b2 =>
                         CL_StateT_bind (X_whnfCoreI mode fe eager lv T depth b2) (\b3.
                         X_deltaQuickI mode fe eager lv depth a b3)
                   | NONE => CL_StateT_pure CL_DeltaStep_unknown))
       | (T, T) =>
             CL_StateT_bind (CL_StateT_pure (CL_Cached_headHintC fe a)) (\(ha:CL_ReducibilityHint).
             CL_StateT_bind (CL_StateT_pure (CL_Cached_headHintC fe b)) (\(hb:CL_ReducibilityHint).
             if CL_ReducibilityHint_lt hb ha then
               CL_StateT_bind (CL_Cached_unfoldDefinitionI fe a) (\r2.
               case r2 of
                 SOME a2 =>
                     CL_StateT_bind (X_whnfCoreI mode fe eager lv T depth a2) (\a3.
                     X_deltaQuickI mode fe eager lv depth a3 b)
               | NONE => CL_StateT_pure CL_DeltaStep_unknown)
             else if CL_ReducibilityHint_lt ha hb then
               CL_StateT_bind (CL_Cached_unfoldDefinitionI fe b) (\r2.
               case r2 of
                 SOME b2 =>
                     CL_StateT_bind (X_whnfCoreI mode fe eager lv T depth b2) (\b3.
                     X_deltaQuickI mode fe eager lv depth a b3)
               | NONE => CL_StateT_pure CL_DeltaStep_unknown)
             else
               CL_StateT_bind (CL_StateT_pure (CL_Cached_sameConstHeadsC a b)) (\r2.
               CL_StateT_bind (if CL_ReducibilityHint_sameRegular ha hb /\ r2 then
                    X_defeqSpineI mode fe eager lv depth a b
                  else
                    CL_StateT_pure F) (\r3.
               if r3 then
                 CL_StateT_pure CL_DeltaStep_eq
               else
                 CL_StateT_bind (CL_Cached_unfoldDefinitionI fe a) (\r4.
                 CL_StateT_bind (CL_Cached_unfoldDefinitionI fe b) (\r5.
                 case (r4, r5) of
                   (SOME a2, SOME b2) =>
                       CL_StateT_bind (X_whnfCoreI mode fe eager lv T depth a2) (\a3.
                       CL_StateT_bind (X_whnfCoreI mode fe eager lv T depth b2) (\b3.
                       X_deltaQuickI mode fe eager lv depth a3 b3))
                 | (w1, w2) => CL_StateT_pure CL_DeltaStep_unknown))))))))) /\
  (!a a' a2 b b' b2 depth eager fe fold lv mode n r r1 r2 r3 v w1 w2 x x1 x2.
     X_lazyDeltaReductionI mode (fe:CL_FEnv) eager lv depth x x1 x2 =
       (case (x, x1, x2) of
          (0, w1, w2) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: defeq loop"))
        | (SUC n, a, b) =>
              CL_StateT_bind (X_defeqOffsetI mode fe eager lv depth a b) (\r.
              case r of
                SOME v => CL_StateT_pure (CL_LazyRes_verdict v)
              | NONE =>
                    CL_StateT_bind (CL_StateT_pure (eager \/ ~CL_Expr_hasFvar a /\ ~CL_Expr_hasFvar b)) (\fold.
                    CL_StateT_bind (if fold then X_reduceNatI mode fe eager lv depth a else CL_StateT_pure NONE) (\r1.
                    case r1 of
                      SOME a2 =>
                          CL_StateT_bind (X_defeqI mode fe eager lv depth a2 b) (\v.
                          CL_StateT_pure (CL_LazyRes_verdict v))
                    | NONE =>
                          CL_StateT_bind (if fold then X_reduceNatI mode fe eager lv depth b else CL_StateT_pure NONE) (\r2.
                          case r2 of
                            SOME b2 =>
                                CL_StateT_bind (X_defeqI mode fe eager lv depth a b2) (\v.
                                CL_StateT_pure (CL_LazyRes_verdict v))
                          | NONE =>
                                CL_StateT_bind (X_lazyDeltaStepI mode fe eager lv depth a b) (\r3.
                                case r3 of
                                  CL_DeltaStep_cont a' b' =>
                                      X_lazyDeltaReductionI mode fe eager lv depth n a' b'
                                | CL_DeltaStep_eq => CL_StateT_pure (CL_LazyRes_verdict T)
                                | CL_DeltaStep_diff => CL_StateT_pure (CL_LazyRes_verdict F)
                                | CL_DeltaStep_unknown => CL_StateT_pure (CL_LazyRes_unknown a b)))))))) /\
  (!a a' b b' depth eager fe i lv mode n r r1 r2 sn w1 w2 x x1 x2 x3 y.
     X_lazyDeltaProjReductionI mode (fe:CL_FEnv) eager lv depth sn i x x1 x2 =
       (case (x, x1, x2) of
          (0, w1, w2) =>
              CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: lazy delta projection loop"))
        | (SUC n, a, b) =>
              CL_StateT_bind (X_lazyDeltaStepI mode fe eager lv depth a b) (\r.
              case r of
                CL_DeltaStep_cont a' b' => X_lazyDeltaProjReductionI mode fe eager lv depth sn i n a' b'
              | CL_DeltaStep_eq => CL_StateT_pure T
              | CL_DeltaStep_diff =>
                    CL_StateT_bind (X_reduceProjCoreI mode fe eager lv depth sn i a) (\r1.
                    case r1 of
                      SOME x3 =>
                          CL_StateT_bind (X_reduceProjCoreI mode fe eager lv depth sn i b) (\r2.
                          case r2 of
                            SOME y => X_defeqI mode fe eager lv depth x3 y
                          | NONE => X_defeqI mode fe eager lv depth a b)
                    | NONE => X_defeqI mode fe eager lv depth a b)
              | CL_DeltaStep_unknown =>
                    CL_StateT_bind (X_reduceProjCoreI mode fe eager lv depth sn i a) (\r1.
                    case r1 of
                      SOME x3 =>
                          CL_StateT_bind (X_reduceProjCoreI mode fe eager lv depth sn i b) (\r2.
                          case r2 of
                            SOME y => X_defeqI mode fe eager lv depth x3 y
                          | NONE => X_defeqI mode fe eager lv depth a b)
                    | NONE => X_defeqI mode fe eager lv depth a b)))) /\
  (!a b depth e1 e2 eager fe i1 i2 lv mode s1 s2 w1 w2.
     X_defeqProjPairI mode (fe:CL_FEnv) eager lv depth a b =
       (case (a, b) of
          (CL_Expr_proj s1 i1 e1, CL_Expr_proj s2 i2 e2) =>
              (if s1 = s2 /\ i1 = i2 then
                 X_lazyDeltaProjReductionI mode fe eager lv depth s1 i1 CL_defeqLoopFuel e1 e2
               else
                 CL_StateT_pure F)
        | (w1, w2) => CL_StateT_pure F)) /\
  (!a as1 as2 b body1 body2 cO depth eager fO fe h1 h2 i j l lv mode n n' r r1 s sc ty1 ty2 us us' usO w1 w10 w11 w12 w13 w14 w15 w16 w2 w3 w4 w5 w6 w7 w8 w9.
     X_defeqStuckI mode (fe:CL_FEnv) eager lv depth a b =
       (case (a, b) of
          (CL_Expr_lit l, CL_Expr_app fO w1) =>
              (case (l, fO) of
                 (CL_Literal_strVal s, CL_Expr_const cO usO) =>
                     CL_StateT_bind (CL_StateT_pure (cO = CL_stringOfListName)) (\r.
                     if r /\ usO = [] /\ fe.strLit then
                       CL_StateT_bind (CL_StateT_pure (CL_strLitToConstructor s)) (\sc.
                       X_defeqI mode fe eager lv depth sc b)
                     else
                       X_stuckIrrelI mode fe eager lv depth a b)
               | (w2, w3) => X_stuckIrrelI mode fe eager lv depth a b)
        | (CL_Expr_app fO w4, CL_Expr_lit l) =>
              (case (l, fO) of
                 (CL_Literal_strVal s, CL_Expr_const cO usO) =>
                     CL_StateT_bind (CL_StateT_pure (cO = CL_stringOfListName)) (\r.
                     if r /\ usO = [] /\ fe.strLit then
                       CL_StateT_bind (CL_StateT_pure (CL_strLitToConstructor s)) (\sc.
                       X_defeqI mode fe eager lv depth a sc)
                     else
                       X_stuckIrrelI mode fe eager lv depth a b)
               | (w5, w6) => X_stuckIrrelI mode fe eager lv depth a b)
        | (CL_Expr_fvar i w7, CL_Expr_fvar j w8) =>
              (if i = j then CL_StateT_pure T else X_stuckIrrelI mode fe eager lv depth a b)
        | (CL_Expr_const n us, CL_Expr_const n' us') =>
              (if n = n' then
                 CL_StateT_bind (CL_Cached_isEquivListLM us us') (\r.
                 CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r) (\r1.
                 if r1 then CL_StateT_pure T else X_stuckIrrelI mode fe eager lv depth a b))
               else
                 X_stuckIrrelI mode fe eager lv depth a b)
        | (CL_Expr_app w9 w10, CL_Expr_app w11 w12) =>
              CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC a)) (\as1.
              CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC b)) (\as2.
              if LENGTH as1 = LENGTH as2 then
                CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppFn a)) (\h1.
                CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppFn b)) (\h2.
                CL_StateT_bind (X_defeqI mode fe eager lv depth h1 h2) (\r.
                if r then
                  CL_StateT_bind (X_defEqListI mode fe eager lv depth as1 as2) (\r1.
                  if r1 then CL_StateT_pure T else X_stuckIrrelI mode fe eager lv depth a b)
                else
                  X_stuckIrrelI mode fe eager lv depth a b)))
              else
                X_stuckIrrelI mode fe eager lv depth a b))
        | (CL_Expr_lam ty1 body1, w13) =>
              CL_StateT_bind (X_etaCertI mode fe eager lv depth ty1 body1 b) (\r.
              if r then CL_StateT_pure T else X_stuckIrrelI mode fe eager lv depth a b)
        | (w14, CL_Expr_lam ty2 body2) =>
              CL_StateT_bind (X_etaCertI mode fe eager lv depth ty2 body2 a) (\r.
              if r then CL_StateT_pure T else X_stuckIrrelI mode fe eager lv depth a b)
        | (w15, w16) => X_stuckIrrelI mode fe eager lv depth a b)) /\
  (!a a' a1 a2 b b' b1 b2 depth eager fe lv mode r r1 r2 r3 r4 v.
     X_defeqLazyI mode (fe:CL_FEnv) eager lv depth a b =
       CL_StateT_bind (X_quickDefEqI mode fe eager lv depth a b) (\r.
       case r of
         SOME v => CL_StateT_pure v
       | NONE =>
             CL_StateT_bind (X_propIrrelI mode fe eager lv depth a b) (\r1.
             if r1 then
               CL_StateT_pure T
             else
               CL_StateT_bind (X_whnfCoreI mode fe eager lv T depth a) (\a'.
               CL_StateT_bind (X_whnfCoreI mode fe eager lv T depth b) (\b'.
               CL_StateT_bind (X_quickDefEqI mode fe eager lv depth a' b') (\r2.
               case r2 of
                 SOME v => CL_StateT_pure v
               | NONE =>
                     CL_StateT_bind (X_lazyDeltaReductionI mode fe eager lv depth CL_defeqLoopFuel a' b') (\r3.
                     case r3 of
                       CL_LazyRes_verdict v => CL_StateT_pure v
                     | CL_LazyRes_unknown a1 b1 =>
                           CL_StateT_bind (X_defeqProjPairI mode fe eager lv depth a1 b1) (\r4.
                           if r4 then
                             CL_StateT_pure T
                           else if ~CL_Expr_headIsProj a1 /\ ~CL_Expr_headIsProj b1 then
                             X_defeqStuckI mode fe eager lv depth a1 b1
                           else
                             CL_StateT_bind (X_whnfCoreI mode fe eager lv F depth a1) (\a2.
                             CL_StateT_bind (X_whnfCoreI mode fe eager lv F depth b1) (\b2.
                             if a2 = a1 /\ b2 = b1 then
                               X_defeqStuckI mode fe eager lv depth a1 b1
                             else
                               X_defeqI mode fe eager lv depth a2 b2)))))))))) /\
  (!a b c depth eager fe lv mode w.
     X_defeqBodyI mode (fe:CL_FEnv) eager lv depth a b =
       (if a = b then
          CL_StateT_pure T
        else
          case CL_Cached_ctorTargetForC fe eager a b of
            SOME c =>
                CL_StateT_bind (X_whnfI mode fe eager lv depth a) (\w.
                case CL_Cached_ctorHeadAgainstC fe c w of
                  SOME T => X_defeqLazyI mode fe eager lv depth w b
                | SOME F => CL_StateT_pure F
                | NONE => X_defeqLazyI mode fe eager lv depth a b)
          | NONE =>
                (case CL_Cached_ctorTargetForC fe eager b a of
                   SOME c =>
                       CL_StateT_bind (X_whnfI mode fe eager lv depth b) (\w.
                       case CL_Cached_ctorHeadAgainstC fe c w of
                         SOME T => X_defeqLazyI mode fe eager lv depth a w
                       | SOME F => CL_StateT_pure F
                       | NONE => X_defeqLazyI mode fe eager lv depth a b)
                 | NONE => X_defeqLazyI mode fe eager lv depth a b))) /\
  (!c d e eager fe lv mode w1 w2 w3 x x1 x2 x3.
     X_whnfCoreI mode (fe:CL_FEnv) eager x x1 x2 x3 =
       (case (x, x1, x2, x3) of
          (0, w1, w2, w3) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: whnfCore"))
        | (SUC lv, c, d, e) => X_whnfCoreBodyI mode fe eager lv c d e)) /\
  (!d d1 e e1 eager fe lv mode mp st w1 w2 x x1 x2 x3.
     X_whnfI mode (fe:CL_FEnv) eager x x1 x2 =
       (case (x, x1, x2) of
          (0, w1, w2) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: whnf"))
        | (SUC lv, d, e) =>
              (if CL_Cached_whnfEasy e then
                 CL_StateT_pure e
               else
                 CL_Cached_memoEI (\(x3:CL_Cached_CState). x3.whnfC)
                   (\(st:CL_Cached_CState) mp.
                      (<| constTyAt := st.constTyAt ; constValAt := st.constValAt ; ruleBodyAt := st.ruleBodyAt ; whnfCoreC := st.whnfCoreC ; whnfCoreCheapC := st.whnfCoreCheapC ; whnfC := mp ; inferC := st.inferC ; inferIOC := st.inferIOC ; defeqC := st.defeqC ; lsimpC := st.lsimpC ; lnzC := st.lnzC ; eqvC := st.eqvC ; instC := st.instC ; eagerMemos := st.eagerMemos ; maxNatSize := st.maxNatSize |> : CL_Cached_CState))
                   (\d1 e1. X_whnfBodyI mode fe eager lv d1 e1)
                   d
                   e))) /\
  (!d d1 e e1 eager fe io lv mode mp st w1 w2 w3 x x1 x2 x3 x4.
     X_inferI mode (fe:CL_FEnv) eager x x1 x2 x3 =
       (case (x, x1, x2, x3) of
          (0, w1, w2, w3) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: infer"))
        | (SUC lv, io, d, e) =>
              (if io then
                 CL_Cached_memoEI (\(x4:CL_Cached_CState). x4.inferIOC)
                   (\(st:CL_Cached_CState) mp.
                      (<| constTyAt := st.constTyAt ; constValAt := st.constValAt ; ruleBodyAt := st.ruleBodyAt ; whnfCoreC := st.whnfCoreC ; whnfCoreCheapC := st.whnfCoreCheapC ; whnfC := st.whnfC ; inferC := st.inferC ; inferIOC := mp ; defeqC := st.defeqC ; lsimpC := st.lsimpC ; lnzC := st.lnzC ; eqvC := st.eqvC ; instC := st.instC ; eagerMemos := st.eagerMemos ; maxNatSize := st.maxNatSize |> : CL_Cached_CState))
                   (\d1 e1. X_inferBodyIOI mode fe eager lv d1 e1)
                   d
                   e
               else
                 CL_Cached_memoEI (\(x4:CL_Cached_CState). x4.inferC)
                   (\(st:CL_Cached_CState) mp.
                      (<| constTyAt := st.constTyAt ; constValAt := st.constValAt ; ruleBodyAt := st.ruleBodyAt ; whnfCoreC := st.whnfCoreC ; whnfCoreCheapC := st.whnfCoreCheapC ; whnfC := st.whnfC ; inferC := mp ; inferIOC := st.inferIOC ; defeqC := st.defeqC ; lsimpC := st.lsimpC ; lnzC := st.lnzC ; eqvC := st.eqvC ; instC := st.instC ; eagerMemos := st.eagerMemos ; maxNatSize := st.maxNatSize |> : CL_Cached_CState))
                   (\d1 e1. X_inferBodyI mode fe eager lv F d1 e1)
                   d
                   e))) /\
  (!a a1 b b1 d d1 eager fe lv mode w1 w2 w3 x x1 x2 x3.
     X_defeqI mode (fe:CL_FEnv) eager x x1 x2 x3 =
       (case (x, x1, x2, x3) of
          (0, w1, w2, w3) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: defeq"))
        | (SUC lv, d, a, b) => CL_Cached_memoBI (\d1 a1 b1. X_defeqBodyI mode fe eager lv d1 a1 b1) d a b)) /\
  (!a a1 b b1 d d1 eager fe lv mode w1 w2 w3 x x1 x2 x3.
     X_defeqEI mode (fe:CL_FEnv) eager x x1 x2 x3 =
       (case (x, x1, x2, x3) of
          (0, w1, w2, w3) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: defeq"))
        | (SUC lv, d, a, b) =>
              CL_Cached_withEagerMemos eager
                (CL_Cached_memoBI (\d1 a1 b1. X_defeqBodyI mode fe T lv d1 a1 b1) d a b))) ==>
  X_reduceNatI = CL_Cached_reduceNatI /\
  X_iotaCertsFullIAux = CL_Cached_iotaCertsFullIAux /\
  X_iotaCertsFullI = CL_Cached_iotaCertsFullI /\
  X_defEqListI = CL_Cached_defEqListI /\
  X_iotaIndexOkI = CL_Cached_iotaIndexOkI /\
  X_defeqSpineI = CL_Cached_defeqSpineI /\
  X_proofIrrelI = CL_Cached_proofIrrelI /\
  X_propIrrelI = CL_Cached_propIrrelI /\
  X_structEtaCertWithI = CL_Cached_structEtaCertWithI /\
  X_structEtaFullI = CL_Cached_structEtaFullI /\
  X_structEtaExpandI = CL_Cached_structEtaExpandI /\
  X_structEtaCertI = CL_Cached_structEtaCertI /\
  X_isPropTypeI = CL_Cached_isPropTypeI /\
  X_unitLikeFieldsI = CL_Cached_unitLikeFieldsI /\
  X_unitLikeStructI = CL_Cached_unitLikeStructI /\
  X_unitLikeLoopI = CL_Cached_unitLikeLoopI /\
  X_structUnitCertI = CL_Cached_structUnitCertI /\
  X_etaCertI = CL_Cached_etaCertI /\
  X_stuckIrrelI = CL_Cached_stuckIrrelI /\
  X_formerSortLoopI = CL_Cached_formerSortLoopI /\
  X_formerNeverZeroI = CL_Cached_formerNeverZeroI /\
  X_familyNeverZeroI = CL_Cached_familyNeverZeroI /\
  X_iotaCase3I = CL_Cached_iotaCase3I /\
  X_majorToCtorI = CL_Cached_majorToCtorI /\
  X_litMajorToCtorI = CL_Cached_litMajorToCtorI /\
  X_projLitToCtorI = CL_Cached_projLitToCtorI /\
  X_prepareMajorI = CL_Cached_prepareMajorI /\
  X_iotaRecI = CL_Cached_iotaRecI /\
  X_reduceProjCoreI = CL_Cached_reduceProjCoreI /\
  X_whnfAppI = CL_Cached_whnfAppI /\
  X_whnfStuckI = CL_Cached_whnfStuckI /\
  X_whnfCoreStepI = CL_Cached_whnfCoreStepI /\
  X_whnfCoreLoopI = CL_Cached_whnfCoreLoopI /\
  X_whnfCoreBodyI = CL_Cached_whnfCoreBodyI /\
  X_defeqArgI = CL_Cached_defeqArgI /\
  X_inferSpineI = CL_Cached_inferSpineI /\
  X_inferSpineIOI = CL_Cached_inferSpineIOI /\
  X_whnfLoopI = CL_Cached_whnfLoopI /\
  X_whnfBodyI = CL_Cached_whnfBodyI /\
  X_ensureSortI = CL_Cached_ensureSortI /\
  X_checkGuardRowsI = CL_Cached_checkGuardRowsI /\
  X_projGuardSortI = CL_Cached_projGuardSortI /\
  X_checkProjRowsI = CL_Cached_checkProjRowsI /\
  X_checkProjGuardI = CL_Cached_checkProjGuardI /\
  X_inferLamsLeafI = CL_Cached_inferLamsLeafI /\
  X_inferLamsI = CL_Cached_inferLamsI /\
  X_inferPisLeafI = CL_Cached_inferPisLeafI /\
  X_inferPisI = CL_Cached_inferPisI /\
  X_inferBodyI = CL_Cached_inferBodyI /\
  X_inferBodyIOI = CL_Cached_inferBodyIOI /\
  X_defeqBindersInnerI = CL_Cached_defeqBindersInnerI /\
  X_defeqDomainI = CL_Cached_defeqDomainI /\
  X_defeqBindersI = CL_Cached_defeqBindersI /\
  X_quickDefEqI = CL_Cached_quickDefEqI /\
  X_defeqOffsetI = CL_Cached_defeqOffsetI /\
  X_tryUnfoldProjAppI = CL_Cached_tryUnfoldProjAppI /\
  X_deltaQuickI = CL_Cached_deltaQuickI /\
  X_lazyDeltaStepI = CL_Cached_lazyDeltaStepI /\
  X_lazyDeltaReductionI = CL_Cached_lazyDeltaReductionI /\
  X_lazyDeltaProjReductionI = CL_Cached_lazyDeltaProjReductionI /\
  X_defeqProjPairI = CL_Cached_defeqProjPairI /\
  X_defeqStuckI = CL_Cached_defeqStuckI /\
  X_defeqLazyI = CL_Cached_defeqLazyI /\
  X_defeqBodyI = CL_Cached_defeqBodyI /\
  X_whnfCoreI = CL_Cached_whnfCoreI /\
  X_whnfI = CL_Cached_whnfI /\
  X_inferI = CL_Cached_inferI /\
  X_defeqI = CL_Cached_defeqI /\
  X_defeqEI = CL_Cached_defeqEI
Proof
  rpt gen_tac >> strip_tac >> bu_main
QED
