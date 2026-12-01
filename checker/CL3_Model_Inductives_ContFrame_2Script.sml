Theory CL3_Model_Inductives_ContFrame_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CL_T3Lemmas CL_T3Instances CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CLT_Term_Syntax
  CLT_Kernel_Expr CLT_Kernel_Name CLT_SetTheory_Derive_Graphs CLT3_Kernel_Inductives_Positivity
  CL_Verify_Shift_1 CLT_SetTheory_Core CLT_Semantics_Sat CLT_Kernel_Env CLT_Model_Env_EnvModel CLT_Verify_Shift
  CL3_Model_Inductives_NestPosMono_1 CL3_Model_Inductives_NestPosMono_2 CL3_Model_Inductives_NestPosMono_3
  CL3_Semantics_Inductives_HoleMono_1 CL3_Semantics_Inductives_HoleMono_2 CL3_Semantics_NoBVar_1
  CL3_Semantics_Tower_TowerKit_1 CL3_Semantics_Tower_TowerKit_2 CL3_Semantics_Tower_TowerKit_3
  CL3_Semantics_Tower_TowerKit_4 CL3_Semantics_Tower_TowerKit_5 CL3_Semantics_Tower_TowerKit_6
  CL3_Semantics_Tower_TowerKit_7 CL3_Semantics_Tower_TowerKit_8 CL3_Semantics_Tower_TowerKit_9
  CL3_Semantics_Tower_TowerKit_10 CL3_Semantics_Tower_TowerKit_11 CL3_Semantics_Tower_TowerKit_12
  CL3_Semantics_Tower_TowerKit_13 CL3_Semantics_Tower_TowerKit_14 CL3_Model_Inductives_ContFrame_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

Theorem contframe_oEL_append:
  !i xs ys. oEL i (xs ++ ys) =
    if i < LENGTH xs then oEL i xs else oEL (i - LENGTH xs) ys
Proof
  rpt gen_tac >> Cases_on `i < LENGTH xs` >>
  simp [oEL_THM, EL_APPEND_EQN] >>
  Cases_on `i < LENGTH xs + LENGTH ys` >> simp [] >>
  intLib.ARITH_TAC
QED

Theorem contframe_cons_shift:
  !xs rho g d k. LENGTH xs = g /\ k < d ==>
    CL_Semantics_consList xs rho (d + g - 1 - k) = rho (d - 1 - k)
Proof
  rpt strip_tac >>
  `d + g - 1 - k = (d - 1 - k) + LENGTH xs` by intLib.ARITH_TAC >>
  pop_assum (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  REWRITE_TAC [CL_Semantics_consList_apply_add]
QED

Theorem contframe_cons_index:
  !xs rho i. LENGTH xs <= i ==>
    CL_Semantics_consList xs rho i = rho (i - LENGTH xs)
Proof
  rpt strip_tac >>
  `i = i - LENGTH xs + LENGTH xs` by intLib.ARITH_TAC >>
  first_x_assum (fn th => CONV_TAC (LAND_CONV (RAND_CONV (REWR_CONV th)))) >>
  REWRITE_TAC [CL_Semantics_consList_apply_add]
QED

Theorem contframe_off_index:
  !ctx n g i.
    ~CL_Model_holeP (CL_NestCtx_hiAt ctx n + g) ctx.nP
                    (CL_NestCtx_hiAt ctx (g + n)) i ==>
    g <= i /\
    ~CL_Model_holeP (CL_NestCtx_hiAt ctx n) ctx.nP
                    (CL_NestCtx_hiAt ctx n) (i - g)
Proof
  rpt gen_tac >>
  PURE_REWRITE_TAC [CL_Model_holeP_def, CL_NestCtx_hiAt_def] >> intLib.ARITH_TAC
QED

Theorem contframe_member_lt:
  !ctx t n. t < LENGTH ctx.names ==> ctx.nP + t < CL_NestCtx_hiAt ctx n
Proof
  rpt gen_tac >> PURE_REWRITE_TAC [CL_NestCtx_hiAt_def] >> intLib.ARITH_TAC
QED

Theorem contframe_old_lt:
  !ctx i n. i < n ==> CL_NestCtx_hiAt ctx 0 + i < CL_NestCtx_hiAt ctx n
Proof
  rpt gen_tac >> PURE_REWRITE_TAC [CL_NestCtx_hiAt_def] >> intLib.ARITH_TAC
QED

Theorem contframe_new_index:
  !ctx i n g. ~(i < n) ==>
    CL_NestCtx_hiAt ctx n + g - 1 - (CL_NestCtx_hiAt ctx 0 + i) =
    g - 1 - (i - n)
Proof
  rpt gen_tac >> PURE_REWRITE_TAC [CL_NestCtx_hiAt_def] >> intLib.ARITH_TAC
QED

Theorem contframe_hi_mono:
  !ctx n g. CL_NestCtx_hiAt ctx n <= CL_NestCtx_hiAt ctx (g + n)
Proof
  rpt gen_tac >> PURE_REWRITE_TAC [CL_NestCtx_hiAt_def] >> intLib.ARITH_TAC
QED

(* Lean: ConLeche.Model.HoleRel.extend  Model_Inductives_ContFrame.lean:122 *)
Theorem CL_Model_HoleRel_extend:
  !(L:'V CL_SetTheory_ops).
    CL_SetTheory L ==>
    (!(env:CL_Env) (m:CL_Name -> (CL_Name -> num) -> CL_Term_Term).
       CL_Model_EnvModel L env m ==>
       (!(phi:CL_Name -> num) (ctx:CL_NestCtx) (prog:CL_NestHole list) (Deltah:CL_Term_Term list) (R0:(num -> 'V) -> (num -> 'V) -> bool).
          CL_Model_HoleRel L env m phi ctx prog (CL_NestCtx_hiAt ctx (LENGTH prog)) Deltah R0 ==>
          (!(news:CL_NestHole list).
             (!(x:CL_NestHole).
                MEM x news ==>
                (!(a:CL_Expr). MEM a x.key.ds ==> CL_Expr_WScoped (CL_NestCtx_hiAt ctx (LENGTH prog)) a)) ==>
             (!(Ts:CL_Term_Term list) (vS:(num -> 'V) -> (num -> 'V) -> 'V list) (vL:(num -> 'V) -> (num -> 'V) -> 'V list).
                (!(rho:num -> 'V) (rho':num -> 'V). LENGTH (vS rho rho') = LENGTH news) ==>
                (!(rho:num -> 'V) (rho':num -> 'V). LENGTH (vL rho rho') = LENGTH news) ==>
                (!(rho:num -> 'V) (rho':num -> 'V).
                   R0 rho rho' ==>
                   CL_Semantics_Sat L (Ts ++ Deltah) (CL_Semantics_consList (vS rho rho') rho) /\
                   CL_Semantics_Sat L (Ts ++ Deltah) (CL_Semantics_consList (vL rho rho') rho')) ==>
                (!(rho:num -> 'V) (rho':num -> 'V).
                   R0 rho rho' ==>
                   (!(p:num) (hk:CL_NestHole).
                      oEL p news = SOME hk ==>
                      p < LENGTH news ==>
                      (!(is:'V list).
                         LENGTH is = hk.nIdx ==>
                         CL_SetTheory_Subset L (FOLDL (CL_SetTheory_app L) (EL p (vS rho rho')) is)
                           (FOLDL (CL_SetTheory_app L) (EL p (vL rho rho')) is)))) ==>
                CL_Model_HoleRel L env m phi ctx (REVERSE news ++ prog)
                  (CL_NestCtx_hiAt ctx (LENGTH prog) + LENGTH news)
                  (Ts ++ Deltah)
                  (\(sigma:num -> 'V) (sigma':num -> 'V).
                     ?(rho:num -> 'V) (rho':num -> 'V).
                       R0 rho rho' /\
                       sigma = CL_Semantics_consList (vS rho rho') rho /\
                       sigma' = CL_Semantics_consList (vL rho rho') rho')))))
Proof
  rpt gen_tac >> rpt (disch_tac >> rpt gen_tac) >>
  qpat_x_assum `CL_Model_HoleRel _ _ _ _ _ _ _ _ _` mp_tac >>
  ASM_SIMP_TAC bool_ss [CL_Model_HoleRel_def, CL_Semantics_FrameRel_AgreesOff_def,
        CL_Semantics_AgreeOff_def, CL_Semantics_HoleOn_def,
        REVERSE_APPEND, REVERSE_REVERSE, LENGTH_APPEND, LENGTH_REVERSE,
        contframe_oEL_append] >>
  strip_tac >> rpt conj_tac
  >- (rpt strip_tac >> metis_tac [])
  >- (rpt gen_tac >> strip_tac >> rpt gen_tac >> disch_tac >>
      drule_then strip_assume_tac contframe_off_index >>
      metis_tac [contframe_cons_index])
  >- (rpt strip_tac >>
      `ctx.nP + t < CL_NestCtx_hiAt ctx (LENGTH prog)` by
        (irule contframe_member_lt >> FIRST_ASSUM ACCEPT_TAC) >>
      ASM_SIMP_TAC bool_ss [contframe_cons_shift] >> metis_tac [])
  >- (rpt strip_tac >> Cases_on `i < LENGTH prog` >> FULL_SIMP_TAC bool_ss [COND_CLAUSES]
      >- (`CL_NestCtx_hiAt ctx 0 + i < CL_NestCtx_hiAt ctx (LENGTH prog)` by
            (irule contframe_old_lt >> FIRST_ASSUM ACCEPT_TAC) >>
          ASM_SIMP_TAC bool_ss [contframe_cons_shift] >> metis_tac [])
      >- (`i - LENGTH prog < LENGTH news` by metis_tac [oEL_EQ_EL] >>
          `CL_NestCtx_hiAt ctx (LENGTH prog) + LENGTH news - 1 -
             (CL_NestCtx_hiAt ctx 0 + i) = LENGTH news - 1 - (i - LENGTH prog)` by
            (irule contframe_new_index >> FIRST_ASSUM ACCEPT_TAC) >>
          ASM_SIMP_TAC bool_ss [] >>
          drule_then (fn th => ASM_SIMP_TAC bool_ss [th]) CL_Model_consList_getElem_pos >>
          metis_tac []))
  >- (rpt strip_tac >>
      irule CL_Expr_WScoped_mono >>
      qexists_tac `CL_NestCtx_hiAt ctx (LENGTH prog)` >>
      conj_tac >- MATCH_ACCEPT_TAC contframe_hi_mono >>
      Cases_on `i < LENGTH prog` >> FULL_SIMP_TAC bool_ss [COND_CLAUSES] >> metis_tac [oEL_EQ_EL, EL_MEM])
QED
