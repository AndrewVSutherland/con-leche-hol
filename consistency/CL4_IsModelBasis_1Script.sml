Theory CL4_IsModelBasis_1
Ancestors
  list arithmetic
  CLT_Kernel_Env CLT_Kernel_Level CLT_SetTheory_Core CLT3_IsModel CLT4_IsModelBasis
  CL_SetModel_Ops_3 CL_SetTheory_Derive_Univ_1 CL_SetTheory_Basic_1 CL_SetTheory_Derive_Empty_1
  CL3_SetTheory_Derive_Univ_1 CL3_SetTheory_Derive_Empty_1 CL3_SetTheory_Basic_1 CL3_SetTheory_Derive_Pt_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* `False` and `Eq` in a model of a stream (Lean: ConLeche/Semantics/IsModelBasis.lean).
   The four theorems of that file; the three top statements are pasted verbatim from
   trusted_t4/TOP_STATEMENTS.txt. *)

(* ---- local helpers ---- *)

(* `push` at the de Bruijn indices the prelude types use *)
Theorem push_num[local]:
  CL_push x rho 0 = x /\ CL_push x rho 1 = rho 0 /\ CL_push x rho 2 = rho 1 /\
  CL_push x rho 3 = rho 2 /\ CL_push x rho 4 = rho 3
Proof
  rpt conj_tac >> EVAL_TAC
QED

(* extensionality, off the structure *)
Theorem set_ext[local]:
  !L x y. CL_SetTheory L ==> (!z. L.Mem z x <=> L.Mem z y) ==> x = y
Proof
  rw [CL_SetTheory_def]
QED

(* Forward use of `app_mem_piV`: from the assumption matching `fq` (some `f ∈ piV A B`) and the
   argument `aq` (with `aq ∈ A` among the assumptions), add `app f aq ∈ B aq` (beta-reduced). *)
fun pi_mp fq aq =
  qpat_assum fq (mp_then (Pos (el 2)) (qspec_then aq mp_tac) CL_SetModel_app_mem_piV) >> simp [];
fun pi_app fq aq = pi_mp fq aq >> strip_tac;

(* ---- the theorems ---- *)

(* Lean: ConLeche.IsModel.mem_of_hasRecord  ConLeche/Semantics/IsModelBasis.lean:31-41 *)
Theorem CL_IsModel_mem_of_hasRecord:
  !L.
    CL_SetTheory L ==>
    (!model R.
       CL_IsModel L model R ==>
       (!n ps TT.
          CL_HasConstant R n ps TT ==>
          (!vals.
             LENGTH vals = LENGTH ps ==>
             L.Mem (model n vals) (CL_Expr_eval L model (CL_Level_assign ps vals) (CL_rho0 L) TT))))
Proof
  rw [CL_IsModel_def, CL_HasConstant_def] >>
  first_x_assum drule >> rw [CL_ModelOf_def] >>
  first_x_assum (qspec_then `vals` mp_tac) >> simp [CL_ConstantInfo_name_def]
QED

(* the same, uncurried, for explicit instantiation *)
Theorem mem_rec[local]:
  !L model R n ps TT vals.
    CL_SetTheory L /\ CL_IsModel L model R /\ CL_HasConstant R n ps TT /\ LENGTH vals = LENGTH ps ==>
    L.Mem (model n vals) (CL_Expr_eval L model (CL_Level_assign ps vals) (CL_rho0 L) TT)
Proof
  rpt strip_tac >> irule CL_IsModel_mem_of_hasRecord >> simp [] >> qexists_tac `R` >> simp []
QED

(* Lean: ConLeche.IsModel.false_empty  ConLeche/Semantics/IsModelBasis.lean:43-58 *)
Theorem CL_IsModel_false_empty:
!L.
  CL_SetTheory L ==>
  (!model R. CL_IsModel L model R ==> CL_DeclaresFalse R ==> model CL_falseName [] = CL_SetTheory_empty L)
Proof
  rw [CL_DeclaresFalse_def] >>
  qspecl_then [`L`, `model`, `R`, `CL_Name_str CL_falseName (CL_Str "rec")`, `[p]`,
               `CL_falseRecType (CL_Level_param p)`, `[0]`] mp_tac mem_rec >>
  simp [CL_falseRecType_def, CL_Expr_eval_def, push_num, CL_Level_eval_def, CL_Level_assign_def] >>
  strip_tac >>
  irule CL_SetTheory_eq_empty >> rw [] >> CCONTR_TAC >> fs [] >>
  qabbrev_tac `FF = model CL_falseName []` >>
  qabbrev_tac `Rc = model (CL_Name_str CL_falseName (CL_Str "rec")) [0]` >>
  (* the motive `fun _ => ∅`, a family of types *)
  qabbrev_tac `mot = CL_SetModel_lamV L FF (\x:'a. CL_SetTheory_empty L)` >>
  `L.Mem mot (CL_SetModel_piV L FF (\x. CL_SetTheory_univ L 0))` by
    (qunabbrev_tac `mot` >> irule CL_SetModel_lamV_mem >> rw []
     >- (irule CL_SetTheory_IsTy_of_mem_univ >> simp [] >> qexists_tac `0 + 1` >>
         irule CL_SetTheory_univ_mem_univ >> simp [])
     >- (irule CL_SetTheory_empty_mem_univ >> simp [])) >>
  pi_app `L.Mem Rc _` `mot` >>
  pi_app `L.Mem (CL_SetTheory_app L Rc mot) _` `z` >>
  `CL_SetTheory_app L mot z = CL_SetTheory_empty L` by simp [Abbr `mot`, CL_SetModel_app_lamV] >>
  fs [] >> drule CL_SetTheory_not_mem_empty >> strip_tac >> fs []
QED

(* Lean: ConLeche.IsModel.eq_eqv  ConLeche/Semantics/IsModelBasis.lean:60-132 *)
Theorem CL_IsModel_eq_eqv:
!L.
  CL_SetTheory L ==>
  (!model R.
     CL_IsModel L model R ==>
     CL_DeclaresEq R ==>
     (!k A a b.
        L.Mem A (CL_SetTheory_univ L k) ==>
        L.Mem a A ==>
        L.Mem b A ==>
        CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L (model CL_eqName [k]) A) a) b =
          CL_SetTheory_eqv L a b))
Proof
  rpt strip_tac >> fs [CL_DeclaresEq_def] >>
  rename1 `CL_HasConstant R CL_eqName [pE] _` >>
  rename1 `CL_HasConstant R CL_eqReflName [pR] _` >>
  rename1 `CL_HasConstant R (CL_Name_str CL_eqName (CL_Str "rec")) [p1; p] _` >>
  (* the three membership clauses: `Eq`, `Eq.refl`, `Eq.rec` *)
  qspecl_then [`L`, `model`, `R`, `CL_eqName`, `[pE]`, `CL_eqType (CL_Level_param pE)`, `[k]`]
    mp_tac mem_rec >>
  simp [CL_eqType_def, CL_Expr_eval_def, push_num, CL_Level_eval_def, CL_Level_assign_def] >> strip_tac >>
  qspecl_then [`L`, `model`, `R`, `CL_eqReflName`, `[pR]`, `CL_eqReflType (CL_Level_param pR)`, `[k]`]
    mp_tac mem_rec >>
  simp [CL_eqReflType_def, CL_eqApp_def, CL_Expr_eval_def, push_num, CL_Level_eval_def, CL_Level_assign_def] >>
  strip_tac >>
  qspecl_then [`L`, `model`, `R`, `CL_Name_str CL_eqName (CL_Str "rec")`, `[p1; p]`,
               `CL_eqRecType (CL_Level_param p1) (CL_Level_param p)`, `[0; k]`] mp_tac mem_rec >>
  simp [CL_eqRecType_def, CL_eqApp_def, CL_Expr_eval_def, push_num, CL_Level_eval_def, CL_Level_assign_def] >>
  strip_tac >>
  qabbrev_tac `E = model CL_eqName [k]` >>
  qabbrev_tac `Rf = model CL_eqReflName [k]` >>
  qabbrev_tac `Rc = model (CL_Name_str CL_eqName (CL_Str "rec")) [0; k]` >>
  (* `Eq`'s own clause: `@Eq A a b` is a truth value *)
  pi_app `L.Mem E _` `A` >>
  pi_app `L.Mem (CL_SetTheory_app L E A) _` `a` >>
  pi_app `L.Mem (CL_SetTheory_app L (CL_SetTheory_app L E A) a) _` `b` >>
  (* `Eq.refl a'` inhabits `@Eq A a' a'` *)
  `!a'. L.Mem a' A ==>
        L.Mem (CL_SetTheory_app L (CL_SetTheory_app L Rf A) a')
              (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L E A) a') a')` by
    (rpt strip_tac >> pi_app `L.Mem Rf _` `A` >> pi_mp `L.Mem (CL_SetTheory_app L Rf A) _` `a'`) >>
  (* `Eq.rec` at the motive `fun b' _ => eqv a b'` *)
  qabbrev_tac `mot = CL_SetModel_lamV L A (\b'. CL_SetModel_lamV L
                        (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L E A) a) b')
                        (\t:'a. CL_SetTheory_eqv L a b'))` >>
  `L.Mem mot (CL_SetModel_piV L A (\b'. CL_SetModel_piV L
                (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L E A) a) b')
                (\t:'a. CL_SetTheory_univ L 0)))` by
    (qunabbrev_tac `mot` >> irule CL_SetModel_lamV_mem >> rw []
     >- (irule CL_SetModel_IsTy_piV >> simp [])
     >- (irule CL_SetModel_lamV_mem >> rw []
         >- (irule CL_SetTheory_IsTy_of_mem_univ >> simp [] >> qexists_tac `0 + 1` >>
             irule CL_SetTheory_univ_mem_univ >> simp [])
         >- (irule CL_SetTheory_eqv_mem_univ >> simp []))) >>
  `L.Mem (CL_SetTheory_pt L)
     (CL_SetTheory_app L (CL_SetTheory_app L mot a) (CL_SetTheory_app L (CL_SetTheory_app L Rf A) a))` by
    simp [Abbr `mot`, CL_SetModel_app_lamV, CL_SetTheory_pt_mem_eqv_self] >>
  pi_app `L.Mem Rc _` `A` >>
  pi_app `L.Mem (CL_SetTheory_app L Rc A) _` `a` >>
  pi_app `L.Mem (CL_SetTheory_app L (CL_SetTheory_app L Rc A) a) _` `mot` >>
  pi_app `L.Mem (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L Rc A) a) mot) _`
         `CL_SetTheory_pt L` >>
  (* a member of `@Eq A a b` gives `a = b` *)
  `!t. L.Mem t (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L E A) a) b) ==> a = b` by
    (rpt strip_tac >>
     pi_app `L.Mem (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L
               (CL_SetTheory_app L Rc A) a) mot) (CL_SetTheory_pt L)) _` `b` >>
     pi_app `L.Mem (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L
               (CL_SetTheory_app L Rc A) a) mot) (CL_SetTheory_pt L)) b) _` `t` >>
     `CL_SetTheory_app L (CL_SetTheory_app L mot b) t = CL_SetTheory_eqv L a b` by
       simp [Abbr `mot`, CL_SetModel_app_lamV] >>
     fs [] >> drule_then drule CL_SetTheory_eq_of_mem_eqv >> simp []) >>
  (* truth values have at most the member `pt` *)
  `!X z. L.Mem X (CL_SetTheory_univ L 0) ==> L.Mem z X ==> z = CL_SetTheory_pt L` by
    (rpt strip_tac >> irule CL_SetTheory_mem_univ_zero >> simp [] >> qexists_tac `X` >> simp []) >>
  (* `pt` inhabits `@Eq A a' a'` *)
  `!a'. L.Mem a' A ==>
        L.Mem (CL_SetTheory_pt L)
              (CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L E A) a') a')` by
    (rpt strip_tac >>
     pi_app `L.Mem (CL_SetTheory_app L E A) _` `a'` >>
     pi_app `L.Mem (CL_SetTheory_app L (CL_SetTheory_app L E A) a') _` `a'` >>
     `CL_SetTheory_app L (CL_SetTheory_app L Rf A) a' = CL_SetTheory_pt L` by
       (qpat_assum `!X z. _` irule >>
        qexists_tac `CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L E A) a') a'` >> simp []) >>
     qpat_x_assum `!a'. _ ==> L.Mem (CL_SetTheory_app L (CL_SetTheory_app L Rf A) a') _`
       (qspec_then `a'` mp_tac) >> simp []) >>
  irule set_ext >> qexists_tac `L` >> simp [] >> gen_tac >> eq_tac >> strip_tac
  >- (`a = b` by (qpat_x_assum `!t. _ ==> a = b` irule >> qexists_tac `z` >> first_assum ACCEPT_TAC) >>
      `z = CL_SetTheory_pt L` by
        (qpat_assum `!X z. _` irule >>
         qexists_tac `CL_SetTheory_app L (CL_SetTheory_app L (CL_SetTheory_app L E A) a) b` >>
         conj_tac >> first_assum ACCEPT_TAC) >>
      simp [CL_SetTheory_pt_mem_eqv_self])
  >- (`z = CL_SetTheory_pt L` by
        (qpat_assum `!X z. _` irule >> qexists_tac `CL_SetTheory_eqv L a b` >>
         simp [CL_SetTheory_eqv_mem_univ]) >>
      `a = b` by (drule_then drule CL_SetTheory_eq_of_mem_eqv >> simp []) >>
      simp [])
QED

(* Lean: ConLeche.IsModel.no_false_record  ConLeche/Semantics/IsModelBasis.lean:134-142 *)
Theorem CL_IsModel_no_false_record:
!L.
  CL_SetTheory L ==>
  (!model R.
     CL_IsModel L model R ==>
     CL_DeclaresFalse R ==>
     (!t ps. CL_HasConstant R t ps (CL_Expr_const CL_falseName []) ==> F))
Proof
  rpt strip_tac >>
  `model CL_falseName [] = CL_SetTheory_empty L` by
    (qspec_then `L` mp_tac CL_IsModel_false_empty >> simp [] >>
     disch_then (drule_then drule) >> simp []) >>
  qspecl_then [`L`, `model`, `R`, `t`, `ps`, `CL_Expr_const CL_falseName []`, `MAP (\x. 0) ps`]
    mp_tac mem_rec >>
  simp [CL_Expr_eval_def, CL_SetTheory_not_mem_empty]
QED
