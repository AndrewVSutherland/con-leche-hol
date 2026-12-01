Theory CLT_Kernel_ExprOps
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Expr CLT_Kernel_Name
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.instantiate1  ConLeche/Kernel/ExprOps.lean:24-40 *)
Definition CL_Expr_instantiate1_def:
  CL_Expr_instantiate1 (CL_Expr_bvar i) v d =
    (if i = d then v else if i > d then CL_Expr_bvar (i - 1) else CL_Expr_bvar i) /\
  CL_Expr_instantiate1 (CL_Expr_fvar idx ty) v d = CL_Expr_fvar idx ty /\
  CL_Expr_instantiate1 (CL_Expr_sort u) v d = CL_Expr_sort u /\
  CL_Expr_instantiate1 (CL_Expr_const n us) v d = CL_Expr_const n us /\
  CL_Expr_instantiate1 (CL_Expr_app f a) v d =
    CL_Expr_app (CL_Expr_instantiate1 f v d) (CL_Expr_instantiate1 a v d) /\
  CL_Expr_instantiate1 (CL_Expr_lam ty body) v d =
    CL_Expr_lam (CL_Expr_instantiate1 ty v d) (CL_Expr_instantiate1 body v (d + 1)) /\
  CL_Expr_instantiate1 (CL_Expr_forallE ty body) v d =
    CL_Expr_forallE (CL_Expr_instantiate1 ty v d) (CL_Expr_instantiate1 body v (d + 1)) /\
  CL_Expr_instantiate1 (CL_Expr_letE ty vall body) v d =
    CL_Expr_letE (CL_Expr_instantiate1 ty v d) (CL_Expr_instantiate1 vall v d)
      (CL_Expr_instantiate1 body v (d + 1)) /\
  CL_Expr_instantiate1 (CL_Expr_lit l) v d = CL_Expr_lit l /\
  CL_Expr_instantiate1 (CL_Expr_proj s i e) v d = CL_Expr_proj s i (CL_Expr_instantiate1 e v d)
End

(* Lean: ConLeche.Expr.looseBVarsBounded  ConLeche/Kernel/ExprOps.lean:42-56 *)
Definition CL_Expr_looseBVarsBounded_def:
  (CL_Expr_looseBVarsBounded k (CL_Expr_bvar i) <=> i < k) /\
  (CL_Expr_looseBVarsBounded k (CL_Expr_fvar _ _) <=> T) /\
  (CL_Expr_looseBVarsBounded k (CL_Expr_sort _) <=> T) /\
  (CL_Expr_looseBVarsBounded k (CL_Expr_const _ _) <=> T) /\
  (CL_Expr_looseBVarsBounded k (CL_Expr_lit _) <=> T) /\
  (CL_Expr_looseBVarsBounded k (CL_Expr_app f a) <=>
     CL_Expr_looseBVarsBounded k f /\ CL_Expr_looseBVarsBounded k a) /\
  (CL_Expr_looseBVarsBounded k (CL_Expr_lam ty body) <=>
     CL_Expr_looseBVarsBounded k ty /\ CL_Expr_looseBVarsBounded (k + 1) body) /\
  (CL_Expr_looseBVarsBounded k (CL_Expr_forallE ty body) <=>
     CL_Expr_looseBVarsBounded k ty /\ CL_Expr_looseBVarsBounded (k + 1) body) /\
  (CL_Expr_looseBVarsBounded k (CL_Expr_letE ty vall body) <=>
     (CL_Expr_looseBVarsBounded k ty /\ CL_Expr_looseBVarsBounded k vall) /\
     CL_Expr_looseBVarsBounded (k + 1) body) /\
  (CL_Expr_looseBVarsBounded k (CL_Expr_proj _ _ e) <=> CL_Expr_looseBVarsBounded k e)
End

(* Lean: ConLeche.Expr.hasFvar  ConLeche/Kernel/ExprOps.lean:58-67 *)
Definition CL_Expr_hasFvar_def:
  (CL_Expr_hasFvar (CL_Expr_bvar _) <=> F) /\
  (CL_Expr_hasFvar (CL_Expr_sort _) <=> F) /\
  (CL_Expr_hasFvar (CL_Expr_const _ _) <=> F) /\
  (CL_Expr_hasFvar (CL_Expr_lit _) <=> F) /\
  (CL_Expr_hasFvar (CL_Expr_fvar _ _) <=> T) /\
  (CL_Expr_hasFvar (CL_Expr_app f a) <=> CL_Expr_hasFvar f \/ CL_Expr_hasFvar a) /\
  (CL_Expr_hasFvar (CL_Expr_lam ty body) <=> CL_Expr_hasFvar ty \/ CL_Expr_hasFvar body) /\
  (CL_Expr_hasFvar (CL_Expr_forallE ty body) <=> CL_Expr_hasFvar ty \/ CL_Expr_hasFvar body) /\
  (CL_Expr_hasFvar (CL_Expr_letE ty vall body) <=>
     (CL_Expr_hasFvar ty \/ CL_Expr_hasFvar vall) \/ CL_Expr_hasFvar body) /\
  (CL_Expr_hasFvar (CL_Expr_proj _ _ e) <=> CL_Expr_hasFvar e)
End

(* Lean: ConLeche.Expr.instantiateList  ConLeche/Kernel/ExprOps.lean:532-576 *)
Definition CL_Expr_instantiateList_def:
  CL_Expr_instantiateList (CL_Expr_bvar j) vs d =
    (if j < d then
       CL_Expr_bvar j
     else if j - d < LENGTH vs then
       CL_Expr_instantiateList (EL (j - d) vs) (TAKE (j - d) vs) d
     else
       CL_Expr_bvar (j - LENGTH vs)) /\
  CL_Expr_instantiateList (CL_Expr_fvar idx ty) vs d = CL_Expr_fvar idx ty /\
  CL_Expr_instantiateList (CL_Expr_sort u) vs d = CL_Expr_sort u /\
  CL_Expr_instantiateList (CL_Expr_const n us) vs d = CL_Expr_const n us /\
  CL_Expr_instantiateList (CL_Expr_app f a) vs d =
    CL_Expr_app (CL_Expr_instantiateList f vs d) (CL_Expr_instantiateList a vs d) /\
  CL_Expr_instantiateList (CL_Expr_lam ty body) vs d =
    CL_Expr_lam (CL_Expr_instantiateList ty vs d) (CL_Expr_instantiateList body vs (d + 1)) /\
  CL_Expr_instantiateList (CL_Expr_forallE ty body) vs d =
    CL_Expr_forallE (CL_Expr_instantiateList ty vs d) (CL_Expr_instantiateList body vs (d + 1)) /\
  CL_Expr_instantiateList (CL_Expr_letE ty vall body) vs d =
    CL_Expr_letE (CL_Expr_instantiateList ty vs d) (CL_Expr_instantiateList vall vs d)
      (CL_Expr_instantiateList body vs (d + 1)) /\
  CL_Expr_instantiateList (CL_Expr_lit l) vs d = CL_Expr_lit l /\
  CL_Expr_instantiateList (CL_Expr_proj s i e) vs d = CL_Expr_proj s i (CL_Expr_instantiateList e vs d)
Termination
  WF_REL_TAC ‘inv_image (measure LENGTH LEX measure CL_Expr_size) (\(e, vs, d). (vs, e))’ >>
  rw [CLT_Kernel_ExprTheory.CL_Expr_size_def, LENGTH_TAKE_EQ]
End

(* Lean: ConLeche.Expr.liftLooseBVars  ConLeche/Kernel/ExprOps.lean:672-692 *)
Definition CL_Expr_liftLooseBVars_def:
  CL_Expr_liftLooseBVars amount c (CL_Expr_bvar i) =
    (if i >= c then CL_Expr_bvar (i + amount) else CL_Expr_bvar i) /\
  CL_Expr_liftLooseBVars amount _ (CL_Expr_fvar i ty) = CL_Expr_fvar i ty /\
  CL_Expr_liftLooseBVars amount _ (CL_Expr_sort u) = CL_Expr_sort u /\
  CL_Expr_liftLooseBVars amount _ (CL_Expr_const n us) = CL_Expr_const n us /\
  CL_Expr_liftLooseBVars amount c (CL_Expr_app a b) =
    CL_Expr_app (CL_Expr_liftLooseBVars amount c a) (CL_Expr_liftLooseBVars amount c b) /\
  CL_Expr_liftLooseBVars amount c (CL_Expr_lam ty body) =
    CL_Expr_lam (CL_Expr_liftLooseBVars amount c ty) (CL_Expr_liftLooseBVars amount (c + 1) body) /\
  CL_Expr_liftLooseBVars amount c (CL_Expr_forallE ty body) =
    CL_Expr_forallE (CL_Expr_liftLooseBVars amount c ty) (CL_Expr_liftLooseBVars amount (c + 1) body) /\
  CL_Expr_liftLooseBVars amount c (CL_Expr_letE ty v body) =
    CL_Expr_letE (CL_Expr_liftLooseBVars amount c ty) (CL_Expr_liftLooseBVars amount c v)
      (CL_Expr_liftLooseBVars amount (c + 1) body) /\
  CL_Expr_liftLooseBVars amount _ (CL_Expr_lit l) = CL_Expr_lit l /\
  CL_Expr_liftLooseBVars amount c (CL_Expr_proj s i e) =
    CL_Expr_proj s i (CL_Expr_liftLooseBVars amount c e)
End

(* Lean: ConLeche.Expr.sizeB  ConLeche/Kernel/ExprOps.lean:717-724 *)
Definition CL_Expr_sizeB_def:
  CL_Expr_sizeB (CL_Expr_bvar _) = 1 /\
  CL_Expr_sizeB (CL_Expr_fvar _ _) = 1 /\
  CL_Expr_sizeB (CL_Expr_sort _) = 1 /\
  CL_Expr_sizeB (CL_Expr_const _ _) = 1 /\
  CL_Expr_sizeB (CL_Expr_lit _) = 1 /\
  CL_Expr_sizeB (CL_Expr_app f a) = CL_Expr_sizeB f + CL_Expr_sizeB a + 1 /\
  CL_Expr_sizeB (CL_Expr_lam ty body) = CL_Expr_sizeB ty + CL_Expr_sizeB body + 1 /\
  CL_Expr_sizeB (CL_Expr_forallE ty body) = CL_Expr_sizeB ty + CL_Expr_sizeB body + 1 /\
  CL_Expr_sizeB (CL_Expr_letE ty vall body) = CL_Expr_sizeB ty + CL_Expr_sizeB vall + CL_Expr_sizeB body + 1 /\
  CL_Expr_sizeB (CL_Expr_proj _ _ e) = CL_Expr_sizeB e + 1
End

(* Lean: ConLeche.Expr.abstract1  ConLeche/Kernel/ExprOps.lean:736-752 *)
Definition CL_Expr_abstract1_def:
  CL_Expr_abstract1 (CL_Expr_bvar i) d k = CL_Expr_bvar i /\
  CL_Expr_abstract1 (CL_Expr_fvar idx ty) d k = (if idx = d then CL_Expr_bvar k else CL_Expr_fvar idx ty) /\
  CL_Expr_abstract1 (CL_Expr_sort u) d k = CL_Expr_sort u /\
  CL_Expr_abstract1 (CL_Expr_const n us) d k = CL_Expr_const n us /\
  CL_Expr_abstract1 (CL_Expr_app f a) d k = CL_Expr_app (CL_Expr_abstract1 f d k) (CL_Expr_abstract1 a d k) /\
  CL_Expr_abstract1 (CL_Expr_lam ty body) d k =
    CL_Expr_lam (CL_Expr_abstract1 ty d k) (CL_Expr_abstract1 body d (k + 1)) /\
  CL_Expr_abstract1 (CL_Expr_forallE ty body) d k =
    CL_Expr_forallE (CL_Expr_abstract1 ty d k) (CL_Expr_abstract1 body d (k + 1)) /\
  CL_Expr_abstract1 (CL_Expr_letE ty vall body) d k =
    CL_Expr_letE (CL_Expr_abstract1 ty d k) (CL_Expr_abstract1 vall d k) (CL_Expr_abstract1 body d (k + 1)) /\
  CL_Expr_abstract1 (CL_Expr_lit l) d k = CL_Expr_lit l /\
  CL_Expr_abstract1 (CL_Expr_proj s i e) d k = CL_Expr_proj s i (CL_Expr_abstract1 e d k)
End

(* Lean: ConLeche.Expr.sizeF  ConLeche/Kernel/ExprOps.lean:786-795 *)
Definition CL_Expr_sizeF_def:
  CL_Expr_sizeF (CL_Expr_bvar _) = 1 /\
  CL_Expr_sizeF (CL_Expr_sort _) = 1 /\
  CL_Expr_sizeF (CL_Expr_const _ _) = 1 /\
  CL_Expr_sizeF (CL_Expr_lit _) = 1 /\
  CL_Expr_sizeF (CL_Expr_fvar _ ty) = CL_Expr_sizeF ty + 1 /\
  CL_Expr_sizeF (CL_Expr_app f a) = CL_Expr_sizeF f + CL_Expr_sizeF a + 1 /\
  CL_Expr_sizeF (CL_Expr_lam ty body) = CL_Expr_sizeF ty + CL_Expr_sizeF body + 1 /\
  CL_Expr_sizeF (CL_Expr_forallE ty body) = CL_Expr_sizeF ty + CL_Expr_sizeF body + 1 /\
  CL_Expr_sizeF (CL_Expr_letE ty vall body) = CL_Expr_sizeF ty + CL_Expr_sizeF vall + CL_Expr_sizeF body + 1 /\
  CL_Expr_sizeF (CL_Expr_proj _ _ e) = CL_Expr_sizeF e + 1
End

(* Lean: ConLeche.Expr.fvarLeaves  ConLeche/Kernel/ExprOps.lean:797-809 *)
Definition CL_Expr_fvarLeaves_def:
  CL_Expr_fvarLeaves (CL_Expr_fvar idx ty) = (idx, ty) :: CL_Expr_fvarLeaves ty /\
  CL_Expr_fvarLeaves (CL_Expr_app f a) = CL_Expr_fvarLeaves f ++ CL_Expr_fvarLeaves a /\
  CL_Expr_fvarLeaves (CL_Expr_lam ty b) = CL_Expr_fvarLeaves ty ++ CL_Expr_fvarLeaves b /\
  CL_Expr_fvarLeaves (CL_Expr_forallE ty b) = CL_Expr_fvarLeaves ty ++ CL_Expr_fvarLeaves b /\
  CL_Expr_fvarLeaves (CL_Expr_letE t v b) =
    CL_Expr_fvarLeaves t ++ CL_Expr_fvarLeaves v ++ CL_Expr_fvarLeaves b /\
  CL_Expr_fvarLeaves (CL_Expr_proj _ _ e) = CL_Expr_fvarLeaves e /\
  CL_Expr_fvarLeaves _ = []
End

(* Lean: ConLeche.Expr.wscopedB  ConLeche/Kernel/ExprOps.lean:811-834 *)
Definition CL_Expr_wscopedB_def:
  (CL_Expr_wscopedB d (CL_Expr_fvar idx ty) <=> idx < d /\ CL_Expr_wscopedB idx ty) /\
  (CL_Expr_wscopedB d (CL_Expr_app f a) <=> CL_Expr_wscopedB d f /\ CL_Expr_wscopedB d a) /\
  (CL_Expr_wscopedB d (CL_Expr_lam ty body) <=> CL_Expr_wscopedB d ty /\ CL_Expr_wscopedB d body) /\
  (CL_Expr_wscopedB d (CL_Expr_forallE ty body) <=> CL_Expr_wscopedB d ty /\ CL_Expr_wscopedB d body) /\
  (CL_Expr_wscopedB d (CL_Expr_letE ty vall body) <=>
     (CL_Expr_wscopedB d ty /\ CL_Expr_wscopedB d vall) /\ CL_Expr_wscopedB d body) /\
  (CL_Expr_wscopedB d (CL_Expr_proj _ _ e) <=> CL_Expr_wscopedB d e) /\
  (CL_Expr_wscopedB _ (CL_Expr_bvar _) <=> T) /\
  (CL_Expr_wscopedB _ (CL_Expr_sort _) <=> T) /\
  (CL_Expr_wscopedB _ (CL_Expr_const _ _) <=> T) /\
  (CL_Expr_wscopedB _ (CL_Expr_lit _) <=> T)
End

(* Lean: ConLeche.Expr.isForallE  ConLeche/Kernel/ExprOps.lean:836-839 *)
Definition CL_Expr_isForallE_def:
  (CL_Expr_isForallE (CL_Expr_forallE _ _) <=> T) /\
  (CL_Expr_isForallE _ <=> F)
End

(* Lean: ConLeche.Expr.binderPair?  ConLeche/Kernel/ExprOps.lean:841-846 *)
Definition CL_Expr_binderPairQ_def:
  CL_Expr_binderPairQ T (CL_Expr_lam t1 b1) (CL_Expr_lam t2 b2) = SOME (t1, (b1, (t2, b2))) /\
  CL_Expr_binderPairQ F (CL_Expr_forallE t1 b1) (CL_Expr_forallE t2 b2) = SOME (t1, (b1, (t2, b2))) /\
  CL_Expr_binderPairQ _ _ _ = NONE
End

(* Lean: ConLeche.Expr.getAppFn  ConLeche/Kernel/ExprOps.lean:848-851 *)
Definition CL_Expr_getAppFn_def:
  CL_Expr_getAppFn (CL_Expr_app f _) = CL_Expr_getAppFn f /\
  CL_Expr_getAppFn e = e
End

(* Lean: ConLeche.Expr.getAppArgs  ConLeche/Kernel/ExprOps.lean:853-856 *)
Definition CL_Expr_getAppArgs_def:
  CL_Expr_getAppArgs (CL_Expr_app f a) = CL_Expr_getAppArgs f ++ [a] /\
  CL_Expr_getAppArgs _ = []
End

(* Lean: ConLeche.Expr.mkAppN  ConLeche/Kernel/ExprOps.lean:858-861 *)
Definition CL_Expr_mkAppN_def:
  CL_Expr_mkAppN f [] = f /\
  CL_Expr_mkAppN f (a :: ass) = CL_Expr_mkAppN (CL_Expr_app f a) ass
End

(* Lean: ConLeche.Expr.lamBody  ConLeche/Kernel/ExprOps.lean:863-869 *)
Definition CL_Expr_lamBody_def:
  CL_Expr_lamBody (SUC k) (CL_Expr_lam _ b) = CL_Expr_lamBody k b /\
  CL_Expr_lamBody _ e = e
End

(* Lean: ConLeche.Expr.stripLams  ConLeche/Kernel/ExprOps.lean:871-877 *)
Definition CL_Expr_stripLams_def:
  CL_Expr_stripLams 0 e = SOME ([], e) /\
  CL_Expr_stripLams (SUC k) (CL_Expr_lam ty b) =
    OPTION_MAP (\x. let (bs, e) = x in (ty :: bs, e)) (CL_Expr_stripLams k b) /\
  CL_Expr_stripLams (SUC _) _ = NONE
End

(* Lean: ConLeche.Expr.stripPis  ConLeche/Kernel/ExprOps.lean:879-885 *)
Definition CL_Expr_stripPis_def:
  CL_Expr_stripPis 0 e = SOME ([], e) /\
  CL_Expr_stripPis (SUC k) (CL_Expr_forallE ty b) =
    OPTION_MAP (\x. let (bs, e) = x in (ty :: bs, e)) (CL_Expr_stripPis k b) /\
  CL_Expr_stripPis (SUC _) _ = NONE
End

(* Lean: ConLeche.Expr.piResult  ConLeche/Kernel/ExprOps.lean:887-891 *)
Definition CL_Expr_piResult_def:
  CL_Expr_piResult (CL_Expr_forallE _ b) = CL_Expr_piResult b /\
  CL_Expr_piResult e = e
End

(* Lean: ConLeche.Expr.instSpine  ConLeche/Kernel/ExprOps.lean:918-926 *)
Definition CL_Expr_instSpine_def:
  CL_Expr_instSpine [] _ e = e /\
  CL_Expr_instSpine (a :: ass) t e = CL_Expr_instSpine ass (t - 1) (CL_Expr_instantiate1 e a t)
End

(* Lean: ConLeche.Expr.bvarBoundGo  ConLeche/Kernel/ExprOps.lean:153-177 *)
Definition CL_Expr_bvarBoundGo_def:
  CL_Expr_bvarBoundGo memo e =
    case FLOOKUP memo e of
      SOME r => (r, memo)
    | NONE =>
          (let (r, memo1) = (case e of
                    CL_Expr_bvar i => (i + 1, memo)
                  | CL_Expr_fvar _ _ => (0, memo)
                  | CL_Expr_sort _ => (0, memo)
                  | CL_Expr_const _ _ => (0, memo)
                  | CL_Expr_lit _ => (0, memo)
                  | CL_Expr_app f a =>
                        (let (rf, memo1) = CL_Expr_bvarBoundGo memo f in
                         let (ra, memo2) = CL_Expr_bvarBoundGo memo1 a in (MAX rf ra, memo2))
                  | CL_Expr_lam ty body =>
                        (let (rt, memo1) = CL_Expr_bvarBoundGo memo ty in
                         let (rb, memo2) = CL_Expr_bvarBoundGo memo1 body in (MAX rt (rb - 1), memo2))
                  | CL_Expr_forallE ty body =>
                        (let (rt, memo1) = CL_Expr_bvarBoundGo memo ty in
                         let (rb, memo2) = CL_Expr_bvarBoundGo memo1 body in (MAX rt (rb - 1), memo2))
                  | CL_Expr_letE ty vall body =>
                        (let (rt, memo1) = CL_Expr_bvarBoundGo memo ty in
                         let (rv, memo2) = CL_Expr_bvarBoundGo memo1 vall in
                         let (rb, memo3) = CL_Expr_bvarBoundGo memo2 body in
                         (MAX (MAX rt rv) (rb - 1), memo3))
                  | CL_Expr_proj _ _ sub => CL_Expr_bvarBoundGo memo sub) in
           (r, memo1 |+ (e, r)))
End

(* Lean: ConLeche.Expr.bvarBoundMemo  ConLeche/Kernel/ExprOps.lean:179-180 *)
Definition CL_Expr_bvarBoundMemo_def:
  CL_Expr_bvarBoundMemo e = FST (CL_Expr_bvarBoundGo FEMPTY e)
End

(* Lean: ConLeche.Expr.bvarB  ConLeche/Kernel/ExprOps.lean:212-217 *)
Definition CL_Expr_bvarB_def:
  CL_Expr_bvarB e = let r = CL_Expr_bvarBRaw e in if r = CL_satRange then CL_Expr_bvarBoundMemo e else r
End
