Theory CLT3_Cached_ExprOpsC
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Cached_ExprNodes CLT3_Kernel_CoreDefs CLT3_Kernel_Expr CLT3_Kernel_ExprOps CLT_Kernel_CoreDefs CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Expr.instLevelParamsP  ConLeche/Cached/ExprOpsC.lean:1100-1117 *)
Definition CL_Expr_instLevelParamsP_def:
  CL_Expr_instLevelParamsP ks us e =
    if ~CL_Expr_hasLP e then
      e
    else
      case e of
        CL_Expr_bvar _ => e
      | CL_Expr_lit _ => e
      | CL_Expr_sort u => CL_Expr_mkSort (CL_Level_subst ks us u)
      | CL_Expr_const n vs => CL_Expr_mkConst n (MAP (CL_Level_subst ks us) vs)
      | CL_Expr_fvar idx ty => CL_Expr_mkFVar idx (CL_Expr_instLevelParamsP ks us ty)
      | CL_Expr_app f a =>
            CL_Expr_mkApp (CL_Expr_instLevelParamsP ks us f) (CL_Expr_instLevelParamsP ks us a)
      | CL_Expr_lam ty body =>
            CL_Expr_mkLam (CL_Expr_instLevelParamsP ks us ty) (CL_Expr_instLevelParamsP ks us body)
      | CL_Expr_forallE ty body =>
            CL_Expr_mkForallE (CL_Expr_instLevelParamsP ks us ty) (CL_Expr_instLevelParamsP ks us body)
      | CL_Expr_letE ty vall body =>
            CL_Expr_mkLetE (CL_Expr_instLevelParamsP ks us ty) (CL_Expr_instLevelParamsP ks us vall)
              (CL_Expr_instLevelParamsP ks us body)
      | CL_Expr_proj s i sub => CL_Expr_mkProj s i (CL_Expr_instLevelParamsP ks us sub)
End

(* Lean: ConLeche.Expr.instLevelParams  ConLeche/Cached/ExprOpsC.lean:1173-1177 *)
Definition CL_Expr_instLevelParams_def:
  CL_Expr_instLevelParams ks us e = if ~CL_Expr_hasLP e then e else CL_Expr_instLevelParamsP ks us e
End

(* Lean: ConLeche.Expr.getAppArgsAccC  ConLeche/Cached/ExprOpsC.lean:29-32 *)
Definition CL_Expr_getAppArgsAccC_def:
  CL_Expr_getAppArgsAccC (CL_Expr_app f a) acc = CL_Expr_getAppArgsAccC f (a :: acc) /\
  CL_Expr_getAppArgsAccC _ acc = acc
End

(* Lean: ConLeche.Expr.getAppArgsC  ConLeche/Cached/ExprOpsC.lean:34-35 *)
Definition CL_Expr_getAppArgsC_def:
  CL_Expr_getAppArgsC e = CL_Expr_getAppArgsAccC e []
End

(* Lean: ConLeche.Expr.instantiate1P  ConLeche/Cached/ExprOpsC.lean:423-437 *)
Definition CL_Expr_instantiate1P_def:
  CL_Expr_instantiate1P v e d =
    if CL_Expr_bvarB e <= d then
      e
    else
      case e of
        CL_Expr_bvar i => (if i = d then v else if i > d then CL_Expr_mkBvar (i - 1) else e)
      | CL_Expr_fvar _ _ => e
      | CL_Expr_sort _ => e
      | CL_Expr_const _ _ => e
      | CL_Expr_lit _ => e
      | CL_Expr_app f a => CL_Expr_mkApp (CL_Expr_instantiate1P v f d) (CL_Expr_instantiate1P v a d)
      | CL_Expr_lam ty body =>
            CL_Expr_mkLam (CL_Expr_instantiate1P v ty d) (CL_Expr_instantiate1P v body (d + 1))
      | CL_Expr_forallE ty body =>
            CL_Expr_mkForallE (CL_Expr_instantiate1P v ty d) (CL_Expr_instantiate1P v body (d + 1))
      | CL_Expr_letE ty vall body =>
            CL_Expr_mkLetE (CL_Expr_instantiate1P v ty d) (CL_Expr_instantiate1P v vall d)
              (CL_Expr_instantiate1P v body (d + 1))
      | CL_Expr_proj sn i sub => CL_Expr_mkProj sn i (CL_Expr_instantiate1P v sub d)
End

(* Lean: ConLeche.Expr.instantiate1C  ConLeche/Cached/ExprOpsC.lean:486-489 *)
Definition CL_Expr_instantiate1C_def:
  CL_Expr_instantiate1C e v d = if CL_Expr_bvarB e <= d then e else CL_Expr_instantiate1P v e d
End

(* Lean: ConLeche.Expr.instantiateRevP  ConLeche/Cached/ExprOpsC.lean:639-667 *)
Definition CL_Expr_instantiateRevP_def:
  CL_Expr_instantiateRevP vs n e k d =
    if k = 0 then
      e
    else if CL_Expr_bvarB e <= d then
      e
    else
      case e of
        CL_Expr_bvar i =>
            (if i < d then
               e
             else if i - d < k then
               if i - d < n /\ n <= LENGTH vs then
                 let w = EL (n - 1 - (i - d)) vs in
                 if i - d = 0 \/ CL_Expr_bvarB w <= d then w else CL_Expr_instantiateRevP vs n w (i - d) d
               else
                 e
             else
               CL_Expr_mkBvar (i - k))
      | CL_Expr_fvar _ _ => e
      | CL_Expr_sort _ => e
      | CL_Expr_const _ _ => e
      | CL_Expr_lit _ => e
      | CL_Expr_app f a =>
            CL_Expr_mkApp (CL_Expr_instantiateRevP vs n f k d) (CL_Expr_instantiateRevP vs n a k d)
      | CL_Expr_lam ty body =>
            CL_Expr_mkLam (CL_Expr_instantiateRevP vs n ty k d)
              (CL_Expr_instantiateRevP vs n body k (d + 1))
      | CL_Expr_forallE ty body =>
            CL_Expr_mkForallE (CL_Expr_instantiateRevP vs n ty k d)
              (CL_Expr_instantiateRevP vs n body k (d + 1))
      | CL_Expr_letE ty vall body =>
            CL_Expr_mkLetE (CL_Expr_instantiateRevP vs n ty k d) (CL_Expr_instantiateRevP vs n vall k d)
              (CL_Expr_instantiateRevP vs n body k (d + 1))
      | CL_Expr_proj sn i sub => CL_Expr_mkProj sn i (CL_Expr_instantiateRevP vs n sub k d)
Termination
  WF_REL_TAC ‘inv_image (measure I LEX measure CL_Expr_size) (\(vs, n, e, k, d). (k, e))’ >> rw [CLT_Kernel_ExprTheory.CL_Expr_size_def]
End

(* Lean: ConLeche.Expr.instantiateRevRange  ConLeche/Cached/ExprOpsC.lean:780-790 *)
Definition CL_Expr_instantiateRevRange_def:
  CL_Expr_instantiateRevRange e vs s n d =
    let n1 = MIN n (LENGTH vs) in
    if n1 - s = 0 then e else if CL_Expr_bvarB e <= d then e else CL_Expr_instantiateRevP vs n1 e (n1 - s) d
End

(* Lean: ConLeche.Expr.instantiateRev  ConLeche/Cached/ExprOpsC.lean:792-795 *)
Definition CL_Expr_instantiateRev_def:
  CL_Expr_instantiateRev e vs d = CL_Expr_instantiateRevRange e vs 0 (LENGTH vs) d
End

(* Lean: ConLeche.Expr.instantiateListP  ConLeche/Cached/ExprOpsC.lean:491-519 *)
Definition CL_Expr_instantiateListP_def:
  CL_Expr_instantiateListP vs e k d =
    if k = 0 then
      e
    else if CL_Expr_bvarB e <= d then
      e
    else
      case e of
        CL_Expr_bvar i =>
            (if i < d then
               e
             else if i - d < k then
               if i - d < LENGTH vs then
                 let w = EL (i - d) vs in
                 if i - d = 0 \/ CL_Expr_bvarB w <= d then w else CL_Expr_instantiateListP vs w (i - d) d
               else
                 e
             else
               CL_Expr_mkBvar (i - k))
      | CL_Expr_fvar _ _ => e
      | CL_Expr_sort _ => e
      | CL_Expr_const _ _ => e
      | CL_Expr_lit _ => e
      | CL_Expr_app f a =>
            CL_Expr_mkApp (CL_Expr_instantiateListP vs f k d) (CL_Expr_instantiateListP vs a k d)
      | CL_Expr_lam ty body =>
            CL_Expr_mkLam (CL_Expr_instantiateListP vs ty k d) (CL_Expr_instantiateListP vs body k (d + 1))
      | CL_Expr_forallE ty body =>
            CL_Expr_mkForallE (CL_Expr_instantiateListP vs ty k d)
              (CL_Expr_instantiateListP vs body k (d + 1))
      | CL_Expr_letE ty vall body =>
            CL_Expr_mkLetE (CL_Expr_instantiateListP vs ty k d) (CL_Expr_instantiateListP vs vall k d)
              (CL_Expr_instantiateListP vs body k (d + 1))
      | CL_Expr_proj sn i sub => CL_Expr_mkProj sn i (CL_Expr_instantiateListP vs sub k d)
Termination
  WF_REL_TAC ‘inv_image (measure I LEX measure CL_Expr_size) (\(vs, e, k, d). (k, e))’ >> rw [CLT_Kernel_ExprTheory.CL_Expr_size_def]
End

(* Lean: ConLeche.Expr.instantiateListC  ConLeche/Cached/ExprOpsC.lean:630-637 *)
Definition CL_Expr_instantiateListC_def:
  CL_Expr_instantiateListC e [] d = e /\
  CL_Expr_instantiateListC e (v :: vs') d =
    (let a = v :: vs' in if CL_Expr_bvarB e <= d then e else CL_Expr_instantiateListP a e (LENGTH a) d)
End

(* Lean: ConLeche.Expr.piResidualAcc  ConLeche/Cached/ExprOpsC.lean:2141-2161 *)
Definition CL_Expr_piResidualAcc_def:
  CL_Expr_piResidualAcc acc e [] = SOME (CL_Expr_instantiateListC e acc 0) /\
  CL_Expr_piResidualAcc acc e (a :: ass) =
    (case e of
       CL_Expr_forallE _ b => CL_Expr_piResidualAcc (a :: acc) b ass
     | CL_Expr_bvar _ =>
           (case acc of
              [] => NONE
            | _ :: _ => CL_Expr_piResidualAcc [] (CL_Expr_instantiateListC e acc 0) (a :: ass))
     | _ => NONE)
Termination
  WF_REL_TAC ‘inv_image (measure I LEX measure I) (\(acc, e, ass). (LENGTH ass, LENGTH acc))’ >> rw []
End

(* Lean: ConLeche.Expr.piResidual  ConLeche/Cached/ExprOpsC.lean:2163-2165 *)
Definition CL_Expr_piResidual_def:
  CL_Expr_piResidual e args = CL_Expr_piResidualAcc [] e args
End

(* Lean: ConLeche.Expr.instSpineChainC  ConLeche/Cached/ExprOpsC.lean:2130-2133 *)
Definition CL_Expr_instSpineChainC_def:
  CL_Expr_instSpineChainC [] _ e = e /\
  CL_Expr_instSpineChainC (a :: ass) t e = CL_Expr_instSpineChainC ass (t - 1) (CL_Expr_instantiate1C e a t)
End

(* Lean: ConLeche.Expr.instSpineC  ConLeche/Cached/ExprOpsC.lean:2135-2139 *)
Definition CL_Expr_instSpineC_def:
  CL_Expr_instSpineC args t e =
    if LENGTH args = t + 1 then CL_Expr_instantiateRev e args 0 else CL_Expr_instSpineChainC args t e
End

(* Lean: ConLeche.Expr.fvarLeavesGoC  ConLeche/Cached/ExprOpsC.lean:1955-2009 *)
Definition CL_Expr_fvarLeavesGoC_def:
  CL_Expr_fvarLeavesGoC acc seen e =
    if CL_Expr_fvarB e = 0 then
      (acc, seen)
    else
      case FLOOKUP seen e of
        SOME _ => (acc, seen)
      | NONE =>
            (let seen1 = seen |+ (e, ()) in
             case e of
               CL_Expr_bvar _ => (acc, seen1)
             | CL_Expr_sort _ => (acc, seen1)
             | CL_Expr_const _ _ => (acc, seen1)
             | CL_Expr_lit _ => (acc, seen1)
             | CL_Expr_fvar idx ty => CL_Expr_fvarLeavesGoC ((idx, ty) :: acc) seen1 ty
             | CL_Expr_app f a =>
                   (let (acc1, seen2) = CL_Expr_fvarLeavesGoC acc seen1 f in
                    CL_Expr_fvarLeavesGoC acc1 seen2 a)
             | CL_Expr_lam ty body =>
                   (let (acc1, seen2) = CL_Expr_fvarLeavesGoC acc seen1 ty in
                    CL_Expr_fvarLeavesGoC acc1 seen2 body)
             | CL_Expr_forallE ty body =>
                   (let (acc1, seen2) = CL_Expr_fvarLeavesGoC acc seen1 ty in
                    CL_Expr_fvarLeavesGoC acc1 seen2 body)
             | CL_Expr_letE ty vall body =>
                   (let (acc1, seen2) = CL_Expr_fvarLeavesGoC acc seen1 ty in
                    let (acc2, seen3) = CL_Expr_fvarLeavesGoC acc1 seen2 vall in
                    CL_Expr_fvarLeavesGoC acc2 seen3 body)
             | CL_Expr_proj _ _ sub => CL_Expr_fvarLeavesGoC acc seen1 sub)
End

(* Lean: ConLeche.Expr.fvarLeavesC  ConLeche/Cached/ExprOpsC.lean:2011-2013 *)
Definition CL_Expr_fvarLeavesC_def:
  CL_Expr_fvarLeavesC e = FST (CL_Expr_fvarLeavesGoC [] FEMPTY e)
End

(* Lean: ConLeche.Expr.leafMem  ConLeche/Cached/ExprOpsC.lean:2015-2020 *)
Definition CL_Expr_leafMem_def:
  ((CL_Expr_leafMem : (num # CL_Expr) list -> num -> CL_Expr -> bool) [] _ _ <=> F) /\
  ((CL_Expr_leafMem : (num # CL_Expr) list -> num -> CL_Expr -> bool) ((i, t) :: rest) idx ty <=>
     i = idx /\ t = ty \/ CL_Expr_leafMem rest idx ty)
End

(* Lean: ConLeche.Expr.leavesSubP  ConLeche/Cached/ExprOpsC.lean:2022-2036 *)
Definition CL_Expr_leavesSubP_def:
  CL_Expr_leavesSubP bl e <=>
    if CL_Expr_fvarB e = 0 then
      T
    else
      case e of
        CL_Expr_bvar _ => T
      | CL_Expr_sort _ => T
      | CL_Expr_const _ _ => T
      | CL_Expr_lit _ => T
      | CL_Expr_fvar idx ty => CL_Expr_leafMem bl idx ty /\ CL_Expr_leavesSubP bl ty
      | CL_Expr_app f a => CL_Expr_leavesSubP bl f /\ CL_Expr_leavesSubP bl a
      | CL_Expr_lam ty body => CL_Expr_leavesSubP bl ty /\ CL_Expr_leavesSubP bl body
      | CL_Expr_forallE ty body => CL_Expr_leavesSubP bl ty /\ CL_Expr_leavesSubP bl body
      | CL_Expr_letE ty vall body =>
            (CL_Expr_leavesSubP bl ty /\ CL_Expr_leavesSubP bl vall) /\ CL_Expr_leavesSubP bl body
      | CL_Expr_proj _ _ sub => CL_Expr_leavesSubP bl sub
End

(* Lean: ConLeche.Expr.leavesSubC  ConLeche/Cached/ExprOpsC.lean:2116-2120 *)
Definition CL_Expr_leavesSubC_def:
  CL_Expr_leavesSubC bl e <=> case CL_Expr_fvarB e = 0 of T => T | F => CL_Expr_leavesSubP bl e
End

(* Lean: ConLeche.Expr.leafGuard  ConLeche/Cached/ExprOpsC.lean:2122-2126 *)
Definition CL_Expr_leafGuard_def:
  CL_Expr_leafGuard fab base <=> ~CL_Expr_hasFvar fab \/ CL_Expr_leavesSubC (CL_Expr_fvarLeavesC base) fab
End

(* Lean: ConLeche.Expr.wscopedBP  ConLeche/Cached/ExprOpsC.lean:1399-1413 *)
Definition CL_Expr_wscopedBP_def:
  CL_Expr_wscopedBP e d <=>
    if CL_Expr_fvarB e = 0 then
      T
    else
      case e of
        CL_Expr_bvar _ => T
      | CL_Expr_sort _ => T
      | CL_Expr_const _ _ => T
      | CL_Expr_lit _ => T
      | CL_Expr_fvar idx ty => idx < d /\ CL_Expr_wscopedBP ty idx
      | CL_Expr_app f a => CL_Expr_wscopedBP f d /\ CL_Expr_wscopedBP a d
      | CL_Expr_lam ty body => CL_Expr_wscopedBP ty d /\ CL_Expr_wscopedBP body d
      | CL_Expr_forallE ty body => CL_Expr_wscopedBP ty d /\ CL_Expr_wscopedBP body d
      | CL_Expr_letE ty vall body =>
            (CL_Expr_wscopedBP ty d /\ CL_Expr_wscopedBP vall d) /\ CL_Expr_wscopedBP body d
      | CL_Expr_proj _ _ sub => CL_Expr_wscopedBP sub d
End

(* Lean: ConLeche.Expr.wscopedBC  ConLeche/Cached/ExprOpsC.lean:1492-1497 *)
Definition CL_Expr_wscopedBC_def:
  CL_Expr_wscopedBC d e <=> case CL_Expr_fvarB e = 0 of T => T | F => CL_Expr_wscopedBP e d
End

(* Lean: ConLeche.openPisRawGoC  ConLeche/Cached/ExprOpsC.lean:2167-2182 *)
Definition CL_openPisRawGoC_def:
  CL_openPisRawGoC acc 0 e _ = SOME ([], (acc, e)) /\
  CL_openPisRawGoC acc (SUC n) (CL_Expr_forallE dom body) i =
    (let fv = CL_Expr_fvar i (CL_Expr_instantiateListC dom acc 0) in
     case CL_openPisRawGoC (fv :: acc) n body (i + 1) of
       SOME (fvs, (acc', e)) => SOME (fv :: fvs, (acc', e))
     | NONE => NONE) /\
  CL_openPisRawGoC acc (SUC _) _ _ = NONE
End

(* Lean: ConLeche.Expr.hasLooseBVarInP  ConLeche/Cached/ExprOpsC.lean:1602-1615 *)
Definition CL_Expr_hasLooseBVarInP_def:
  CL_Expr_hasLooseBVarInP w e d <=>
    if CL_Expr_bvarB e <= d then
      F
    else
      case e of
        CL_Expr_bvar j => d <= j /\ j < d + w
      | CL_Expr_fvar _ _ => F
      | CL_Expr_sort _ => F
      | CL_Expr_const _ _ => F
      | CL_Expr_lit _ => F
      | CL_Expr_app f a => CL_Expr_hasLooseBVarInP w f d \/ CL_Expr_hasLooseBVarInP w a d
      | CL_Expr_lam ty b => CL_Expr_hasLooseBVarInP w ty d \/ CL_Expr_hasLooseBVarInP w b (d + 1)
      | CL_Expr_forallE ty b => CL_Expr_hasLooseBVarInP w ty d \/ CL_Expr_hasLooseBVarInP w b (d + 1)
      | CL_Expr_letE t v b =>
            (CL_Expr_hasLooseBVarInP w t d \/ CL_Expr_hasLooseBVarInP w v d) \/
            CL_Expr_hasLooseBVarInP w b (d + 1)
      | CL_Expr_proj _ _ s => CL_Expr_hasLooseBVarInP w s d
End

(* Lean: ConLeche.Expr.hasLooseBVarInC  ConLeche/Cached/ExprOpsC.lean:1686-1690 *)
Definition CL_Expr_hasLooseBVarInC_def:
  CL_Expr_hasLooseBVarInC d w e <=>
    if w = 0 then F else if CL_Expr_bvarB e <= d then F else CL_Expr_hasLooseBVarInP w e d
End

(* Lean: ConLeche.projGuardFastC  ConLeche/Cached/ExprOpsC.lean:2265-2277 *)
Definition CL_projGuardFastC_def:
  CL_projGuardFastC 0 j (CL_Expr_forallE dom body) =
    (if CL_Expr_hasLooseBVarInC 0 j (CL_Expr_forallE dom body) then NONE else SOME dom) /\
  CL_projGuardFastC (SUC k) j (CL_Expr_forallE dom body) =
    (if CL_Expr_hasLooseBVarInC 0 j dom then NONE else CL_projGuardFastC k (j + 1) body) /\
  CL_projGuardFastC _ _ _ = NONE
End

(* Lean: ConLeche.Expr.hasLooseBVarBP  ConLeche/Cached/ExprOpsC.lean:1499-1502 *)
Definition CL_Expr_hasLooseBVarBP_def:
  CL_Expr_hasLooseBVarBP e i <=> CL_Expr_hasLooseBVarB i e
End

(* Lean: ConLeche.Expr.hasLooseBVarBC  ConLeche/Cached/ExprOpsC.lean:1587-1591 *)
Definition CL_Expr_hasLooseBVarBC_def:
  CL_Expr_hasLooseBVarBC i e <=> if CL_Expr_bvarB e <= i then F else CL_Expr_hasLooseBVarBP e i
End

(* Lean: ConLeche.projGuardRowsGoC  ConLeche/Cached/ExprOpsC.lean:2252-2263 *)
Definition CL_projGuardRowsGoC_def:
  CL_projGuardRowsGoC 0 d (CL_Expr_forallE dom _) = SOME [(d, dom)] /\
  CL_projGuardRowsGoC (SUC k) d (CL_Expr_forallE dom body) =
    (if CL_Expr_hasLooseBVarBC 0 body then
       case CL_projGuardRowsGoC k (d + 1) (CL_Expr_instantiate1C body (CL_Expr_fvar d dom) 0) of
         SOME rows => SOME ((d, dom) :: rows)
       | NONE => NONE
     else
       CL_projGuardRowsGoC k (d + 1) body) /\
  CL_projGuardRowsGoC _ _ _ = NONE
End

(* Lean: ConLeche.projGuardRowsC  ConLeche/Cached/ExprOpsC.lean:2279-2294 *)
Definition CL_projGuardRowsC_def:
  CL_projGuardRowsC nP idx cty =
    case CL_openPisRawGoC [] nP cty 0 of
      SOME (_, (acc, r)) =>
          (case CL_projGuardFastC idx 0 r of
             SOME dom => SOME [(nP + idx, CL_Expr_instantiateListC dom acc idx)]
           | NONE => CL_projGuardRowsGoC idx nP (CL_Expr_instantiateListC r acc 0))
    | NONE => NONE
End

(* Lean: ConLeche.Expr.abstractRangeP  ConLeche/Cached/ExprOpsC.lean:863-879 *)
Definition CL_Expr_abstractRangeP_def:
  CL_Expr_abstractRangeP d k e c =
    if CL_Expr_fvarB e <= d then
      e
    else
      case e of
        CL_Expr_fvar idx _ =>
            (if d <= idx /\ idx < d + k then CL_Expr_mkBvar (c + (d + k - 1 - idx)) else e)
      | CL_Expr_bvar _ => e
      | CL_Expr_sort _ => e
      | CL_Expr_const _ _ => e
      | CL_Expr_lit _ => e
      | CL_Expr_app f a => CL_Expr_mkApp (CL_Expr_abstractRangeP d k f c) (CL_Expr_abstractRangeP d k a c)
      | CL_Expr_lam ty body =>
            CL_Expr_mkLam (CL_Expr_abstractRangeP d k ty c) (CL_Expr_abstractRangeP d k body (c + 1))
      | CL_Expr_forallE ty body =>
            CL_Expr_mkForallE (CL_Expr_abstractRangeP d k ty c) (CL_Expr_abstractRangeP d k body (c + 1))
      | CL_Expr_letE ty vall body =>
            CL_Expr_mkLetE (CL_Expr_abstractRangeP d k ty c) (CL_Expr_abstractRangeP d k vall c)
              (CL_Expr_abstractRangeP d k body (c + 1))
      | CL_Expr_proj sn i sub => CL_Expr_mkProj sn i (CL_Expr_abstractRangeP d k sub c)
End

(* Lean: ConLeche.Expr.abstractRangeC  ConLeche/Cached/ExprOpsC.lean:927-934 *)
Definition CL_Expr_abstractRangeC_def:
  CL_Expr_abstractRangeC e d 0 c = e /\
  CL_Expr_abstractRangeC e d (SUC n) c =
    (if CL_Expr_fvarB e <= d then e else CL_Expr_abstractRangeP d (SUC n) e c)
End

(* Lean: ConLeche.ProjEntry.typeAtI  ConLeche/Cached/ExprOpsC.lean:1241-1260 *)
Definition CL_ProjEntry_typeAtI_def:
  CL_ProjEntry_typeAtI (entry:CL_ProjEntry) us targs pe =
    CL_Expr_instantiateRev (CL_Expr_instLevelParams entry.levelParams us entry.body) (SNOC pe targs) 0
End

(* Lean: ConLeche.Expr.abstract1P  ConLeche/Cached/ExprOpsC.lean:799-811 *)
Definition CL_Expr_abstract1P_def:
  CL_Expr_abstract1P d e k =
    if CL_Expr_fvarB e <= d then
      e
    else
      case e of
        CL_Expr_fvar idx _ => (if idx = d then CL_Expr_mkBvar k else e)
      | CL_Expr_bvar _ => e
      | CL_Expr_sort _ => e
      | CL_Expr_const _ _ => e
      | CL_Expr_lit _ => e
      | CL_Expr_app f a => CL_Expr_mkApp (CL_Expr_abstract1P d f k) (CL_Expr_abstract1P d a k)
      | CL_Expr_lam ty body => CL_Expr_mkLam (CL_Expr_abstract1P d ty k) (CL_Expr_abstract1P d body (k + 1))
      | CL_Expr_forallE ty body =>
            CL_Expr_mkForallE (CL_Expr_abstract1P d ty k) (CL_Expr_abstract1P d body (k + 1))
      | CL_Expr_letE ty vall body =>
            CL_Expr_mkLetE (CL_Expr_abstract1P d ty k) (CL_Expr_abstract1P d vall k)
              (CL_Expr_abstract1P d body (k + 1))
      | CL_Expr_proj sn i sub => CL_Expr_mkProj sn i (CL_Expr_abstract1P d sub k)
End

(* Lean: ConLeche.Expr.abstract1C  ConLeche/Cached/ExprOpsC.lean:858-861 *)
Definition CL_Expr_abstract1C_def:
  CL_Expr_abstract1C e d k = if CL_Expr_fvarB e <= d then e else CL_Expr_abstract1P d e k
End

(* Lean: ConLeche.Expr.mentionsAnyConstP  ConLeche/Cached/ExprOpsC.lean:1772-1783 *)
Definition CL_Expr_mentionsAnyConstP_def:
  (CL_Expr_mentionsAnyConstP names (CL_Expr_bvar _) <=> F) /\
  (CL_Expr_mentionsAnyConstP names (CL_Expr_sort _) <=> F) /\
  (CL_Expr_mentionsAnyConstP names (CL_Expr_lit _) <=> F) /\
  (CL_Expr_mentionsAnyConstP names (CL_Expr_const n _) <=> MEM n names) /\
  (CL_Expr_mentionsAnyConstP names (CL_Expr_fvar _ ty) <=> CL_Expr_mentionsAnyConstP names ty) /\
  (CL_Expr_mentionsAnyConstP names (CL_Expr_app f a) <=>
     CL_Expr_mentionsAnyConstP names f \/ CL_Expr_mentionsAnyConstP names a) /\
  (CL_Expr_mentionsAnyConstP names (CL_Expr_lam ty body) <=>
     CL_Expr_mentionsAnyConstP names ty \/ CL_Expr_mentionsAnyConstP names body) /\
  (CL_Expr_mentionsAnyConstP names (CL_Expr_forallE ty body) <=>
     CL_Expr_mentionsAnyConstP names ty \/ CL_Expr_mentionsAnyConstP names body) /\
  (CL_Expr_mentionsAnyConstP names (CL_Expr_letE ty vall body) <=>
     (CL_Expr_mentionsAnyConstP names ty \/ CL_Expr_mentionsAnyConstP names vall) \/
     CL_Expr_mentionsAnyConstP names body) /\
  (CL_Expr_mentionsAnyConstP names (CL_Expr_proj s _ sub) <=>
     MEM s names \/ CL_Expr_mentionsAnyConstP names sub)
End

(* Lean: ConLeche.Expr.mentionsAnyConstC  ConLeche/Cached/ExprOpsC.lean:1841-1843 *)
Definition CL_Expr_mentionsAnyConstC_def:
  CL_Expr_mentionsAnyConstC names e <=> CL_Expr_mentionsAnyConstP names e
End

(* Lean: ConLeche.Expr.allLevelParamsDefinedP  ConLeche/Cached/ExprOpsC.lean:2298-2318 *)
Definition CL_Expr_allLevelParamsDefinedP_def:
  CL_Expr_allLevelParamsDefinedP params e <=>
    if CL_Expr_hasLP e then
      case e of
        CL_Expr_bvar _ => T
      | CL_Expr_lit _ => T
      | CL_Expr_sort u => CL_Level_allParamsDefined params u
      | CL_Expr_const _ us => EVERY (CL_Level_allParamsDefined params) us
      | CL_Expr_fvar _ ty => CL_Expr_allLevelParamsDefinedP params ty
      | CL_Expr_app f a =>
            CL_Expr_allLevelParamsDefinedP params f /\ CL_Expr_allLevelParamsDefinedP params a
      | CL_Expr_lam ty body =>
            CL_Expr_allLevelParamsDefinedP params ty /\ CL_Expr_allLevelParamsDefinedP params body
      | CL_Expr_forallE ty body =>
            CL_Expr_allLevelParamsDefinedP params ty /\ CL_Expr_allLevelParamsDefinedP params body
      | CL_Expr_letE ty vall body =>
            (CL_Expr_allLevelParamsDefinedP params ty /\ CL_Expr_allLevelParamsDefinedP params vall) /\
            CL_Expr_allLevelParamsDefinedP params body
      | CL_Expr_proj _ _ sub => CL_Expr_allLevelParamsDefinedP params sub
    else
      T
End

(* Lean: ConLeche.Expr.allLevelParamsDefinedC  ConLeche/Cached/ExprOpsC.lean:2409-2413 *)
Definition CL_Expr_allLevelParamsDefinedC_def:
  CL_Expr_allLevelParamsDefinedC params e <=>
    if CL_Expr_hasLP e then CL_Expr_allLevelParamsDefinedP params e else T
End

(* Lean: ConLeche.Expr.substConstAllC  ConLeche/Cached/ExprOpsC.lean:1236-1239 *)
Definition CL_Expr_substConstAllC_def:
  CL_Expr_substConstAllC n r e = CL_Expr_substConstAll n r e
End

(* Lean: ConLeche.Expr.liftLooseBVarsP  ConLeche/Cached/ExprOpsC.lean:261-276 *)
Definition CL_Expr_liftLooseBVarsP_def:
  CL_Expr_liftLooseBVarsP amount e c =
    if CL_Expr_bvarB e <= c then
      e
    else
      case e of
        CL_Expr_bvar i => (if i >= c then CL_Expr_mkBvar (i + amount) else e)
      | CL_Expr_fvar _ _ => e
      | CL_Expr_sort _ => e
      | CL_Expr_const _ _ => e
      | CL_Expr_lit _ => e
      | CL_Expr_app f a =>
            CL_Expr_mkApp (CL_Expr_liftLooseBVarsP amount f c) (CL_Expr_liftLooseBVarsP amount a c)
      | CL_Expr_lam ty body =>
            CL_Expr_mkLam (CL_Expr_liftLooseBVarsP amount ty c)
              (CL_Expr_liftLooseBVarsP amount body (c + 1))
      | CL_Expr_forallE ty body =>
            CL_Expr_mkForallE (CL_Expr_liftLooseBVarsP amount ty c)
              (CL_Expr_liftLooseBVarsP amount body (c + 1))
      | CL_Expr_letE ty vall body =>
            CL_Expr_mkLetE (CL_Expr_liftLooseBVarsP amount ty c) (CL_Expr_liftLooseBVarsP amount vall c)
              (CL_Expr_liftLooseBVarsP amount body (c + 1))
      | CL_Expr_proj sn i sub => CL_Expr_mkProj sn i (CL_Expr_liftLooseBVarsP amount sub c)
End

(* Lean: ConLeche.Expr.instantiateLiftP  ConLeche/Cached/ExprOpsC.lean:348-366 *)
Definition CL_Expr_instantiateLiftP_def:
  CL_Expr_instantiateLiftP vs e d =
    if CL_Expr_bvarB e <= d then
      e
    else
      case e of
        CL_Expr_bvar i =>
            (if i < d then
               e
             else if i - d < LENGTH vs then
               CL_Expr_liftLooseBVarsP d (EL (i - d) vs) 0
             else
               CL_Expr_mkBvar (i - LENGTH vs))
      | CL_Expr_fvar _ _ => e
      | CL_Expr_sort _ => e
      | CL_Expr_const _ _ => e
      | CL_Expr_lit _ => e
      | CL_Expr_app f a => CL_Expr_mkApp (CL_Expr_instantiateLiftP vs f d) (CL_Expr_instantiateLiftP vs a d)
      | CL_Expr_lam ty body =>
            CL_Expr_mkLam (CL_Expr_instantiateLiftP vs ty d) (CL_Expr_instantiateLiftP vs body (d + 1))
      | CL_Expr_forallE ty body =>
            CL_Expr_mkForallE (CL_Expr_instantiateLiftP vs ty d) (CL_Expr_instantiateLiftP vs body (d + 1))
      | CL_Expr_letE ty vall body =>
            CL_Expr_mkLetE (CL_Expr_instantiateLiftP vs ty d) (CL_Expr_instantiateLiftP vs vall d)
              (CL_Expr_instantiateLiftP vs body (d + 1))
      | CL_Expr_proj sn i sub => CL_Expr_mkProj sn i (CL_Expr_instantiateLiftP vs sub d)
End

(* Lean: ConLeche.Expr.instantiateLiftC  ConLeche/Cached/ExprOpsC.lean:417-421 *)
Definition CL_Expr_instantiateLiftC_def:
  CL_Expr_instantiateLiftC e vs d = if CL_Expr_bvarB e <= d then e else CL_Expr_instantiateLiftP vs e d
End

(* Lean: ConLeche.Expr.liftLooseBVarsC  ConLeche/Cached/ExprOpsC.lean:325-329 *)
Definition CL_Expr_liftLooseBVarsC_def:
  CL_Expr_liftLooseBVarsC amount e c =
    if CL_Expr_bvarB e <= c then e else CL_Expr_liftLooseBVarsP amount e c
End

(* Lean: ConLeche.Expr.piDomsMentionAnyC  ConLeche/Cached/ExprOpsC.lean:2246-2250 *)
Definition CL_Expr_piDomsMentionAnyC_def:
  (CL_Expr_piDomsMentionAnyC names (CL_Expr_forallE ty b) <=>
     CL_Expr_mentionsAnyConstC names ty \/ CL_Expr_piDomsMentionAnyC names b) /\
  (CL_Expr_piDomsMentionAnyC names _ <=> F)
End

(* Lean: ConLeche.Expr.instPisWithC  ConLeche/Cached/ExprOpsC.lean:2232-2237 *)
Definition CL_Expr_instPisWithC_def:
  CL_Expr_instPisWithC [] e = SOME e /\
  CL_Expr_instPisWithC (a :: ass) (CL_Expr_forallE _ body) =
    CL_Expr_instPisWithC ass (CL_Expr_instantiate1C body a 0) /\
  CL_Expr_instPisWithC (_ :: _) _ = NONE
End

(* Lean: ConLeche.openPisAtFvarsGoC  ConLeche/Cached/ExprOpsC.lean:2184-2191 *)
Definition CL_openPisAtFvarsGoC_def:
  CL_openPisAtFvarsGoC acc n e i =
    case CL_openPisRawGoC acc n e i of
      SOME (fvs, (acc', r)) => SOME (fvs, CL_Expr_instantiateListC r acc' 0)
    | NONE => NONE
End

(* Lean: ConLeche.openPisAtFvarsC  ConLeche/Cached/ExprOpsC.lean:2193-2201 *)
Definition CL_openPisAtFvarsC_def:
  CL_openPisAtFvarsC n e i = CL_openPisAtFvarsGoC [] n e i
End

(* Lean: ConLeche.Expr.replaceFVarsP  ConLeche/Cached/ExprOpsC.lean:944-956 *)
Definition CL_Expr_replaceFVarsP_def:
  CL_Expr_replaceFVarsP f e =
    if CL_Expr_fvarB e = 0 then
      e
    else
      case e of
        CL_Expr_fvar i ty => CL_Option_getD (f i) (CL_Expr_fvar i ty)
      | CL_Expr_bvar _ => e
      | CL_Expr_sort _ => e
      | CL_Expr_const _ _ => e
      | CL_Expr_lit _ => e
      | CL_Expr_app a b => CL_Expr_mkApp (CL_Expr_replaceFVarsP f a) (CL_Expr_replaceFVarsP f b)
      | CL_Expr_lam ty body => CL_Expr_mkLam (CL_Expr_replaceFVarsP f ty) (CL_Expr_replaceFVarsP f body)
      | CL_Expr_forallE ty body =>
            CL_Expr_mkForallE (CL_Expr_replaceFVarsP f ty) (CL_Expr_replaceFVarsP f body)
      | CL_Expr_letE ty vall body =>
            CL_Expr_mkLetE (CL_Expr_replaceFVarsP f ty) (CL_Expr_replaceFVarsP f vall)
              (CL_Expr_replaceFVarsP f body)
      | CL_Expr_proj sn i sub => CL_Expr_mkProj sn i (CL_Expr_replaceFVarsP f sub)
End

(* Lean: ConLeche.Expr.replaceFVarsC  ConLeche/Cached/ExprOpsC.lean:1004-1007 *)
Definition CL_Expr_replaceFVarsC_def:
  CL_Expr_replaceFVarsC f e = if CL_Expr_fvarB e = 0 then e else CL_Expr_replaceFVarsP f e
End

(* Lean: ConLeche.Expr.closeTelescopeGoC  ConLeche/Cached/ExprOpsC.lean:2203-2212 *)
Definition CL_Expr_closeTelescopeGoC_def:
  CL_Expr_closeTelescopeGoC i k [] body = CL_Expr_abstractRangeC body i k 0 /\
  CL_Expr_closeTelescopeGoC i k (dom :: bs) body =
    CL_Expr_mkForallE (CL_Expr_abstractRangeC dom i k 0) (CL_Expr_closeTelescopeGoC i (k + 1) bs body)
End

(* Lean: ConLeche.Expr.closeTelescopeC  ConLeche/Cached/ExprOpsC.lean:2214-2216 *)
Definition CL_Expr_closeTelescopeC_def:
  CL_Expr_closeTelescopeC bs i body = CL_Expr_closeTelescopeGoC i 0 bs body
End

(* Lean: ConLeche.Expr.nestOccP  ConLeche/Cached/ExprOpsC.lean:1706-1716 *)
Definition CL_Expr_nestOccP_def:
  (CL_Expr_nestOccP names lo hi (CL_Expr_bvar _) <=> F) /\
  (CL_Expr_nestOccP names lo hi (CL_Expr_sort _) <=> F) /\
  (CL_Expr_nestOccP names lo hi (CL_Expr_lit _) <=> F) /\
  (CL_Expr_nestOccP names lo hi (CL_Expr_fvar i _) <=> lo <= i /\ i < hi) /\
  (CL_Expr_nestOccP names lo hi (CL_Expr_const n _) <=> MEM n names) /\
  (CL_Expr_nestOccP names lo hi (CL_Expr_app f a) <=>
     CL_Expr_nestOccP names lo hi f \/ CL_Expr_nestOccP names lo hi a) /\
  (CL_Expr_nestOccP names lo hi (CL_Expr_lam ty body) <=>
     CL_Expr_nestOccP names lo hi ty \/ CL_Expr_nestOccP names lo hi body) /\
  (CL_Expr_nestOccP names lo hi (CL_Expr_forallE ty body) <=>
     CL_Expr_nestOccP names lo hi ty \/ CL_Expr_nestOccP names lo hi body) /\
  (CL_Expr_nestOccP names lo hi (CL_Expr_letE ty vall body) <=>
     (CL_Expr_nestOccP names lo hi ty \/ CL_Expr_nestOccP names lo hi vall) \/
     CL_Expr_nestOccP names lo hi body) /\
  (CL_Expr_nestOccP names lo hi (CL_Expr_proj _ _ sub) <=> CL_Expr_nestOccP names lo hi sub)
End

(* Lean: ConLeche.Expr.nestOccC  ConLeche/Cached/ExprOpsC.lean:1768-1770 *)
Definition CL_Expr_nestOccC_def:
  CL_Expr_nestOccC names lo hi e <=> CL_Expr_nestOccP names lo hi e
End

(* Lean: ConLeche.Expr.depthP  ConLeche/Cached/ExprOpsC.lean:1912-1919 *)
Definition CL_Expr_depthP_def:
  CL_Expr_depthP (CL_Expr_app f a) = MAX (CL_Expr_depthP f) (CL_Expr_depthP a) + 1 /\
  CL_Expr_depthP (CL_Expr_lam ty body) = MAX (CL_Expr_depthP ty) (CL_Expr_depthP body) + 1 /\
  CL_Expr_depthP (CL_Expr_forallE ty body) = MAX (CL_Expr_depthP ty) (CL_Expr_depthP body) + 1 /\
  CL_Expr_depthP (CL_Expr_letE ty vall body) =
    MAX (MAX (CL_Expr_depthP ty) (CL_Expr_depthP vall)) (CL_Expr_depthP body) + 1 /\
  CL_Expr_depthP (CL_Expr_proj _ _ sub) = CL_Expr_depthP sub + 1 /\
  CL_Expr_depthP (CL_Expr_bvar _) = 1 /\
  CL_Expr_depthP (CL_Expr_fvar _ _) = 1 /\
  CL_Expr_depthP (CL_Expr_sort _) = 1 /\
  CL_Expr_depthP (CL_Expr_const _ _) = 1 /\
  CL_Expr_depthP (CL_Expr_lit _) = 1
End

(* Lean: ConLeche.Expr.depthC  ConLeche/Cached/ExprOpsC.lean:1951-1953 *)
Definition CL_Expr_depthC_def:
  CL_Expr_depthC e = CL_Expr_depthP e
End

(* Lean: ConLeche.Expr.abstractPrefixC  ConLeche/Cached/ExprOpsC.lean:2227-2230 *)
Definition CL_Expr_abstractPrefixC_def:
  CL_Expr_abstractPrefixC k c e = CL_Expr_abstractRangeC e 0 k c
End

(* Lean: ConLeche.Expr.closeLamsGoC  ConLeche/Cached/ExprOpsC.lean:2218-2221 *)
Definition CL_Expr_closeLamsGoC_def:
  CL_Expr_closeLamsGoC i k [] body = CL_Expr_abstractRangeC body i k 0 /\
  CL_Expr_closeLamsGoC i k (dom :: bs) body =
    CL_Expr_mkLam (CL_Expr_abstractRangeC dom i k 0) (CL_Expr_closeLamsGoC i (k + 1) bs body)
End

(* Lean: ConLeche.Expr.closeLamsC  ConLeche/Cached/ExprOpsC.lean:2223-2225 *)
Definition CL_Expr_closeLamsC_def:
  CL_Expr_closeLamsC bs i body = CL_Expr_closeLamsGoC i 0 bs body
End

(* Lean: ConLeche.Expr.targetPiDomsWithC  ConLeche/Cached/ExprOpsC.lean:2239-2244 *)
Definition CL_Expr_targetPiDomsWithC_def:
  CL_Expr_targetPiDomsWithC [] _ = SOME [] /\
  CL_Expr_targetPiDomsWithC (x :: xs) (CL_Expr_forallE d b) =
    OPTION_MAP (\x1. d :: x1) (CL_Expr_targetPiDomsWithC xs (CL_Expr_instantiate1C b x 0)) /\
  CL_Expr_targetPiDomsWithC (_ :: _) _ = NONE
End

(* Lean: ConLeche.Expr.targetAbsConst  ConLeche/Cached/ExprOpsC.lean:1019-1026 *)
Definition CL_Expr_targetAbsConst_def:
  CL_Expr_targetAbsConst names lvls holes n us =
    if us = lvls then
      case CL_List_findIdxQ (\x. x = n) names of
        SOME t => CL_List_getD holes t (CL_Expr_const n us)
      | NONE => CL_Expr_const n us
    else
      CL_Expr_const n us
End

(* Lean: ConLeche.Expr.targetAbsP  ConLeche/Cached/ExprOpsC.lean:1028-1040 *)
Definition CL_Expr_targetAbsP_def:
  CL_Expr_targetAbsP names lvls holes (CL_Expr_bvar i) = CL_Expr_bvar i /\
  CL_Expr_targetAbsP names lvls holes (CL_Expr_fvar idx type) = CL_Expr_fvar idx type /\
  CL_Expr_targetAbsP names lvls holes (CL_Expr_sort u) = CL_Expr_sort u /\
  CL_Expr_targetAbsP names lvls holes (CL_Expr_lit l) = CL_Expr_lit l /\
  CL_Expr_targetAbsP names lvls holes (CL_Expr_const n us) = CL_Expr_targetAbsConst names lvls holes n us /\
  CL_Expr_targetAbsP names lvls holes (CL_Expr_app a b) =
    CL_Expr_mkApp (CL_Expr_targetAbsP names lvls holes a) (CL_Expr_targetAbsP names lvls holes b) /\
  CL_Expr_targetAbsP names lvls holes (CL_Expr_lam ty body) =
    CL_Expr_mkLam (CL_Expr_targetAbsP names lvls holes ty) (CL_Expr_targetAbsP names lvls holes body) /\
  CL_Expr_targetAbsP names lvls holes (CL_Expr_forallE ty body) =
    CL_Expr_mkForallE (CL_Expr_targetAbsP names lvls holes ty) (CL_Expr_targetAbsP names lvls holes body) /\
  CL_Expr_targetAbsP names lvls holes (CL_Expr_letE ty vall body) =
    CL_Expr_mkLetE (CL_Expr_targetAbsP names lvls holes ty) (CL_Expr_targetAbsP names lvls holes vall)
      (CL_Expr_targetAbsP names lvls holes body) /\
  CL_Expr_targetAbsP names lvls holes (CL_Expr_proj sn i sub) =
    CL_Expr_mkProj sn i (CL_Expr_targetAbsP names lvls holes sub)
End

(* Lean: ConLeche.Expr.targetAbsC  ConLeche/Cached/ExprOpsC.lean:1094-1096 *)
Definition CL_Expr_targetAbsC_def:
  CL_Expr_targetAbsC names lvls holes e = CL_Expr_targetAbsP names lvls holes e
End
