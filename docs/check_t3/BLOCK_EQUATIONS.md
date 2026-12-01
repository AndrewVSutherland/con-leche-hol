# The 69 members of the checker's mutual block: Lean source and the derived HOL4 equation

## ConLeche.Cached.reduceNatI  (ConLeche/Cached/CoreC.lean:446-500)

Lean:
```lean
/-- Twin of `reduceNat`. -/
def reduceNatI (eager : Bool) (lv : Nat) (depth : Nat) (e : Expr) :
    CheckCM (Option Expr) := do
  match e with
  | .app f₁ b =>
    match f₁ with
    | .const c us =>
      match us with
      | _ :: _ => pure none
      | [] => do
        let cn ← pure c
        if cn = natSuccName ∧ fe.natLit then do
          let w ← whnfI eager lv depth b
          match ← pure (rawNatLitC? w) with
          | some n => do
            let maxNatSize ← maxNatSizeM
            if natSizeBytes (n + 1) > maxNatSize then throw natNumeralTooBig
            let r ← pure (Expr.lit (.natVal (n + 1)))
            pure (some r)
          | none => pure none
        else pure none
    | .app f₂ a =>
      match f₂ with
      | .const c us =>
        match us with
        | _ :: _ => pure none
        | [] => do
          -- the operation found once (`NatBinOp.ofName?`)
          match NatBinOp.ofName? c with
          | some op => do
            -- first argument first; the second only behind a literal
            -- (official `reduce_bin_nat_op`; the spec's D15 note)
            let w₁ ← whnfI eager lv depth a
            match ← pure (rawNatLitC? w₁) with
            | some n₁ => do
              let w₂ ← whnfI eager lv depth b
              match ← pure (rawNatLitC? w₂) with
              | some n₂ => do
                -- the maximum `Nat` size (official `reduce_pow`,
                -- `reduce_shiftLeft`, `reduce_bin_nat_op`): refused
                -- before computing, or by the computed result's size
                let maxNatSize ← maxNatSizeM
                match natOpRefusal maxNatSize op n₁ n₂ with
                | some err => throw err
                | none =>
                  let x ← pure (op.result n₁ n₂)
                  if natResultRefused maxNatSize op x then throw natNumeralTooBig
                  pure (some x)
              | none => pure none
            | none => pure none
          | none => pure none
      | _ => pure none
    | _ => pure none
  | _ => pure none
termination_by (lv, 1, 0, 0)
```
HOL4 (theorem `CL_Cached_reduceNatI_def`, derived):
```
  CL_Cached_reduceNatI mode (fe:CL_FEnv) eager lv depth e =
    (case e of
       CL_Expr_app f1 b =>
           (case f1 of
              CL_Expr_const c us =>
                  (case us of
                     _ :: _ => CL_StateT_pure NONE
                   | [] =>
                         CL_StateT_bind (CL_StateT_pure c) (\cn.
                         if cn = CL_natSuccName /\ fe.natLit then
                           CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth b) (\w.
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
                            _ :: _ => CL_StateT_pure NONE
                          | [] =>
                                (case CL_Cached_NatBinOp_ofNameQ c of
                                   SOME opp =>
                                       CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth a) (\w1.
                                       CL_StateT_bind (CL_StateT_pure (CL_Cached_rawNatLitCQ w1)) (\r.
                                       case r of
                                         SOME n1 =>
                                             CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth b) (\w2.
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
                   | _ => CL_StateT_pure NONE)
            | _ => CL_StateT_pure NONE)
     | _ => CL_StateT_pure NONE)
```

## ConLeche.Cached.iotaCertsFullIAux  (ConLeche/Cached/CoreC.lean:502-526)

Lean:
```lean
/-- Twin of `iotaCertsFull` (task #342 L10, ι's case 3), in bulk form:
the consumed arguments are kept in an accumulator and substituted into
each binder's *domain* (small) instead of instantiating the whole
residual telescope per argument; a raw `bvar` body substitutes the
accumulator and re-enters.  Every slot is certified, its argument
inferred at the FULL grade. -/
def iotaCertsFullIAux (eager : Bool) (lv : Nat) (depth : Nat) :
    Expr → List Expr → List Expr → CheckCM Bool
  | _, _, [] => pure true
  | ty, acc, arg :: rest => do
    match ty with
    | .forallE dom body => do
        let dom' ← instListM dom acc
        let ta ← inferI eager lv false depth arg
        if ← defeqI eager lv depth ta dom' then
          iotaCertsFullIAux eager lv depth body (arg :: acc) rest
        else pure false
    | .bvar _ =>
      match acc with
      | [] => pure false
      | _ :: _ => do
        let ty' ← instListM ty acc
        iotaCertsFullIAux eager lv depth ty' [] (arg :: rest)
    | _ => pure false
termination_by _ acc args => (lv, 2, 2 * args.length + acc.length, 0)
```
HOL4 (theorem `CL_Cached_iotaCertsFullIAux_def`, derived):
```
  CL_Cached_iotaCertsFullIAux mode (fe:CL_FEnv) eager lv depth x x1 x2 =
    (case (x, x1, x2) of
       (_, _, []) => CL_StateT_pure T
     | (ty, acc, arg :: rest) =>
           (case ty of
              CL_Expr_forallE dom body =>
                  CL_StateT_bind (CL_Cached_instListM dom acc 0) (\dom'.
                  CL_StateT_bind (CL_Cached_inferI mode fe eager lv F depth arg) (\ta.
                  CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth ta dom') (\r.
                  if r then
                    CL_Cached_iotaCertsFullIAux mode fe eager lv depth body (arg :: acc) rest
                  else
                    CL_StateT_pure F)))
            | CL_Expr_bvar _ =>
                  (case acc of
                     [] => CL_StateT_pure F
                   | _ :: _ =>
                         CL_StateT_bind (CL_Cached_instListM ty acc 0) (\ty'.
                         CL_Cached_iotaCertsFullIAux mode fe eager lv depth ty' [] (arg :: rest)))
            | _ => CL_StateT_pure F))
```

## ConLeche.Cached.iotaCertsFullI  (ConLeche/Cached/CoreC.lean:528-532)

Lean:
```lean
/-- Twin of `iotaCertsFull`, at the empty accumulator. -/
def iotaCertsFullI (eager : Bool) (lv : Nat) (depth : Nat)
    (ty : Expr) (args : List Expr) : CheckCM Bool :=
  iotaCertsFullIAux eager lv depth ty [] args
termination_by (lv, 3, 0, 0)
```
HOL4 (theorem `CL_Cached_iotaCertsFullI_def`, derived):
```
  CL_Cached_iotaCertsFullI mode (fe:CL_FEnv) eager lv depth ty args =
    CL_Cached_iotaCertsFullIAux mode fe eager lv depth ty [] args
```

## ConLeche.Cached.defEqListI  (ConLeche/Cached/CoreC.lean:534-543)

Lean:
```lean
/-- Twin of `defEqList`. -/
def defEqListI (eager : Bool) (lv : Nat) (depth : Nat) :
    List Expr → List Expr → CheckCM Bool
  | [], [] => pure true
  | a :: as, b :: bs => do
    if ← defeqI eager lv depth a b then
      defEqListI eager lv depth as bs
    else pure false
  | _, _ => pure false
termination_by as _ => (lv, 4, as.length, 0)
```
HOL4 (theorem `CL_Cached_defEqListI_def`, derived):
```
  CL_Cached_defEqListI mode (fe:CL_FEnv) eager lv depth x x1 =
    (case (x, x1) of
       ([], []) => CL_StateT_pure T
     | (a :: ass, b :: bs) =>
           CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth a b) (\r.
           if r then CL_Cached_defEqListI mode fe eager lv depth ass bs else CL_StateT_pure F)
     | (_, _) => CL_StateT_pure F)
```

## ConLeche.Cached.iotaIndexOkI  (ConLeche/Cached/CoreC.lean:545-556)

Lean:
```lean
/-- Twin of `iotaIndexOk` (the canonical-index comparison, only where
the recursor has indices). -/
def iotaIndexOkI (eager : Bool) (lv : Nat) (depth : Nat) (mI rP cnP : Nat)
    (tyCtor : Expr) (margs idx : List Expr) : CheckCM Bool :=
  if mI = rP then pure true
  else do
    match ← piResidualM tyCtor margs with
    | some residual => do
      let resArgs ← pure (Expr.getAppArgsC residual)
      defEqListI eager lv depth (resArgs.drop cnP) idx
    | none => pure false
termination_by (lv, 5, 0, 0)
```
HOL4 (theorem `CL_Cached_iotaIndexOkI_def`, derived):
```
  CL_Cached_iotaIndexOkI mode (fe:CL_FEnv) eager lv depth mI rP cnP tyCtor margs idx =
    (if mI = rP then
       CL_StateT_pure T
     else
       CL_StateT_bind (CL_Cached_piResidualM tyCtor margs) (\r.
       case r of
         SOME residual =>
             CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC residual)) (\resArgs.
             CL_Cached_defEqListI mode fe eager lv depth (DROP cnP resArgs) idx)
       | NONE => CL_StateT_pure F))
```

## ConLeche.Cached.defeqSpineI  (ConLeche/Cached/CoreC.lean:558-575)

Lean:
```lean
/-- Twin of `defeqSpine`. -/
def defeqSpineI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  match Expr.getAppFn a with
  | .const n us =>
    match Expr.getAppFn b with
    | .const n' us' => do
      let aargs ← pure (Expr.getAppArgsC a)
      let bargs ← pure (Expr.getAppArgsC b)
      if n = n' ∧ aargs.length = bargs.length then
        match ← isEquivListLM us us' with
        -- last to first, as the spec (official `is_def_eq_args`)
        | some true => defEqListI eager lv depth aargs.reverse bargs.reverse
        | _ => pure false
      else pure false
    | _ => pure false
  | _ => pure false
termination_by (lv, 6, 0, 0)
```
HOL4 (theorem `CL_Cached_defeqSpineI_def`, derived):
```
  CL_Cached_defeqSpineI mode (fe:CL_FEnv) eager lv depth a b =
    (case CL_Expr_getAppFn a of
       CL_Expr_const n us =>
           (case CL_Expr_getAppFn b of
              CL_Expr_const n' us' =>
                  CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC a)) (\aargs.
                  CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC b)) (\bargs.
                  if n = n' /\ LENGTH aargs = LENGTH bargs then
                    CL_StateT_bind (CL_Cached_isEquivListLM us us') (\r.
                    case r of
                      SOME T => CL_Cached_defEqListI mode fe eager lv depth (REVERSE aargs) (REVERSE bargs)
                    | _ => CL_StateT_pure F)
                  else
                    CL_StateT_pure F))
            | _ => CL_StateT_pure F)
     | _ => CL_StateT_pure F)
```

## ConLeche.Cached.proofIrrelI  (ConLeche/Cached/CoreC.lean:577-597)

Lean:
```lean
/-- Twin of `proofIrrel`. -/
def proofIrrelI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  let ta ← inferI eager lv true depth a
  let tta ← inferI eager lv true depth ta
  let wtta ← whnfI eager lv depth tta
  match wtta with
  | .sort uT => do
    let z ← pure .zero
    let okA ← liftFueled "level comparison" (← isEquivLM uT z)
    let tb ← inferI eager lv true depth b
    let ttb ← inferI eager lv true depth tb
    let wttb ← whnfI eager lv depth ttb
    match wttb with
    | .sort vT => do
      let z ← pure .zero
      let okB ← liftFueled "level comparison" (← isEquivLM vT z)
      pure (okA && okB)
    | _ => pure false
  | _ => pure false
termination_by (lv, 7, 0, 0)
```
HOL4 (theorem `CL_Cached_proofIrrelI_def`, derived):
```
  CL_Cached_proofIrrelI mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth a) (\ta.
    CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth ta) (\tta.
    CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tta) (\wtta.
    case wtta of
      CL_Expr_sort uT =>
          CL_StateT_bind (CL_StateT_pure CL_Level_zero) (\z.
          CL_StateT_bind (CL_Cached_isEquivLM uT z) (\r.
          CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r) (\okA.
          CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth b) (\tb.
          CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth tb) (\ttb.
          CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth ttb) (\wttb.
          case wttb of
            CL_Expr_sort vT =>
                CL_StateT_bind (CL_StateT_pure CL_Level_zero) (\z1.
                CL_StateT_bind (CL_Cached_isEquivLM vT z1) (\r1.
                CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r1) (\okB.
                CL_StateT_pure (okA /\ okB))))
          | _ => CL_StateT_pure F))))))
    | _ => CL_StateT_pure F)))
```

## ConLeche.Cached.propIrrelI  (ConLeche/Cached/CoreC.lean:599-626)

Lean:
```lean
/-- Twin of `propIrrel` (task #168): the hoisted `Prop`-branch test
with both head-symbol arms.  Ungated since 2026-09-06 — the readers
run in both modes, so this body takes no `CheckMode` at all. -/
def propIrrelI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  if notProofFast fe.find? fe.findTable? a || notProofFast fe.find? fe.findTable? b then
    pure false
  else if isProofFast fe.find? fe.findTable? a && isProofFast fe.find? fe.findTable? b then
    pure true
  else
  let ta ← inferI eager lv true depth a
  let tta ← inferI eager lv true depth ta
  let wtta ← whnfI eager lv depth tta
  match wtta with
  | .sort uT => do
    let z ← pure .zero
    let okA ← liftFueled "level comparison" (← isEquivLM uT z)
    let tb ← inferI eager lv true depth b
    let ttb ← inferI eager lv true depth tb
    let wttb ← whnfI eager lv depth ttb
    match wttb with
    | .sort vT => do
      let z ← pure .zero
      let okB ← liftFueled "level comparison" (← isEquivLM vT z)
      pure (okA && okB)
    | _ => pure false
  | _ => pure false
termination_by (lv, 8, 0, 0)
```
HOL4 (theorem `CL_Cached_propIrrelI_def`, derived):
```
  CL_Cached_propIrrelI mode (fe:CL_FEnv) eager lv depth a b =
    (if CL_notProofFast (CL_FEnv_findQ fe) (CL_FEnv_findTableQ fe) a \/
        CL_notProofFast (CL_FEnv_findQ fe) (CL_FEnv_findTableQ fe) b then
       CL_StateT_pure F
     else if CL_isProofFast (CL_FEnv_findQ fe) (CL_FEnv_findTableQ fe) a /\
        CL_isProofFast (CL_FEnv_findQ fe) (CL_FEnv_findTableQ fe) b then
       CL_StateT_pure T
     else
       CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth a) (\ta.
       CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth ta) (\tta.
       CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tta) (\wtta.
       case wtta of
         CL_Expr_sort uT =>
             CL_StateT_bind (CL_StateT_pure CL_Level_zero) (\z.
             CL_StateT_bind (CL_Cached_isEquivLM uT z) (\r.
             CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r) (\okA.
             CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth b) (\tb.
             CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth tb) (\ttb.
             CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth ttb) (\wttb.
             case wttb of
               CL_Expr_sort vT =>
                   CL_StateT_bind (CL_StateT_pure CL_Level_zero) (\z1.
                   CL_StateT_bind (CL_Cached_isEquivLM vT z1) (\r1.
                   CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r1) (\okB.
                   CL_StateT_pure (okA /\ okB))))
             | _ => CL_StateT_pure F))))))
       | _ => CL_StateT_pure F))))
```

## ConLeche.Cached.structEtaCertWithI  (ConLeche/Cached/CoreC.lean:628-666)

Lean:
```lean
/-- Twin of `structEtaCertWith`. -/
def structEtaCertWithI (eager : Bool) (lv : Nat) (depth : Nat)
    (a b wtb : Expr) : CheckCM Bool := do
  match Expr.getAppFn a with
  | .const c us => do
    let cn ← pure c
    match fe.find? cn with
    | some (.ctorInfo cvc cnP cnF _) => do
      let aargs ← pure (Expr.getAppArgsC a)
      if aargs.length = cnP + cnF then
        match Expr.getAppFn wtb with
        | .const T us' => do
          let Tn ← pure T
          match fe.find? Tn with
          | some (.indInfo cvT caps) => do
            match fe.findTable? Tn with
            | some tbl => do
              let targs ← pure (Expr.getAppArgsC wtb)
              if caps.eta = true ∧ tbl.ctor = cn ∧
                  targs.length = tbl.numParams ∧
                  us'.length = cvT.levelParams.length ∧
                  cvc.levelParams = cvT.levelParams then do
                if ← liftFueled "level comparison"
                    (← isEquivListLM us us') then do
                  -- no type-application certificate (task #342 L11b)
                  if ← defEqListI eager lv depth
                      (aargs.take tbl.numParams) targs then do
                    let projs ← projNodesI T b (List.range tbl.numFields)
                    defEqListI eager lv depth (aargs.drop tbl.numParams) projs
                  else pure false
                else pure false
              else pure false
            | none => pure false
          | _ => pure false
        | _ => pure false
      else pure false
    | _ => pure false
  | _ => pure false
termination_by (lv, 9, 0, 0)
```
HOL4 (theorem `CL_Cached_structEtaCertWithI_def`, derived):
```
  CL_Cached_structEtaCertWithI mode (fe:CL_FEnv) eager lv depth a b wtb =
    (case CL_Expr_getAppFn a of
       CL_Expr_const c us =>
           CL_StateT_bind (CL_StateT_pure c) (\cn.
           case CL_FEnv_findQ fe cn of
             SOME (CL_ConstantInfo_ctorInfo cvc cnP cnF _) =>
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
                                          CL_StateT_bind (CL_Cached_defEqListI mode fe eager lv depth
                                               (TAKE tbl.numParams aargs)
                                               targs) (\r2.
                                          if r2 then
                                            CL_StateT_bind (CL_Cached_projNodesI TT b (COUNT_LIST tbl.numFields)) (\projs.
                                            CL_Cached_defEqListI mode fe eager lv depth
                                              (DROP tbl.numParams aargs)
                                              projs)
                                          else
                                            CL_StateT_pure F)
                                        else
                                          CL_StateT_pure F))
                                      else
                                        CL_StateT_pure F)
                                | NONE => CL_StateT_pure F)
                         | _ => CL_StateT_pure F)
                   | _ => CL_StateT_pure F
                 else
                   CL_StateT_pure F)
           | _ => CL_StateT_pure F)
     | _ => CL_StateT_pure F)
```

## ConLeche.Cached.structEtaFullI  (ConLeche/Cached/CoreC.lean:668-678)

Lean:
```lean
/-- Twin of `structEtaFull`. -/
def structEtaFullI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  -- the constructor-shape gate first (D13), as in the spec
  let sh ← pure (etaCtorShapeC fe a)
  if sh then
    let tb ← inferI eager lv true depth b
    let wtb ← whnfI eager lv depth tb
    structEtaCertWithI eager lv depth a b wtb
  else pure false
termination_by (lv, 10, 0, 0)
```
HOL4 (theorem `CL_Cached_structEtaFullI_def`, derived):
```
  CL_Cached_structEtaFullI mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_StateT_pure (CL_Cached_etaCtorShapeC fe a)) (\sh.
    if sh then
      CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth b) (\tb.
      CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tb) (\wtb.
      CL_Cached_structEtaCertWithI mode fe eager lv depth a b wtb))
    else
      CL_StateT_pure F)
```

## ConLeche.Cached.structEtaExpandI  (ConLeche/Cached/CoreC.lean:680-689)

Lean:
```lean
/-- Twin of `structEtaExpand`. -/
def structEtaExpandI (eager : Bool) (lv : Nat) :
    Nat → Nat → Expr → Expr → Expr → CheckCM Bool
  | 0, depth, a, b, _ => structEtaFullI eager lv depth a b
  | k + 1, depth, a, b, .forallE dom body => do
    let fv ← pure (Expr.fvar depth dom)
    let body' ← inst1M body fv
    structEtaExpandI eager lv k (depth + 1) (.app a fv) (.app b fv) body'
  | _ + 1, _, _, _, _ => pure false
termination_by k _ _ _ _ => (lv, 11, k, 0)
```
HOL4 (theorem `CL_Cached_structEtaExpandI_def`, derived):
```
  CL_Cached_structEtaExpandI mode (fe:CL_FEnv) eager lv x x1 x2 x3 x4 =
    (case (x, x1, x2, x3, x4) of
       (0, depth, a, b, _) => CL_Cached_structEtaFullI mode fe eager lv depth a b
     | (SUC k, depth, a, b, CL_Expr_forallE dom body) =>
           CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth dom)) (\fv.
           CL_StateT_bind (CL_Cached_inst1M body fv 0) (\body'.
           CL_Cached_structEtaExpandI mode fe eager lv k (depth + 1) (CL_Expr_app a fv) (CL_Expr_app b fv)
             body'))
     | (SUC _, _, _, _, _) => CL_StateT_pure F)
```

## ConLeche.Cached.structEtaCertI  (ConLeche/Cached/CoreC.lean:691-704)

Lean:
```lean
/-- Twin of `structEtaCert`. -/
def structEtaCertI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  let sh ← pure (etaCtorShapeC fe a)
  if sh then structEtaFullI eager lv depth a b else
  match etaCtorPartialC fe a with
  | some k =>
    if !b.ioNeutral then pure false else
    let ta ← inferI eager lv true depth a
    let tb ← inferI eager lv true depth b
    if ← defeqI eager lv depth tb ta then structEtaExpandI eager lv k depth a b ta
    else pure false
  | none => pure false
termination_by (lv, 12, 0, 0)
```
HOL4 (theorem `CL_Cached_structEtaCertI_def`, derived):
```
  CL_Cached_structEtaCertI mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_StateT_pure (CL_Cached_etaCtorShapeC fe a)) (\sh.
    if sh then
      CL_Cached_structEtaFullI mode fe eager lv depth a b
    else
      case CL_Cached_etaCtorPartialC fe a of
        SOME k =>
            (if ~CL_Expr_ioNeutral b then
               CL_StateT_pure F
             else
               CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth a) (\ta.
               CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth b) (\tb.
               CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth tb ta) (\r.
               if r then CL_Cached_structEtaExpandI mode fe eager lv k depth a b ta else CL_StateT_pure F))))
      | NONE => CL_StateT_pure F)
```

## ConLeche.Cached.isPropTypeI  (ConLeche/Cached/CoreC.lean:706-715)

Lean:
```lean
/-- Twin of `isPropType`. -/
def isPropTypeI (eager : Bool) (lv : Nat) (depth : Nat) (T : Expr) : CheckCM Bool := do
  let tt ← inferI eager lv true depth T
  let w ← whnfI eager lv depth tt
  match w with
  | .sort u => do
    let z ← pure .zero
    liftFueled "level comparison" (← isEquivLM u z)
  | _ => pure false
termination_by (lv, 13, 0, 0)
```
HOL4 (theorem `CL_Cached_isPropTypeI_def`, derived):
```
  CL_Cached_isPropTypeI mode (fe:CL_FEnv) eager lv depth TT =
    CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth TT) (\tt.
    CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tt) (\w.
    case w of
      CL_Expr_sort u =>
          CL_StateT_bind (CL_StateT_pure CL_Level_zero) (\z.
          CL_StateT_bind (CL_Cached_isEquivLM u z) (\r. CL_liftFueled (CL_Str "level comparison") r))
    | _ => CL_StateT_pure F))
```

## ConLeche.Cached.unitLikeFieldsI  (ConLeche/Cached/CoreC.lean:717-731)

Lean:
```lean
/-- Twin of `unitLikeFields`, the field test `unitLikeLoopI` at the
loop's remaining fuel `ulf`. -/
def unitLikeFieldsI (eager : Bool) (lv : Nat) (ulf : Nat) :
    Nat → Nat → Expr → CheckCM Bool
  | 0, _, _ => pure true
  | n + 1, depth, .forallE dom body => do
    if ← isPropTypeI eager lv depth dom then do
      let body' ← inst1M body (.fvar depth dom)
      unitLikeFieldsI eager lv ulf n (depth + 1) body'
    else if ← unitLikeLoopI eager lv ulf depth dom then do
      let body' ← inst1M body (.fvar depth dom)
      unitLikeFieldsI eager lv ulf n (depth + 1) body'
    else pure false
  | _ + 1, _, _ => pure false
termination_by n _ _ => (lv, 16, 2 * ulf, n + 1)
```
HOL4 (theorem `CL_Cached_unitLikeFieldsI_def`, derived):
```
  CL_Cached_unitLikeFieldsI mode (fe:CL_FEnv) eager lv ulf x x1 x2 =
    (case (x, x1, x2) of
       (0, _, _) => CL_StateT_pure T
     | (SUC n, depth, CL_Expr_forallE dom body) =>
           CL_StateT_bind (CL_Cached_isPropTypeI mode fe eager lv depth dom) (\r.
           if r then
             CL_StateT_bind (CL_Cached_inst1M body (CL_Expr_fvar depth dom) 0) (\body'.
             CL_Cached_unitLikeFieldsI mode fe eager lv ulf n (depth + 1) body')
           else
             CL_StateT_bind (CL_Cached_unitLikeLoopI mode fe eager lv ulf depth dom) (\r1.
             if r1 then
               CL_StateT_bind (CL_Cached_inst1M body (CL_Expr_fvar depth dom) 0) (\body'.
               CL_Cached_unitLikeFieldsI mode fe eager lv ulf n (depth + 1) body')
             else
               CL_StateT_pure F))
     | (SUC _, _, _) => CL_StateT_pure F)
```

## ConLeche.Cached.unitLikeStructI  (ConLeche/Cached/CoreC.lean:733-739)

Lean:
```lean
/-- Twin of `unitLikeStruct`. -/
def unitLikeStructI (eager : Bool) (lv : Nat) (ulf : Nat)
    (depth : Nat) (w : Expr) : CheckCM Bool :=
  match unitLikeShapeF fe w with
  | some (tele, n) => unitLikeFieldsI eager lv ulf n depth tele
  | none => pure false
termination_by (lv, 16, 2 * ulf + 1, 0)
```
HOL4 (theorem `CL_Cached_unitLikeStructI_def`, derived):
```
  CL_Cached_unitLikeStructI mode (fe:CL_FEnv) eager lv ulf depth w =
    (case CL_Cached_unitLikeShapeF fe w of
       SOME (tele, n) => CL_Cached_unitLikeFieldsI mode fe eager lv ulf n depth tele
     | NONE => CL_StateT_pure F)
```

## ConLeche.Cached.unitLikeLoopI  (ConLeche/Cached/CoreC.lean:741-751)

Lean:
```lean
/-- Twin of `unitLikeLoop`. -/
def unitLikeLoopI (eager : Bool) (lv : Nat) : Nat → Nat → Expr → CheckCM Bool
  | 0, _, _ => pure false
  | fuel + 1, depth, T => do
    let w ← whnfI eager lv depth T
    match w with
    | .forallE dom body => do
      let body' ← inst1M body (.fvar depth dom)
      unitLikeLoopI eager lv fuel (depth + 1) body'
    | _ => unitLikeStructI eager lv fuel depth w
termination_by f _ _ => (lv, 16, 2 * f, 0)
```
HOL4 (theorem `CL_Cached_unitLikeLoopI_def`, derived):
```
  CL_Cached_unitLikeLoopI mode (fe:CL_FEnv) eager lv x x1 x2 =
    (case (x, x1, x2) of
       (0, _, _) => CL_StateT_pure F
     | (SUC fuel, depth, TT) =>
           CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth TT) (\w.
           case w of
             CL_Expr_forallE dom body =>
                 CL_StateT_bind (CL_Cached_inst1M body (CL_Expr_fvar depth dom) 0) (\body'.
                 CL_Cached_unitLikeLoopI mode fe eager lv fuel (depth + 1) body')
           | _ => CL_Cached_unitLikeStructI mode fe eager lv fuel depth w))
```

## ConLeche.Cached.structUnitCertI  (ConLeche/Cached/CoreC.lean:753-765)

Lean:
```lean
/-- Twin of `structUnitCert`. -/
def structUnitCertI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  let ta ← inferI eager lv true depth a
  let wta ← whnfI eager lv depth ta
  if wta.isForallE && !a.ioNeutral then pure false else
  if ← unitLikeLoopI eager lv unitLikeFuel depth wta then
    let tb ← inferI eager lv true depth b
    let wtb ← whnfI eager lv depth tb
    if wtb.isForallE && !b.ioNeutral then pure false else
    defeqI eager lv depth wta wtb
  else pure false
termination_by (lv, 17, 0, 0)
```
HOL4 (theorem `CL_Cached_structUnitCertI_def`, derived):
```
  CL_Cached_structUnitCertI mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth a) (\ta.
    CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth ta) (\wta.
    if CL_Expr_isForallE wta /\ ~CL_Expr_ioNeutral a then
      CL_StateT_pure F
    else
      CL_StateT_bind (CL_Cached_unitLikeLoopI mode fe eager lv CL_unitLikeFuel depth wta) (\r.
      if r then
        CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth b) (\tb.
        CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tb) (\wtb.
        if CL_Expr_isForallE wtb /\ ~CL_Expr_ioNeutral b then
          CL_StateT_pure F
        else
          CL_Cached_defeqI mode fe eager lv depth wta wtb))
      else
        CL_StateT_pure F)))
```

## ConLeche.Cached.etaCertI  (ConLeche/Cached/CoreC.lean:767-791)

Lean:
```lean
/-- Twin of `etaCert` (the λ's pieces come pre-destructured, as in the
spec). -/
def etaCertI (eager : Bool) (lv : Nat) (depth : Nat)
    (ty₁ body₁ : Expr) (b : Expr) :
    CheckCM Bool := do
  if !b.ioNeutral then pure false else
  let tb ← inferI eager lv true depth b
  let wtb ← whnfI eager lv depth tb
  match wtb with
  | .forallE ty₂ cod₂ => do
    if ← defeqI eager lv depth ty₂ ty₁ then do
      let fv ← pure (Expr.fvar depth ty₁)
      let b₁ ← inst1M body₁ fv
      let ba ← pure (Expr.app b fv)
      unless ← defeqI eager lv (depth + 1) b₁ ba do return false
      -- the η check (task #342, T2; see `etaCert`): the λ body's
      -- full-grade type is the ∀'s codomain at the variable
      if mode.verifiedChecks then do
        let t₁ ← inferI eager lv false (depth + 1) b₁
        let t₂ ← inst1M cod₂ fv
        unless ← defeqI eager lv (depth + 1) t₁ t₂ do return false
      pure true
    else pure false
  | _ => pure false
termination_by (lv, 18, 0, 0)
```
HOL4 (theorem `CL_Cached_etaCertI_def`, derived):
```
  CL_Cached_etaCertI mode (fe:CL_FEnv) eager lv depth ty1 body1 b =
    (if ~CL_Expr_ioNeutral b then
       CL_StateT_pure F
     else
       CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth b) (\tb.
       CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tb) (\wtb.
       case wtb of
         CL_Expr_forallE ty2 cod2 =>
             CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth ty2 ty1) (\r.
             if r then
               CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth ty1)) (\fv.
               CL_StateT_bind (CL_Cached_inst1M body1 fv 0) (\b1.
               CL_StateT_bind (CL_StateT_pure (CL_Expr_app b fv)) (\ba.
               CL_StateT_bind (CL_Cached_defeqI mode fe eager lv (depth + 1) b1 ba) (\r1.
               if r1 then
                 let xdo_jp = (\xr. CL_StateT_pure T) in
                 if CL_CheckMode_verifiedChecks mode then
                   CL_StateT_bind (CL_Cached_inferI mode fe eager lv F (depth + 1) b1) (\t1.
                   CL_StateT_bind (CL_Cached_inst1M cod2 fv 0) (\t2.
                   CL_StateT_bind (CL_Cached_defeqI mode fe eager lv (depth + 1) t1 t2) (\r2.
                   if r2 then xdo_jp () else CL_StateT_pure F)))
                 else
                   xdo_jp ()
               else
                 CL_StateT_pure F))))
             else
               CL_StateT_pure F)
       | _ => CL_StateT_pure F)))
```

## ConLeche.Cached.stuckIrrelI  (ConLeche/Cached/CoreC.lean:793-800)

Lean:
```lean
/-- Twin of `stuckIrrel`. -/
def stuckIrrelI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM Bool := do
  if ← structEtaCertI eager lv depth a b then pure true
  else if ← structEtaCertI eager lv depth b a then pure true
  else if ← structUnitCertI eager lv depth a b then pure true
  else proofIrrelI eager lv depth a b
termination_by (lv, 19, 0, 0)
```
HOL4 (theorem `CL_Cached_stuckIrrelI_def`, derived):
```
  CL_Cached_stuckIrrelI mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_Cached_structEtaCertI mode fe eager lv depth a b) (\r.
    if r then
      CL_StateT_pure T
    else
      CL_StateT_bind (CL_Cached_structEtaCertI mode fe eager lv depth b a) (\r1.
      if r1 then
        CL_StateT_pure T
      else
        CL_StateT_bind (CL_Cached_structUnitCertI mode fe eager lv depth a b) (\r2.
        if r2 then CL_StateT_pure T else CL_Cached_proofIrrelI mode fe eager lv depth a b)))
```

## ConLeche.Cached.formerSortLoopI  (ConLeche/Cached/CoreC.lean:802-816)

Lean:
```lean
/-- Twin of `formerSortLoop`, through the shared instantiation. -/
def formerSortLoopI (eager : Bool) (lv : Nat) : Nat → Nat → Expr → CheckCM (Option Level)
  | d, 0, e => do
    let w ← whnfI eager lv d e
    match w with
    | .sort s => pure (some s)
    | _ => pure none
  | d, n + 1, e => do
    let w ← whnfI eager lv d e
    match w with
    | .forallE dom b => do
      let b' ← inst1M b (.fvar d dom)
      formerSortLoopI eager lv (d + 1) n b'
    | _ => pure none
termination_by _ n _ => (lv, 20, n, 0)
```
HOL4 (theorem `CL_Cached_formerSortLoopI_def`, derived):
```
  CL_Cached_formerSortLoopI mode (fe:CL_FEnv) eager lv x x1 x2 =
    (case (x, x1, x2) of
       (d, 0, e) =>
           CL_StateT_bind (CL_Cached_whnfI mode fe eager lv d e) (\w.
           case w of CL_Expr_sort s => CL_StateT_pure (SOME s) | _ => CL_StateT_pure NONE)
     | (d, SUC n, e) =>
           CL_StateT_bind (CL_Cached_whnfI mode fe eager lv d e) (\w.
           case w of
             CL_Expr_forallE dom b =>
                 CL_StateT_bind (CL_Cached_inst1M b (CL_Expr_fvar d dom) 0) (\b'.
                 CL_Cached_formerSortLoopI mode fe eager lv (d + 1) n b')
           | _ => CL_StateT_pure NONE))
```

## ConLeche.Cached.formerNeverZeroI  (ConLeche/Cached/CoreC.lean:818-829)

Lean:
```lean
/-- Twin of `formerNeverZeroAt`. -/
def formerNeverZeroI (eager : Bool) (lv : Nat) (cvT : ConstantVal) (caps : IndCaps)
    (us : List Level) : CheckCM Bool :=
  match formerResSort cvT.type with
  | some _ => pure (formerNeverZero cvT us)
  | none => do
    let ty ← instLevelParamsM cvT.levelParams us cvT.type
    let o ← formerSortLoopI eager lv 0 (caps.nparams + caps.nIdx) ty
    match o with
    | some s => pure (Level.zeronessOf s).isNever
    | none => pure false
termination_by (lv, 21, 0, 0)
```
HOL4 (theorem `CL_Cached_formerNeverZeroI_def`, derived):
```
  CL_Cached_formerNeverZeroI mode (fe:CL_FEnv) eager lv (cvT:CL_ConstantVal) (caps:CL_IndCaps) us =
    (case CL_formerResSort cvT.type of
       SOME _ => CL_StateT_pure (CL_formerNeverZero cvT us)
     | NONE =>
           CL_StateT_bind (CL_Cached_instLevelParamsM cvT.levelParams us cvT.type) (\ty.
           CL_StateT_bind (CL_Cached_formerSortLoopI mode fe eager lv 0 (caps.nparams + caps.nIdx) ty) (\oo.
           case oo of
             SOME s => CL_StateT_pure (CL_PropWhen_isNever (CL_Level_zeronessOf s))
           | NONE => CL_StateT_pure F)))
```

## ConLeche.Cached.familyNeverZeroI  (ConLeche/Cached/CoreC.lean:831-835)

Lean:
```lean
/-- Twin of `familyNeverZeroAt`. -/
def familyNeverZeroI (eager : Bool) (lv : Nat) (cvT : ConstantVal) (caps : IndCaps)
    (us : List Level) : CheckCM Bool :=
  if caps.neverZero then pure true else formerNeverZeroI eager lv cvT caps us
termination_by (lv, 21, 1, 0)
```
HOL4 (theorem `CL_Cached_familyNeverZeroI_def`, derived):
```
  CL_Cached_familyNeverZeroI mode (fe:CL_FEnv) eager lv (cvT:CL_ConstantVal) (caps:CL_IndCaps) us =
    (if caps.neverZero then CL_StateT_pure T else CL_Cached_formerNeverZeroI mode fe eager lv cvT caps us)
```

## ConLeche.Cached.iotaCase3I  (ConLeche/Cached/CoreC.lean:837-848)

Lean:
```lean
/-- Twin of `iotaCase3At`. -/
def iotaCase3I (eager : Bool) (lv : Nat) (find? : Name → Option ConstantInfo) (isK : Bool)
    (induct : Name) (us : List Level) : CheckCM Bool :=
  if isK then pure false else
  match ctorFamily find? induct with
  | some (cvT, caps) =>
    if cvT.levelParams.length == us.length then do
      let nz ← formerNeverZeroI eager lv cvT caps us
      pure !nz
    else pure true
  | none => pure true
termination_by (lv, 22, 0, 0)
```
HOL4 (theorem `CL_Cached_iotaCase3I_def`, derived):
```
  CL_Cached_iotaCase3I mode (fe:CL_FEnv) eager lv findQ isK induct us =
    (if isK then
       CL_StateT_pure F
     else
       case CL_ctorFamily findQ induct of
         SOME ((cvT:CL_ConstantVal), (caps:CL_IndCaps)) =>
             (if LENGTH cvT.levelParams = LENGTH us then
                CL_StateT_bind (CL_Cached_formerNeverZeroI mode fe eager lv cvT caps us) (\nz.
                CL_StateT_pure (~nz))
              else
                CL_StateT_pure T)
       | NONE => CL_StateT_pure T)
```

## ConLeche.Cached.majorToCtorI  (ConLeche/Cached/CoreC.lean:850-953)

Lean:
```lean
/-- Twin of `majorToCtor`, answering with the result classified
(`MajorView`): the major's own classification where it is a constructor
application, the fabricated spine's where a rescue fires, and `.stuck
major` where none does. -/
def majorToCtorI (eager : Bool) (lv : Nat) (depth : Nat)
    (_recName : Name) (isK : Bool) (rules : List RecRule) (major : Expr) :
    CheckCM MajorView := do
  let v ← pure (ctorViewC fe major)
  if v.isCtor then pure v else
  match rules with
  | [rl] =>
    match fe.find? rl.ctor with
    | some (.ctorInfo cvj cnP _cnF T) =>
      match fe.find? T with
      | some (.indInfo cvT caps) =>
        if isK = true then do
          let tmaj₀ ← inferI eager lv true depth major
          let tmaj ← whnfI eager lv depth tmaj₀
          match Expr.getAppFn tmaj with
          | .const T' ust =>
            if (← pure (T' == T)) ∧ cvj.levelParams.length = ust.length then do
              let margs ← pure (Expr.getAppArgsC tmaj)
              if cnP ≤ margs.length then do
                let ctorI ← pure rl.ctor
                let h ← pure (Expr.const ctorI ust)
                let fab ← mkAppNM h (margs.take cnP)
                if ← pure (Expr.wscopedBC depth fab &&
                    Expr.looseBVarsBounded 0 fab &&
                    Expr.leafGuard fab major) then do
                  -- official `to_cnstr_when_K` fabrication type
                  -- check (arena bad/098_ruleKbad) — runs in both
                  -- modes; `proofIrrelI`, a certificate family
                  -- (official stops at the type check), is off at
                  -- `.trusted`
                  let tfab ← inferI eager lv true depth fab
                  if ← defeqI eager lv depth tmaj tfab then
                    if ← certAtI mode (proofIrrelI eager lv depth fab major) then
                      pure (ctorViewC fe fab)
                    else pure (.stuck major)
                  else pure (.stuck major)
                else pure (.stuck major)
              else pure (.stuck major)
            else pure (.stuck major)
          | _ => pure (.stuck major)
        else match etaRescueTable? (fe.findTable? T) rl.ctor cvj cvT caps with
        | some tbl => do
          let tmaj₀ ← inferI eager lv true depth major
          let tmaj ← whnfI eager lv depth tmaj₀
          match Expr.getAppFn tmaj with
          | .const T' ust => do
            let margs ← pure (Expr.getAppArgsC tmaj)
            let ustL ← pure ust
            -- instantiated non-Prop guard, as in the spec body
            -- `majorToCtor` (task #61); the counts are the table's
            if (← pure (T' == T)) ∧ margs.length = tbl.numParams ∧
                ust.length = cvT.levelParams.length then do
              if ← familyNeverZeroI eager lv cvT caps ustL then do
                let TI ← pure T
                let projs ← projNodesI TI major (List.range tbl.numFields)
                let ctorI ← pure tbl.ctor
                let h ← pure (Expr.const ctorI ust)
                let fab ← mkAppNM h (margs ++ projs)
                -- no certificate on the fabricated spine (task #342 L11b)
                if ← pure (Expr.wscopedBC depth fab &&
                    Expr.looseBVarsBounded 0 fab &&
                    Expr.leafGuard fab major) then
                  pure (ctorViewC fe fab)
                else pure (.stuck major)
              else pure (.stuck major)
            else pure (.stuck major)
          | _ => pure (.stuck major)
        | none =>
          if T = andName then do
            -- the `And`-only rescue, as in the spec body
            let tmaj₀ ← inferI eager lv true depth major
            let tmaj ← whnfI eager lv depth tmaj₀
            match Expr.getAppFn tmaj with
            | .const T' ust => do
              let margs ← pure (Expr.getAppArgsC tmaj)
              if (← pure (T' == T)) ∧ margs.length = cnP ∧
                  cvj.levelParams.length = ust.length ∧
                  fe.andRescueSlotsF rl.ctor cnP = true then do
                let TI ← pure T
                let projs ← projNodesI TI major [0, 1]
                let ctorI ← pure rl.ctor
                let h ← pure (Expr.const ctorI ust)
                let fab ← mkAppNM h (margs ++ projs)
                if ← pure (Expr.wscopedBC depth fab &&
                    Expr.looseBVarsBounded 0 fab &&
                    Expr.leafGuard fab major) then do
                  let tfab ← inferI eager lv true depth fab
                  if ← defeqI eager lv depth tmaj tfab then
                    if ← certAtI mode (proofIrrelI eager lv depth fab major) then
                      pure (ctorViewC fe fab)
                    else pure (.stuck major)
                  else pure (.stuck major)
                else pure (.stuck major)
              else pure (.stuck major)
            | _ => pure (.stuck major)
          else pure (.stuck major)
      | _ => pure (.stuck major)
    | _ => pure (.stuck major)
  | _ => pure (.stuck major)
termination_by (lv, 23, 0, 0)
```
HOL4 (theorem `CL_Cached_majorToCtorI_def`, derived):
```
  CL_Cached_majorToCtorI mode (fe:CL_FEnv) eager lv depth xrecName isK (rules:CL_RecRule list) major =
    CL_StateT_bind (CL_StateT_pure (CL_Cached_ctorViewC fe major)) (\v.
    if CL_Cached_MajorView_isCtor v then
      CL_StateT_pure v
    else
      case rules of
        [(rl:CL_RecRule)] =>
            (case CL_FEnv_findQ fe rl.ctor of
               SOME (CL_ConstantInfo_ctorInfo cvj cnP _ TT) =>
                   (case CL_FEnv_findQ fe TT of
                      SOME (CL_ConstantInfo_indInfo cvT caps) =>
                          (if isK then
                             CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth major) (\tmaj0.
                             CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tmaj0) (\tmaj.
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
                                         CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth fab) (\tfab.
                                         CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth tmaj tfab) (\r2.
                                         if r2 then
                                           CL_StateT_bind (CL_Cached_certAtI mode
                                                (CL_Cached_proofIrrelI mode fe eager lv depth fab major)) (\r3.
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
                             | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                           else
                             case CL_etaRescueTableQ (CL_FEnv_findTableQ fe TT) rl.ctor cvj cvT caps of
                               SOME (tbl:CL_ProjTable) =>
                                   CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth major) (\tmaj0.
                                   CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tmaj0) (\tmaj.
                                   case CL_Expr_getAppFn tmaj of
                                     CL_Expr_const T' ust =>
                                         CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC tmaj)) (\margs.
                                         CL_StateT_bind (CL_StateT_pure ust) (\ustL.
                                         CL_StateT_bind (CL_StateT_pure (T' = TT)) (\r.
                                         if r /\
                                            LENGTH margs = tbl.numParams /\
                                            LENGTH ust = LENGTH cvT.levelParams then
                                           CL_StateT_bind (CL_Cached_familyNeverZeroI mode fe eager lv cvT caps ustL) (\r1.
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
                                   | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                             | NONE =>
                                   (if TT = CL_andName then
                                      CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth major) (\tmaj0.
                                      CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tmaj0) (\tmaj.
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
                                                CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth fab) (\tfab.
                                                CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth tmaj tfab) (\r2.
                                                if r2 then
                                                  CL_StateT_bind (CL_Cached_certAtI mode
                                                       (CL_Cached_proofIrrelI mode fe eager lv depth fab
                                                          major)) (\r3.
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
                                      | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                                    else
                                      CL_StateT_pure (CL_Cached_MajorView_stuck major)))
                    | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major))
             | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major))
      | _ => CL_StateT_pure (CL_Cached_MajorView_stuck major))
```

## ConLeche.Cached.litMajorToCtorI  (ConLeche/Cached/CoreC.lean:955-965)

Lean:
```lean
/-- Twin of `litMajorToCtor`. -/
def litMajorToCtorI (eager : Bool) (lv : Nat) (depth : Nat) (e : Expr) :
    CheckCM Expr := do
  match e with
  | .lit (.strVal s) =>
    if fe.strLit then do
      let x ← pure (strLitToConstructor s)
      whnfI eager lv depth x
    else pure e
  | _ => litToCtorIfNatI fe e
termination_by (lv, 24, 0, 0)
```
HOL4 (theorem `CL_Cached_litMajorToCtorI_def`, derived):
```
  CL_Cached_litMajorToCtorI mode (fe:CL_FEnv) eager lv depth e =
    (case e of
       CL_Expr_lit (CL_Literal_strVal s) =>
           (if fe.strLit then
              CL_StateT_bind (CL_StateT_pure (CL_strLitToConstructor s)) (\x.
              CL_Cached_whnfI mode fe eager lv depth x)
            else
              CL_StateT_pure e)
     | _ => CL_Cached_litToCtorIfNatI fe e)
```

## ConLeche.Cached.projLitToCtorI  (ConLeche/Cached/CoreC.lean:967-977)

Lean:
```lean
/-- Twin of `projLitToCtor`. -/
def projLitToCtorI (eager : Bool) (lv : Nat) (depth : Nat) (e : Expr) :
    CheckCM Expr := do
  match e with
  | .lit (.strVal s) =>
    if fe.strLit then do
      let x ← pure (strLitToConstructor s)
      whnfI eager lv depth x
    else pure e
  | _ => pure e
termination_by (lv, 25, 0, 0)
```
HOL4 (theorem `CL_Cached_projLitToCtorI_def`, derived):
```
  CL_Cached_projLitToCtorI mode (fe:CL_FEnv) eager lv depth e =
    (case e of
       CL_Expr_lit (CL_Literal_strVal s) =>
           (if fe.strLit then
              CL_StateT_bind (CL_StateT_pure (CL_strLitToConstructor s)) (\x.
              CL_Cached_whnfI mode fe eager lv depth x)
            else
              CL_StateT_pure e)
     | _ => CL_StateT_pure e)
```

## ConLeche.Cached.prepareMajorI  (ConLeche/Cached/CoreC.lean:979-1000)

Lean:
```lean
/-- Twin of `prepareMajor`: the major's preparation (K rescue on the
raw major; task #334 — no `whnf` either way after it: if it produced a
constructor, only the literal conversion follows; if it failed, the
major is left exactly as it is; elsewhere the structure rescues on the
raw major first (lean4#15351, task #342 R2), and only if they produce
no constructor, or `Nat.succ x` (task #582), whnf, literal, rescue).  The K flag is the single rule's
record's flag, as in the spec. -/
def prepareMajorI (eager : Bool) (lv : Nat) (depth : Nat)
    (recName : Name) (isK : Bool) (rules : List RecRule) (major : Expr) :
    CheckCM MajorView := do
  -- on the K side the spec's literal conversion of a constructor
  -- application is the identity
  if isK then majorToCtorI eager lv depth recName isK rules major
  else do
    let vE ← if major.isStrLit then pure (.stuck major)
      else majorToCtorI eager lv depth recName isK rules major
    if vE.isCtor && !vE.expr.isNatSuccApp then pure vE
    else do
      let major₀ ← whnfI eager lv depth vE.expr
      let major₁ ← litMajorToCtorI eager lv depth major₀
      majorToCtorI eager lv depth recName isK rules major₁
termination_by (lv, 26, 0, 0)
```
HOL4 (theorem `CL_Cached_prepareMajorI_def`, derived):
```
  CL_Cached_prepareMajorI mode (fe:CL_FEnv) eager lv depth recName isK (rules:CL_RecRule list) major =
    (if isK then
       CL_Cached_majorToCtorI mode fe eager lv depth recName isK rules major
     else
       let xdo_jp = (\vE.
                if CL_Cached_MajorView_isCtor vE /\ ~CL_Expr_isNatSuccApp (CL_Cached_MajorView_expr vE) then
                  CL_StateT_pure vE
                else
                  CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth (CL_Cached_MajorView_expr vE)) (\major0.
                  CL_StateT_bind (CL_Cached_litMajorToCtorI mode fe eager lv depth major0) (\major1.
                  CL_Cached_majorToCtorI mode fe eager lv depth recName isK rules major1))) in
       if CL_Expr_isStrLit major then
         CL_StateT_bind (CL_StateT_pure (CL_Cached_MajorView_stuck major)) (\vE. xdo_jp vE)
       else
         CL_StateT_bind (CL_Cached_majorToCtorI mode fe eager lv depth recName isK rules major) (\vE.
         xdo_jp vE))
```

## ConLeche.Cached.iotaRecI  (ConLeche/Cached/CoreC.lean:1002-1080)

Lean:
```lean
/-- Twin of `iotaRec`, at the stored recursor `c` (its record `cv mI rP isK
rules`, found by the caller, at the levels `us`, which the caller has
checked against the record) on the array spine `args`, at least `mI + 1`
long: the ι step at the redex `c.{us} args[0:mI+1]`.  Nothing of the
redex is rebuilt: the reduct is the rule's right-hand side applied to two
ranges, the recursor's leading arguments and the constructor's fields. -/
def iotaRecI (eager : Bool) (lv : Nat) (depth : Nat) (c : Name) (us : List Level)
    (cv : ConstantVal) (mI rP : Nat) (isK : Bool) (rules : List RecRule) (args : Array Expr) :
    CheckCM (Option Expr) := do
  -- checker change #9 (twin of `Core.lean`'s `iotaRec`): the recursor's
  -- level arity is guarded (by the caller) before the rule's RHS is
  -- instantiated
  if (Expr.peelPis (mI + 1) cv.type).isSome = true then do
    match ← prepareMajorI eager lv depth c isK rules (spineArg args mI) with
    | .ctor major cj usj cvj cnP _ induct =>
      match rules.find? (fun r' => r'.ctor == cj) with
      | some rl => do
        let margs ← pure (getAppArgsArr major)
        if margs.size = cnP + rl.nfields then do
          -- ONE certificate family (task #342 L10, S5c; official's
          -- `inductive_reduce_rec` checks nothing of the major's
          -- constructor), so the whole block is what `.trusted`
          -- omits: at a case-3 redex — not K, the constructor's
          -- family may be `Prop` at the comparand levels (plain: the
          -- recursor's levels; nested: the stored major-domain
          -- instantiation) — the constructor's levels and parameters
          -- against the comparands (the parameter comparands, plain:
          -- the recursor's leading arguments; nested: the stored
          -- pins at them), the constructor telescope at the FULL
          -- grade and the canonical-index comparison (which exists
          -- only where indices do — the spec's `iotaRec`).  The
          -- recursor's spine is never certified (task #349); the
          -- types are looked up only where a certificate consumes
          -- them (DESIGN.md, "CORET RETIRED", inversion 22).  The
          -- certificates read lists: they are made only here, at a
          -- case-3 redex.
          if ← certAtI mode (do
            -- case 2 by the stored facts: no comparand is computed
            if iotaNoCert fe.find? isK induct (recFireLevelCount rl cvj.levelParams) then
              pure true
            else do
              let cmpLvls : List Level ←
                match rl.fire with
                | .nested lvls _ => substLevelTreesM cv.levelParams us lvls
                | .plain =>
                  substLevelTreesM cv.levelParams us
                    (cvj.levelParams.map Level.param)
                | .levels lvls => substLevelTreesM cv.levelParams us lvls
              if ← iotaCase3I eager lv fe.find? isK induct cmpLvls then do
                let oL ← isEquivListLM usj cmpLvls
                if ← liftFueled "level comparison" oL then do
                  let argsL ← pure (args.toList.take (mI + 1))
                  let margsL ← pure margs.toList
                  let cmpArgs : List Expr ←
                    match rl.fire with
                    | .nested _ pins =>
                      pinArgsI cv.levelParams us (argsL.take rP) (rP - 1) pins
                    | .plain => pure (argsL.take cnP)
                    | .levels _ => pure (argsL.take cnP)
                  if ← defEqListI eager lv depth (margsL.take cnP) cmpArgs then do
                    let tyCtor ← constTyAtM fe cj cj usj
                    if ← iotaCertsFullI eager lv depth tyCtor margsL then
                      iotaIndexOkI eager lv depth mI rP cnP tyCtor
                        margsL ((argsL.take mI).drop rP)
                    else pure false
                  else pure false
                else pure false
              else pure true) then do
            -- lean4 PR #10565's ι step: the rule's body under its
            -- binders (the per-declaration memo), one substitution
            -- from the spine, no β-redex
            let body ← ruleBodyAtM fe c cj c cj us
            pure (some (Expr.instantiateRev body (iotaVals args (min rP (mI + 1)) margs cnP)))
          else pure none
        else pure none
      | none => pure none
    | .stuck _ => pure none
  else pure none
termination_by (lv, 27, 0, 0)
```
HOL4 (theorem `CL_Cached_iotaRecI_def`, derived):
```
  CL_Cached_iotaRecI mode (fe:CL_FEnv) eager lv depth c us (cv:CL_ConstantVal) mI rP isK
    (rules:CL_RecRule list)
    args =
    (if IS_SOME (CL_Expr_peelPis (mI + 1) cv.type) then
       CL_StateT_bind (CL_Cached_prepareMajorI mode fe eager lv depth c isK rules (CL_Cached_spineArg args mI)) (\r.
       case r of
         CL_Cached_MajorView_ctor major cj usj cvj cnP _ induct =>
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
                                       CL_StateT_bind (CL_Cached_iotaCase3I mode fe eager lv (CL_FEnv_findQ fe) isK induct
                                            cmpLvls) (\r1.
                                       if r1 then
                                         CL_StateT_bind (CL_Cached_isEquivListLM usj cmpLvls) (\oL.
                                         CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") oL) (\r2.
                                         if r2 then
                                           CL_StateT_bind (CL_StateT_pure (TAKE (mI + 1) args)) (\argsL.
                                           CL_StateT_bind (CL_StateT_pure margs) (\margsL.
                                           let xdo_jp = (\cmpArgs.
                                                    CL_StateT_bind (CL_Cached_defEqListI mode fe eager lv depth
                                                         (TAKE cnP margsL)
                                                         cmpArgs) (\r3.
                                                    if r3 then
                                                      CL_StateT_bind (CL_Cached_constTyAtM fe cj cj usj) (\tyCtor.
                                                      CL_StateT_bind (CL_Cached_iotaCertsFullI mode fe eager lv depth
                                                           tyCtor
                                                           margsL) (\r4.
                                                      if r4 then
                                                        CL_Cached_iotaIndexOkI mode fe eager lv depth mI rP
                                                          cnP
                                                          tyCtor
                                                          margsL
                                                          (DROP rP (TAKE mI argsL))
                                                      else
                                                        CL_StateT_pure F))
                                                    else
                                                      CL_StateT_pure F)) in
                                           case rl.fire of
                                             CL_RecRuleFire_nested _ pins =>
                                                 CL_StateT_bind (CL_Cached_pinArgsI cv.levelParams us (TAKE rP argsL)
                                                      (rP - 1)
                                                      pins) (\cmpArgs.
                                                 xdo_jp cmpArgs)
                                           | CL_RecRuleFire_plain =>
                                                 CL_StateT_bind (CL_StateT_pure (TAKE cnP argsL)) (\cmpArgs.
                                                 xdo_jp cmpArgs)
                                           | CL_RecRuleFire_levels _ =>
                                                 CL_StateT_bind (CL_StateT_pure (TAKE cnP argsL)) (\cmpArgs.
                                                 xdo_jp cmpArgs)))
                                         else
                                           CL_StateT_pure F))
                                       else
                                         CL_StateT_pure T)) in
                              case rl.fire of
                                CL_RecRuleFire_nested lvls _ =>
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
       | CL_Cached_MajorView_stuck _ => CL_StateT_pure NONE)
     else
       CL_StateT_pure NONE)
```

## ConLeche.Cached.reduceProjCoreI  (ConLeche/Cached/CoreC.lean:1082-1105)

Lean:
```lean
/-- Twin of `reduceProjCore`. -/
def reduceProjCoreI (eager : Bool) (lv : Nat) (depth : Nat) (sn : Name)
    (i : Nat) (c : Expr) : CheckCM (Option Expr) := do
  let e' ← projLitToCtorI eager lv depth c
  let snn ← pure sn
  match fe.findProj? snn i with
  | some entry =>
    match Expr.getAppFn e' with
    | .const k us => do
      let args ← pure (Expr.getAppArgsC e')
      if (← pure (k == entry.ctor)) ∧ i < entry.numFields ∧
          args.length = entry.numParams + entry.numFields ∧
          us.length = entry.levelParams.length then do
        let bvar0 ← pure (Expr.mkBvar 0)
        let arg := args.getD (entry.numParams + i) bvar0
        -- task #100 de-gating / task #175 W6 / `projCertAt`: see the
        -- spec `reduceProjCore`
        if projCertAtF fe mode.verifiedChecks k args then
          pure (some arg)
        else pure none
      else pure none
    | _ => pure none
  | none => pure none
termination_by (lv, 28, 0, 0)
```
HOL4 (theorem `CL_Cached_reduceProjCoreI_def`, derived):
```
  CL_Cached_reduceProjCoreI mode (fe:CL_FEnv) eager lv depth sn i c =
    CL_StateT_bind (CL_Cached_projLitToCtorI mode fe eager lv depth c) (\e'.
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
           | _ => CL_StateT_pure NONE)
    | NONE => CL_StateT_pure NONE))
```

## ConLeche.Cached.whnfAppI  (ConLeche/Cached/CoreC.lean:1133-1167)

Lean:
```lean
/-- Bulk-beta argument loop (task #50): consume the application spine
`args[i:]` against the whnf'd head `v`.  A lambda head enters the peel
loop (first binder inline, which keeps the argument count decreasing);
other heads try iota with one more argument and otherwise accumulate a
stuck application — the per-level `whnfCoreBody` app clauses, with the
chained per-argument `instantiate1` of the beta path replaced by one
bulk substitution per peeled group (`ConLeche/Verify/BetaSpine.lean`
proves the identification).  A fired ι hands the loop its reduct
applied to the rest of the spine (`WhnfStep.cont`, task #342 R2): the
loop, not a nested call, continues with it. -/
def whnfAppI (eager : Bool) (lv : Nat) (depth : Nat)
    (v : Expr) (args : Array Expr) (i : Nat) : CheckCM WhnfStep :=
  if hi : i < args.size then
    match v with
    | .lam _ body =>
        -- Task #342 S0: uniform β, no certificate, at every λ
        betaPeelI eager lv depth body i args (i + 1)
    | _ => do
      let fa ← pure (Expr.app v args[i])
      -- the ι step is tried only where it can fire: a stored recursor
      -- at its own number of levels, applied to exactly `mI + 1`
      -- arguments
      match Expr.getAppFn fa with
      | .const c us =>
        match fe.find? c with
        | some (.recInfo cv mI rP isK rules) =>
          if iotaNumArgs fa 0 = mI + 1 ∧ us.length = cv.levelParams.length then do
            match ← iotaRecI eager lv depth c us cv mI rP isK rules (getAppArgsArr fa) with
            | some e'' => pure (.cont (mkAppRange e'' args (i + 1) args.size))
            | none => whnfAppI eager lv depth fa args (i + 1)
          else whnfAppI eager lv depth fa args (i + 1)
        | _ => whnfAppI eager lv depth fa args (i + 1)
      | _ => whnfAppI eager lv depth fa args (i + 1)
  else pure (.done v)
termination_by (lv, 30, args.size - i, 0)
```
HOL4 (theorem `CL_Cached_whnfAppI_def`, derived):
```
  CL_Cached_whnfAppI mode (fe:CL_FEnv) eager lv depth v args i =
    (if i < LENGTH args then
       case v of
         CL_Expr_lam _ body => CL_Cached_betaPeelI mode fe eager lv depth body i args (i + 1)
       | _ =>
             CL_StateT_bind (CL_StateT_pure (CL_Expr_app v (EL i args))) (\fa.
             case CL_Expr_getAppFn fa of
               CL_Expr_const c us =>
                   (case CL_FEnv_findQ fe c of
                      SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) =>
                          (if CL_Cached_iotaNumArgs fa 0 = mI + 1 /\ LENGTH us = LENGTH cv.levelParams then
                             CL_StateT_bind (CL_Cached_iotaRecI mode fe eager lv depth c us cv mI rP isK rules
                                  (CL_Cached_getAppArgsArr fa)) (\r.
                             case r of
                               SOME e'' =>
                                   CL_StateT_pure
                                     (CL_WhnfStep_cont (CL_Cached_mkAppRange e'' args (i + 1) (LENGTH args)))
                             | NONE => CL_Cached_whnfAppI mode fe eager lv depth fa args (i + 1))
                           else
                             CL_Cached_whnfAppI mode fe eager lv depth fa args (i + 1))
                    | _ => CL_Cached_whnfAppI mode fe eager lv depth fa args (i + 1))
             | _ => CL_Cached_whnfAppI mode fe eager lv depth fa args (i + 1))
     else
       CL_StateT_pure (CL_WhnfStep_done v))
```

## ConLeche.Cached.whnfStuckI  (ConLeche/Cached/CoreC.lean:1169-1190)

Lean:
```lean
/-- A spine `e` whose head `h` is its own head normal form and not a
lambda (official `whnf_core`'s `f == f0` arm,
`src/kernel/type_checker.cpp:525-536`): the ι step, tried once, at the
one prefix where it can fire (a stored recursor at its own number of
levels: the prefix of `mI + 1` arguments), on the spine's argument array,
and otherwise the input itself, with nothing rebuilt.  The recursor's
record is looked up here, once, and handed to the ι step. -/
def whnfStuckI (eager : Bool) (lv : Nat) (depth : Nat) (h e : Expr) :
    CheckCM WhnfStep := do
  match h with
  | .const c us =>
    match fe.find? c with
    | some (.recInfo cv mI rP isK rules) =>
      if us.length = cv.levelParams.length ∧ mI + 1 ≤ iotaNumArgs e 0 then do
        let args ← pure (getAppArgsArr e)
        match ← iotaRecI eager lv depth c us cv mI rP isK rules args with
        | some e'' => pure (.cont (mkAppRange e'' args (mI + 1) args.size))
        | none => pure (.done e)
      else pure (.done e)
    | _ => pure (.done e)
  | _ => pure (.done e)
termination_by (lv, 30, 0, 0)
```
HOL4 (theorem `CL_Cached_whnfStuckI_def`, derived):
```
  CL_Cached_whnfStuckI mode (fe:CL_FEnv) eager lv depth h e =
    (case h of
       CL_Expr_const c us =>
           (case CL_FEnv_findQ fe c of
              SOME (CL_ConstantInfo_recInfo cv mI rP isK rules) =>
                  (if LENGTH us = LENGTH cv.levelParams /\ mI + 1 <= CL_Cached_iotaNumArgs e 0 then
                     CL_StateT_bind (CL_StateT_pure (CL_Cached_getAppArgsArr e)) (\args.
                     CL_StateT_bind (CL_Cached_iotaRecI mode fe eager lv depth c us cv mI rP isK rules args) (\r.
                     case r of
                       SOME e'' =>
                           CL_StateT_pure
                             (CL_WhnfStep_cont (CL_Cached_mkAppRange e'' args (mI + 1) (LENGTH args)))
                     | NONE => CL_StateT_pure (CL_WhnfStep_done e)))
                   else
                     CL_StateT_pure (CL_WhnfStep_done e))
            | _ => CL_StateT_pure (CL_WhnfStep_done e))
     | _ => CL_StateT_pure (CL_WhnfStep_done e))
```

## ConLeche.Cached.whnfCoreStepI  (ConLeche/Cached/CoreC.lean:1192-1233)

Lean:
```lean
/-- One head-normalization step of `whnfCoreBody` (beta, iota,
projection), returning the head normal form or the term to continue
with; `cheap` is the official `cheap_proj` flag (see `whnfCoreBody`).
Only the spine head's normalization stays a knot call (genuine
nesting, bounded by the term's depth); every *reduction* step is
iteration, so a chain does not charge the shared recursion-depth
budget per step (task #106: a `Nat.brecOn` grind would exhaust `checkFuel`).
`whnfCoreLoopI` continues with the step's result by a tail call; it
passes the term's spine head `h` (`Expr.getAppFn e`), which it computes
once per step for its memo policy as well. -/
def whnfCoreStepI (eager : Bool) (lv : Nat) (cheap : Bool) (depth : Nat)
    (h e : Expr) : CheckCM WhnfStep := do
    match e with
    | .sort _ | .fvar .. | .forallE ..
    | .lam .. | .const .. | .lit _ => pure (.done e)
    | .app _ _ => do
      -- `h` is the spine head, computed by the loop
      -- a head that is its own head normal form: the spine is stuck but
      -- for ι, and is answered by itself
      if isStuckHeadC h then whnfStuckI eager lv depth h e
      else do
        -- Bulk beta (task #50): normalize the spine head once and run
        -- the argument loop over the whole spine, batching consecutive
        -- lambda binders into one substitution.
        let args ← pure (getAppArgsArr e)
        let v ← whnfCoreI eager lv cheap depth h
        whnfAppI eager lv depth v args 0
    | .proj sn i pe => do
      -- the scrutinee by `whnf`, or by the cheap `whnfCore` in the
      -- cheap mode; stuck: the input itself, scrutinee as it was (see
      -- `whnfCoreBody`)
      let c ← if cheap then whnfCoreI eager lv true depth pe else whnfI eager lv depth pe
      match ← reduceProjCoreI eager lv depth sn i c with
      | some m' => pure (.cont m')
      | none => pure (.done e)
    | .letE _ v b => do
      -- Task #342 S0: ζ, Lean's way (lets are stored as Lean stores them)
      let e' ← inst1M b v
      pure (.cont e')
    | .bvar _ =>
      throw (.notImplemented "whnf beyond the supported fragment")
termination_by (lv, 31, 0, 0)
```
HOL4 (theorem `CL_Cached_whnfCoreStepI_def`, derived):
```
  CL_Cached_whnfCoreStepI mode (fe:CL_FEnv) eager lv cheap depth h e =
    (case e of
       CL_Expr_sort _ => CL_StateT_pure (CL_WhnfStep_done e)
     | CL_Expr_fvar _ _ => CL_StateT_pure (CL_WhnfStep_done e)
     | CL_Expr_forallE _ _ => CL_StateT_pure (CL_WhnfStep_done e)
     | CL_Expr_lam _ _ => CL_StateT_pure (CL_WhnfStep_done e)
     | CL_Expr_const _ _ => CL_StateT_pure (CL_WhnfStep_done e)
     | CL_Expr_lit _ => CL_StateT_pure (CL_WhnfStep_done e)
     | CL_Expr_app _ _ =>
           (if CL_Cached_isStuckHeadC h then
              CL_Cached_whnfStuckI mode fe eager lv depth h e
            else
              CL_StateT_bind (CL_StateT_pure (CL_Cached_getAppArgsArr e)) (\args.
              CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv cheap depth h) (\v.
              CL_Cached_whnfAppI mode fe eager lv depth v args 0)))
     | CL_Expr_proj sn i pe =>
           (let xdo_jp = (\c.
                     CL_StateT_bind (CL_Cached_reduceProjCoreI mode fe eager lv depth sn i c) (\r.
                     case r of
                       SOME m' => CL_StateT_pure (CL_WhnfStep_cont m')
                     | NONE => CL_StateT_pure (CL_WhnfStep_done e))) in
            if cheap then
              CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv T depth pe) (\c. xdo_jp c)
            else
              CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth pe) (\c. xdo_jp c))
     | CL_Expr_letE _ v b =>
           CL_StateT_bind (CL_Cached_inst1M b v 0) (\e'. CL_StateT_pure (CL_WhnfStep_cont e'))
     | CL_Expr_bvar _ =>
           CL_StateT_throw (CL_CheckError_notImplemented (CL_Str "whnf beyond the supported fragment")))
```

## ConLeche.Cached.whnfCoreLoopI  (ConLeche/Cached/CoreC.lean:1235-1281)

Lean:
```lean
/-- Iterate `whnfCoreStepI` on its own step budget, with official
`whnf_core`'s memo policy (`src/kernel/type_checker.cpp`, `whnf_core`).
Official recurses: every call on a term that is not easy looks the term
up, and after the recursive call on its reduct returns, stores the
answer for the β, projection, ζ and head-reduced arms, but not for the
ι and stuck arms (`f == f0`), and only when not in a cheap mode.  The
loop follows it iteratively: every step looks its term up
(`whnfCoreKeyC`: a term no arm stores is not looked up), a hit ends the
chain, and the keys of the steps taken so far (`pend`) wait for the
chain's answer, stored at its end (`storeChainI`).  The continuation
is a self tail call, compiled to a jump (task #342 R2): a reduction
chain of any length runs in constant native stack, and a
non-terminating one runs until the external timeout.

**The cheap mode.**  Official has one memo, read in both modes and
written only by the full one; a cheap query can so be answered by a
full answer, which the cheap specification need not compute (a
projection whose scrutinee needs δ).  Here the cheap mode reads its
own memo, `whnfCoreCheapC`, and stores nothing, as official; the full
mode writes there the keys whose chain from the key on takes no step
the two modes take differently (`whnfCoreCheapSafeC`; `pendC`, emptied
at any other step and at a hit). -/
def whnfCoreLoopI (eager : Bool) (lv : Nat) (cheap : Bool) (depth : Nat) :
    Nat → List Expr → List Expr → Expr → CheckCM Expr
  | 0, _, _, _ => throw (.internal "fuel exhausted: whnfCore loop")
  | n + 1, pend, pendC, e => do
    if whnfCoreEasy e then
      storeChainI cheap pend pendC e
      pure e
    else
      let h := Expr.getAppFn e
      let key := whnfCoreKeyC h e
      match ← (if key then whnfCoreLookupI cheap e else pure none) with
      | some r =>
        storeChainI cheap pend [] r
        pure r
      | none =>
        let safe := whnfCoreCheapSafeC h e
        match ← whnfCoreStepI eager lv cheap depth h e with
        | .done v =>
          let st := !cheap && whnfCoreStoresDone key e v
          storeChainI cheap (pushKey st e pend) (pushCheapKey safe st e pendC) v
          pure v
        | .cont e' =>
          let st := !cheap && key
          whnfCoreLoopI eager lv cheap depth n (pushKey st e pend) (pushCheapKey safe st e pendC) e'
termination_by n _ _ _ => (lv, 32, n, 0)
```
HOL4 (theorem `CL_Cached_whnfCoreLoopI_def`, derived):
```
  CL_Cached_whnfCoreLoopI mode (fe:CL_FEnv) eager lv cheap depth x x1 x2 x3 =
    (case (x, x1, x2, x3) of
       (0, _, _, _) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: whnfCore loop"))
     | (SUC n, pend, pendC, e) =>
           (if CL_Cached_whnfCoreEasy e then
              CL_StateT_bind (CL_Cached_storeChainI cheap pend pendC e) (\xr. CL_StateT_pure e)
            else
              let h = CL_Expr_getAppFn e in
              let key = CL_Cached_whnfCoreKeyC h e in
              CL_StateT_bind (if key then CL_Cached_whnfCoreLookupI cheap e else CL_StateT_pure NONE) (\r.
              case r of
                SOME r1 => CL_StateT_bind (CL_Cached_storeChainI cheap pend [] r1) (\xr. CL_StateT_pure r1)
              | NONE =>
                    (let safe = CL_Cached_whnfCoreCheapSafeC h e in
                     CL_StateT_bind (CL_Cached_whnfCoreStepI mode fe eager lv cheap depth h e) (\r1.
                     case r1 of
                       CL_WhnfStep_done v =>
                           (let st = (~cheap /\ CL_Cached_whnfCoreStoresDone key e v) in
                            CL_StateT_bind (CL_Cached_storeChainI cheap (CL_Cached_pushKey st e pend)
                                 (CL_Cached_pushCheapKey safe st e pendC)
                                 v) (\xr.
                            CL_StateT_pure v))
                     | CL_WhnfStep_cont e' =>
                           (let st = (~cheap /\ key) in
                            CL_Cached_whnfCoreLoopI mode fe eager lv cheap depth n
                              (CL_Cached_pushKey st e pend)
                              (CL_Cached_pushCheapKey safe st e pendC)
                              e'))))))
```

## ConLeche.Cached.whnfCoreBodyI  (ConLeche/Cached/CoreC.lean:1283-1287)

Lean:
```lean
/-- Twin of `whnfCoreBody`: the head-normalization loop at its own step
budget, with no key pending. -/
def whnfCoreBodyI (eager : Bool) (lv : Nat) : Bool → Nat → Expr → CheckCM Expr :=
  fun cheap depth e => whnfCoreLoopI eager lv cheap depth whnfCoreLoopFuel [] [] e
termination_by (lv, 33, 0, 0)
```
HOL4 (theorem `CL_Cached_whnfCoreBodyI_def`, derived):
```
  CL_Cached_whnfCoreBodyI mode (fe:CL_FEnv) eager lv cheap depth e =
    CL_Cached_whnfCoreLoopI mode fe eager lv cheap depth CL_whnfCoreLoopFuel [] [] e
```

## ConLeche.Cached.defeqArgI  (ConLeche/Cached/CoreC.lean:1289-1293)

Lean:
```lean
/-- Twin of `defeqArg`: an `eagerReduce _ _` argument's type is
compared in the eager tower. -/
def defeqArgI (eager : Bool) (lv : Nat) (depth : Nat) (a ta ty : Expr) : CheckCM Bool :=
  if Expr.isEagerReduce a then defeqEI eager lv depth ta ty else defeqI eager lv depth ta ty
termination_by (lv, 34, 0, 0)
```
HOL4 (theorem `CL_Cached_defeqArgI_def`, derived):
```
  CL_Cached_defeqArgI mode (fe:CL_FEnv) eager lv depth a ta ty =
    (if CL_Expr_isEagerReduce a then
       CL_Cached_defeqEI mode fe eager lv depth ta ty
     else
       CL_Cached_defeqI mode fe eager lv depth ta ty)
```

## ConLeche.Cached.inferSpineI  (ConLeche/Cached/CoreC.lean:1295-1325)

Lean:
```lean
/-- Application-inference spine loop (task #50): walk the raw
Π-telescope against the arguments with deferred substitution — each
argument's certificate substitutes only its *domain*; the codomain is
substituted once per peeled group.  A non-syntactic telescope step
substitutes and normalizes, exactly like the chained `inferBody`
recursion (`ConLeche/Verify/BetaSpine.lean` proves the
identification). -/
def inferSpineI (eager : Bool) (lv : Nat) (io : Bool) (depth : Nat) :
    Expr → Array Expr → List Expr → CheckCM Expr
  | ty, acc, [] => instListRevM ty acc
  | ty, acc, a :: rest => do
    match ty with
    | .forallE dom body => do
      -- the per-argument check, unconditional at the full grade, as
      -- in the spec body `inferBody`
      let dom' ← instListRevM dom acc
      let ta ← inferI eager lv io depth a
      unless ← defeqArgI eager lv depth a ta dom' do
        throw (.invalid "application type mismatch")
      inferSpineI eager lv io depth body (acc.push a) rest
    | _ => do
      let ty' ← instListRevM ty acc
      let w ← whnfI eager lv depth ty'
      match w with
      | .forallE dom body => do
        let ta ← inferI eager lv io depth a
        unless ← defeqArgI eager lv depth a ta dom do
          throw (.invalid "application type mismatch")
        inferSpineI eager lv io depth body #[a] rest
      | _ => throw (.invalid "function expected")
termination_by _ _ args => (lv, 35, args.length, 0)
```
HOL4 (theorem `CL_Cached_inferSpineI_def`, derived):
```
  CL_Cached_inferSpineI mode (fe:CL_FEnv) eager lv io depth x x1 x2 =
    (case (x, x1, x2) of
       (ty, acc, []) => CL_Cached_instListRevM ty acc 0
     | (ty, acc, a :: rest) =>
           (case ty of
              CL_Expr_forallE dom body =>
                  CL_StateT_bind (CL_Cached_instListRevM dom acc 0) (\dom'.
                  CL_StateT_bind (CL_Cached_inferI mode fe eager lv io depth a) (\ta.
                  CL_StateT_bind (CL_Cached_defeqArgI mode fe eager lv depth a ta dom') (\r.
                  let xdo_jp = (\xr. CL_Cached_inferSpineI mode fe eager lv io depth body (SNOC a acc) rest) in
                  if r then
                    xdo_jp ()
                  else
                    CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "application type mismatch"))) (\xr.
                    xdo_jp xr))))
            | _ =>
                  CL_StateT_bind (CL_Cached_instListRevM ty acc 0) (\ty'.
                  CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth ty') (\w.
                  case w of
                    CL_Expr_forallE dom body =>
                        CL_StateT_bind (CL_Cached_inferI mode fe eager lv io depth a) (\ta.
                        CL_StateT_bind (CL_Cached_defeqArgI mode fe eager lv depth a ta dom) (\r.
                        let xdo_jp = (\xr. CL_Cached_inferSpineI mode fe eager lv io depth body [a] rest) in
                        if r then
                          xdo_jp ()
                        else
                          CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "application type mismatch"))) (\xr.
                          xdo_jp xr)))
                  | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "function expected"))))))
```

## ConLeche.Cached.inferSpineIOI  (ConLeche/Cached/CoreC.lean:1327-1347)

Lean:
```lean
/-- **The io-grade spine walk**: `inferBodyIO`'s app clause
(`ConLeche/Kernel/Core.lean`) in the bulk telescope form — official's
`infer_only`: the function's type is walked through the arguments with
no argument inference and no domain comparison (task #342).  A
syntactic `.forallE` is its own whnf; anything else is instantiated and
whnf'd before the next step. -/
def inferSpineIOI (eager : Bool) (lv : Nat) (depth : Nat) :
    Expr → Array Expr → List Expr → CheckCM Expr
  | ty, acc, [] => instListRevM ty acc
  | ty, acc, a :: rest => do
    match ty with
    | .forallE _ body => do
      inferSpineIOI eager lv depth body (acc.push a) rest
    | _ => do
      let ty' ← instListRevM ty acc
      let w ← whnfI eager lv depth ty'
      match w with
      | .forallE _ body => do
        inferSpineIOI eager lv depth body #[a] rest
      | _ => throw (.invalid "function expected")
termination_by _ _ args => (lv, 36, args.length, 0)
```
HOL4 (theorem `CL_Cached_inferSpineIOI_def`, derived):
```
  CL_Cached_inferSpineIOI mode (fe:CL_FEnv) eager lv depth x x1 x2 =
    (case (x, x1, x2) of
       (ty, acc, []) => CL_Cached_instListRevM ty acc 0
     | (ty, acc, a :: rest) =>
           (case ty of
              CL_Expr_forallE _ body =>
                  CL_Cached_inferSpineIOI mode fe eager lv depth body (SNOC a acc) rest
            | _ =>
                  CL_StateT_bind (CL_Cached_instListRevM ty acc 0) (\ty'.
                  CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth ty') (\w.
                  case w of
                    CL_Expr_forallE _ body => CL_Cached_inferSpineIOI mode fe eager lv depth body [a] rest
                  | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "function expected"))))))
```

## ConLeche.Cached.whnfLoopI  (ConLeche/Cached/CoreC.lean:1349-1368)

Lean:
```lean
/-- Twin of `whnfLoop`, each step `whnfStep`'s: the continuation of a
step is the loop's own tail call, which the compiler turns into a jump,
so a δ chain of any length runs in constant native stack (task #342 R2:
a non-terminating δ chain — Coquand's paradox — runs until the external
timeout instead of overflowing the stack). -/
def whnfLoopI (eager : Bool) (lv : Nat) (depth : Nat) :
    Nat → Expr → CheckCM Expr
  | 0, _ => throw (.internal "fuel exhausted: whnf loop")
  | n + 1, e => do
    let e₁ ← whnfCoreI eager lv false depth e
    match ← reduceNatI eager lv depth e₁ with
    -- a computed literal is the answer (official `whnf`: `if (auto v =
    -- reduce_nat(t)) return *v;`); a `Bool` constructor goes on (see
    -- `whnfStep`)
    | some e₂ => if e₂.isLit then pure e₂ else whnfLoopI eager lv depth n e₂
    | none =>
      match ← unfoldDefinitionI fe e₁ with
      | some e₂ => whnfLoopI eager lv depth n e₂
      | none => pure e₁
termination_by n _ => (lv, 37, n, 0)
```
HOL4 (theorem `CL_Cached_whnfLoopI_def`, derived):
```
  CL_Cached_whnfLoopI mode (fe:CL_FEnv) eager lv depth x x1 =
    (case (x, x1) of
       (0, _) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: whnf loop"))
     | (SUC n, e) =>
           CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv F depth e) (\e1.
           CL_StateT_bind (CL_Cached_reduceNatI mode fe eager lv depth e1) (\r.
           case r of
             SOME e2 =>
                 (if CL_Expr_isLit e2 then
                    CL_StateT_pure e2
                  else
                    CL_Cached_whnfLoopI mode fe eager lv depth n e2)
           | NONE =>
                 CL_StateT_bind (CL_Cached_unfoldDefinitionI fe e1) (\r1.
                 case r1 of
                   SOME e2 => CL_Cached_whnfLoopI mode fe eager lv depth n e2
                 | NONE => CL_StateT_pure e1))))
```

## ConLeche.Cached.whnfBodyI  (ConLeche/Cached/CoreC.lean:1370-1373)

Lean:
```lean
/-- Twin of `whnfBody`. -/
def whnfBodyI (eager : Bool) (lv : Nat) : Nat → Expr → CheckCM Expr :=
  fun depth e => whnfLoopI eager lv depth whnfLoopFuel e
termination_by (lv, 38, 0, 0)
```
HOL4 (theorem `CL_Cached_whnfBodyI_def`, derived):
```
  CL_Cached_whnfBodyI mode (fe:CL_FEnv) eager lv depth e =
    CL_Cached_whnfLoopI mode fe eager lv depth CL_whnfLoopFuel e
```

## ConLeche.Cached.ensureSortI  (ConLeche/Cached/CoreC.lean:1375-1381)

Lean:
```lean
/-- Twin of `ensureSort` (returns the level; no readback needed). -/
def ensureSortI (eager : Bool) (lv : Nat) (depth : Nat) (e : Expr) : CheckCM Level := do
  let w ← whnfI eager lv depth e
  match w with
  | .sort u => pure u
  | _ => throw (.invalid "expected a sort")
termination_by (lv, 39, 0, 0)
```
HOL4 (theorem `CL_Cached_ensureSortI_def`, derived):
```
  CL_Cached_ensureSortI mode (fe:CL_FEnv) eager lv depth e =
    CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth e) (\w.
    case w of
      CL_Expr_sort u => CL_StateT_pure u
    | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort")))
```

## ConLeche.Cached.checkGuardRowsI  (ConLeche/Cached/CoreC.lean:1383-1396)

Lean:
```lean
/-- Twin of `checkGuardRows`. -/
def checkGuardRowsI (eager : Bool) (lv : Nat) (guardSort : Level) :
    List (Nat × Expr) → CheckCM Unit
  | [] => pure ()
  | (d, dom) :: rest => do
    let t ← inferI eager lv true d dom
    let w ← whnfI eager lv d t
    match w with
    | .sort u =>
      unless Level.zeroWhereZero guardSort u do
        throw (.invalid "projection from a propositional structure must be a proposition")
      checkGuardRowsI eager lv guardSort rest
    | _ => throw (.invalid "expected a sort")
termination_by rows => (lv, 40, rows.length, 0)
```
HOL4 (theorem `CL_Cached_checkGuardRowsI_def`, derived):
```
  CL_Cached_checkGuardRowsI mode (fe:CL_FEnv) eager lv guardSort x =
    (case x of
       [] => CL_StateT_pure ()
     | (d, dom) :: rest =>
           CL_StateT_bind (CL_Cached_inferI mode fe eager lv T d dom) (\t.
           CL_StateT_bind (CL_Cached_whnfI mode fe eager lv d t) (\w.
           case w of
             CL_Expr_sort u =>
                 (let xdo_jp = (\xr. CL_Cached_checkGuardRowsI mode fe eager lv guardSort rest) in
                  if CL_Level_zeroWhereZero guardSort u then
                    xdo_jp ()
                  else
                    CL_StateT_bind (CL_StateT_throw
                         (CL_CheckError_invalid
                            (CL_Str "projection from a propositional structure must be a proposition"))) (\xr.
                    xdo_jp xr))
           | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort")))))
```

## ConLeche.Cached.projGuardSortI  (ConLeche/Cached/CoreC.lean:1398-1409)

Lean:
```lean
/-- Twin of `projGuardSort`. -/
def projGuardSortI (eager : Bool) (lv : Nat) (cvT : ConstantVal) (caps : IndCaps)
    (us : List Level) : CheckCM (Option Level) :=
  match formerResSort cvT.type with
  | some s => pure (if s.isAlwaysZero then some .zero else none)
  | none => do
    let ty ← instLevelParamsM cvT.levelParams us cvT.type
    let o ← formerSortLoopI eager lv 0 (caps.nparams + caps.nIdx) ty
    match o with
    | some s => pure (if (Level.zeronessOf s).isNever then none else some s)
    | none => throw (.invalid "projection from a structure whose type reaches no sort")
termination_by (lv, 41, 0, 0)
```
HOL4 (theorem `CL_Cached_projGuardSortI_def`, derived):
```
  CL_Cached_projGuardSortI mode (fe:CL_FEnv) eager lv (cvT:CL_ConstantVal) (caps:CL_IndCaps) us =
    (case CL_formerResSort cvT.type of
       SOME s => CL_StateT_pure (if CL_Level_isAlwaysZero s then SOME CL_Level_zero else NONE)
     | NONE =>
           CL_StateT_bind (CL_Cached_instLevelParamsM cvT.levelParams us cvT.type) (\ty.
           CL_StateT_bind (CL_Cached_formerSortLoopI mode fe eager lv 0 (caps.nparams + caps.nIdx) ty) (\oo.
           case oo of
             SOME s => CL_StateT_pure (if CL_PropWhen_isNever (CL_Level_zeronessOf s) then NONE else SOME s)
           | NONE =>
                 CL_StateT_throw
                   (CL_CheckError_invalid (CL_Str "projection from a structure whose type reaches no sort")))))
```

## ConLeche.Cached.checkProjRowsI  (ConLeche/Cached/CoreC.lean:1411-1423)

Lean:
```lean
/-- The rows of a projection's guard, against the sort they answer to. -/
def checkProjRowsI (eager : Bool) (lv : Nat) (entry : ProjEntry)
    (us : List Level) (guardSort : Level) : CheckCM Unit :=
  match fe.find? entry.ctor with
  | some _ => do
    let cty ← constTyAtM fe entry.ctor entry.ctor us
    match projGuardRowsC entry.numParams entry.idx cty with
    | some rows => checkGuardRowsI eager lv guardSort rows
    | none =>
      throw (.invalid "projection from a propositional structure must be a proposition")
  | none =>
    throw (.invalid "projection from a propositional structure must be a proposition")
termination_by (lv, 42, 0, 0)
```
HOL4 (theorem `CL_Cached_checkProjRowsI_def`, derived):
```
  CL_Cached_checkProjRowsI mode (fe:CL_FEnv) eager lv (entry:CL_ProjEntry) us guardSort =
    (case CL_FEnv_findQ fe entry.ctor of
       SOME _ =>
           CL_StateT_bind (CL_Cached_constTyAtM fe entry.ctor entry.ctor us) (\cty.
           case CL_projGuardRowsC entry.numParams entry.idx cty of
             SOME rows => CL_Cached_checkGuardRowsI mode fe eager lv guardSort rows
           | NONE =>
                 CL_StateT_throw
                   (CL_CheckError_invalid
                      (CL_Str "projection from a propositional structure must be a proposition")))
     | NONE =>
           CL_StateT_throw
             (CL_CheckError_invalid
                (CL_Str "projection from a propositional structure must be a proposition")))
```

## ConLeche.Cached.checkProjGuardI  (ConLeche/Cached/CoreC.lean:1425-1455)

Lean:
```lean
/-- Twin of `checkProjGuard`: the constructor's type at the use's levels
through the per-declaration memo (`constTyAtM`), then its rows
(`projGuardRowsC`: the parameters opened in one pass, the field
telescope read before it is rebuilt). -/
def checkProjGuardI (eager : Bool) (lv : Nat) (entry : ProjEntry)
    (us : List Level) : CheckCM Unit := do
  match fe.find? entry.structName with
  | some (.indInfo cvT caps) => do
    let b? ← projGuardSortI eager lv cvT caps us
    match b? with
    | none => pure ()
    | some guardSort => checkProjRowsI eager lv entry us guardSort
  | _ => throw (.invalid "projection from a propositional structure must be a proposition")

/- ### Binder-telescope loops (task #72)

The official-kernel discipline (lean4lean's `inferLambda`/`inferForall`
loops): peel a whole binder telescope accumulating opened free
variables, substituting only each binder's *domain* on the way in
(domains are small; `instListM` against the accumulator), infer the
leaf once on the bulk-opened body, then rebuild with one
`abstractRange` per domain and one over the leaf.  Each loop replays
exactly the per-binder checks of the chained recursion, in order; the
value-level identification with the chained spec bodies is
`ConLeche/Verify/BinderLoop.lean` (`Verify/Cached/BinderLoopC.lean` relates the loops to
their pure mirrors, and `_sound` theorems reproduce a mirror run
in the original one-binder-at-a-time body at some fuel).
The peel fuel is semantically transparent: on exhaustion the leaf phase hands
the residual binder chain back to the knot, which is exactly the
chained spec's next step. -/
termination_by (lv, 43, 0, 0)
```
HOL4 (theorem `CL_Cached_checkProjGuardI_def`, derived):
```
  CL_Cached_checkProjGuardI mode (fe:CL_FEnv) eager lv (entry:CL_ProjEntry) us =
    (case CL_FEnv_findQ fe entry.structName of
       SOME (CL_ConstantInfo_indInfo cvT caps) =>
           CL_StateT_bind (CL_Cached_projGuardSortI mode fe eager lv cvT caps us) (\bQ.
           case bQ of
             NONE => CL_StateT_pure ()
           | SOME guardSort => CL_Cached_checkProjRowsI mode fe eager lv entry us guardSort)
     | _ =>
           CL_StateT_throw
             (CL_CheckError_invalid
                (CL_Str "projection from a propositional structure must be a proposition")))
```

## ConLeche.Cached.inferLamsLeafI  (ConLeche/Cached/CoreC.lean:1457-1471)

Lean:
```lean
/-- Leaf phase of `inferLamsI`: bulk-open the residual body, infer it,
then rebuild outward.

Task #152: at the verified modes the chain's body type is
sort-checked here — the spec's codomain check (`inferBody`'s `.lam`
clause), which fires at the innermost binder of a λ-chain, i.e.
exactly when the peel stops on a non-λ residual.  The guard is the
same one the spec uses, on the same term. -/
def inferLamsLeafI (eager : Bool) (lv : Nat) (io : Bool) (d : Nat) (t : Expr) (k : Nat)
    (fvs : Array Expr) (stk : List Expr) : CheckCM Expr := do
  let ob ← instListRevM t fvs
  let bt ← inferI eager lv io (d + k) ob
  let cur ← abstractRangeM bt d k
  inferLamsOutI d stk (k - 1) cur
termination_by (lv, 44, 0, 0)
```
HOL4 (theorem `CL_Cached_inferLamsLeafI_def`, derived):
```
  CL_Cached_inferLamsLeafI mode (fe:CL_FEnv) eager lv io d t k fvs stk =
    CL_StateT_bind (CL_Cached_instListRevM t fvs 0) (\ob.
    CL_StateT_bind (CL_Cached_inferI mode fe eager lv io (d + k) ob) (\bt.
    CL_StateT_bind (CL_Cached_abstractRangeM bt d k) (\cur. CL_Cached_inferLamsOutI d stk (k - 1) cur)))
```

## ConLeche.Cached.inferLamsI  (ConLeche/Cached/CoreC.lean:1473-1494)

Lean:
```lean
/-- λ-telescope inference loop (task #72; used by `inferBodyI`'s and
`inferBodyIOI`'s lam cases): peel the raw λ-chain, checking each opened
domain to be a type on the way in.  `k` counts the opened binders
(`≥ 1`: the caller peels the first binder inline), `fvs` their free
variables innermost-first. -/
def inferLamsI (eager : Bool) (lv : Nat) (io : Bool) (d : Nat) :
    Nat → Expr → Nat → Array Expr → List Expr → CheckCM Expr
  | fuel + 1, t, k, fvs, stk => do
    match t with
    | .lam ty body => do
      let tyo ← instListRevM ty fvs
      let tty ← inferI eager lv io (d + k) tyo
      let wtty ← whnfI eager lv (d + k) tty
      match wtty with
      | .sort _ => do
        let fv ← pure (Expr.fvar (d + k) tyo)
        inferLamsI eager lv io d fuel body (k + 1) (fvs.push fv)
          (tyo :: stk)
      | _ => throw (.invalid "expected a sort")
    | _ => inferLamsLeafI eager lv io d t k fvs stk
  | 0, t, k, fvs, stk => inferLamsLeafI eager lv io d t k fvs stk
termination_by f _ _ _ _ => (lv, 45, f, 0)
```
HOL4 (theorem `CL_Cached_inferLamsI_def`, derived):
```
  CL_Cached_inferLamsI mode (fe:CL_FEnv) eager lv io d x x1 x2 x3 x4 =
    (case (x, x1, x2, x3, x4) of
       (SUC fuel, t, k, fvs, stk) =>
           (case t of
              CL_Expr_lam ty body =>
                  CL_StateT_bind (CL_Cached_instListRevM ty fvs 0) (\tyo.
                  CL_StateT_bind (CL_Cached_inferI mode fe eager lv io (d + k) tyo) (\tty.
                  CL_StateT_bind (CL_Cached_whnfI mode fe eager lv (d + k) tty) (\wtty.
                  case wtty of
                    CL_Expr_sort _ =>
                        CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar (d + k) tyo)) (\fv.
                        CL_Cached_inferLamsI mode fe eager lv io d fuel body (k + 1) (SNOC fv fvs)
                          (tyo :: stk))
                  | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort")))))
            | _ => CL_Cached_inferLamsLeafI mode fe eager lv io d t k fvs stk)
     | (0, t, k, fvs, stk) => CL_Cached_inferLamsLeafI mode fe eager lv io d t k fvs stk)
```

## ConLeche.Cached.inferPisLeafI  (ConLeche/Cached/CoreC.lean:1496-1508)

Lean:
```lean
/-- Leaf phase of `inferPisI`: bulk-open the residual body, infer its
sort, then fold the domain sorts outward. -/
def inferPisLeafI (eager : Bool) (lv : Nat) (io : Bool) (d : Nat) (t : Expr) (k : Nat)
    (fvs : Array Expr) (stk : List Level) : CheckCM Expr := do
  let ob ← instListRevM t fvs
  let bt ← inferI eager lv io (d + k) ob
  let wbt ← whnfI eager lv (d + k) bt
  match wbt with
  | .sort v => do
    let iv ← inferPisOutI stk v
    pure (Expr.sort iv)
  | _ => throw (.invalid "expected a sort")
termination_by (lv, 46, 0, 0)
```
HOL4 (theorem `CL_Cached_inferPisLeafI_def`, derived):
```
  CL_Cached_inferPisLeafI mode (fe:CL_FEnv) eager lv io d t k fvs stk =
    CL_StateT_bind (CL_Cached_instListRevM t fvs 0) (\ob.
    CL_StateT_bind (CL_Cached_inferI mode fe eager lv io (d + k) ob) (\bt.
    CL_StateT_bind (CL_Cached_whnfI mode fe eager lv (d + k) bt) (\wbt.
    case wbt of
      CL_Expr_sort v =>
          CL_StateT_bind (CL_Cached_inferPisOutI stk v) (\iv. CL_StateT_pure (CL_Expr_sort iv))
    | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort")))))
```

## ConLeche.Cached.inferPisI  (ConLeche/Cached/CoreC.lean:1510-1532)

Lean:
```lean
/-- ∀-telescope inference loop (task #100 stage 6: the `∀`-rule infers
its codomain sort): peel the raw
∀-chain, checking each opened domain to be a type on the way in and
accumulating its sort, infer the bulk-opened leaf's sort once, and
fold `imax` outward. -/
def inferPisI (eager : Bool) (lv : Nat) (io : Bool) (d : Nat) :
    Nat → Expr → Nat → Array Expr → List Level →
      CheckCM Expr
  | fuel + 1, t, k, fvs, stk => do
    match t with
    | .forallE ty body => do
      let tyo ← instListRevM ty fvs
      let tty ← inferI eager lv io (d + k) tyo
      let wtty ← whnfI eager lv (d + k) tty
      match wtty with
      | .sort u => do
        let fv ← pure (Expr.fvar (d + k) tyo)
        inferPisI eager lv io d fuel body (k + 1) (fvs.push fv)
          (u :: stk)
      | _ => throw (.invalid "expected a sort")
    | _ => inferPisLeafI eager lv io d t k fvs stk
  | 0, t, k, fvs, stk => inferPisLeafI eager lv io d t k fvs stk
termination_by f _ _ _ _ => (lv, 47, f, 0)
```
HOL4 (theorem `CL_Cached_inferPisI_def`, derived):
```
  CL_Cached_inferPisI mode (fe:CL_FEnv) eager lv io d x x1 x2 x3 x4 =
    (case (x, x1, x2, x3, x4) of
       (SUC fuel, t, k, fvs, stk) =>
           (case t of
              CL_Expr_forallE ty body =>
                  CL_StateT_bind (CL_Cached_instListRevM ty fvs 0) (\tyo.
                  CL_StateT_bind (CL_Cached_inferI mode fe eager lv io (d + k) tyo) (\tty.
                  CL_StateT_bind (CL_Cached_whnfI mode fe eager lv (d + k) tty) (\wtty.
                  case wtty of
                    CL_Expr_sort u =>
                        CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar (d + k) tyo)) (\fv.
                        CL_Cached_inferPisI mode fe eager lv io d fuel body (k + 1) (SNOC fv fvs) (u :: stk))
                  | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort")))))
            | _ => CL_Cached_inferPisLeafI mode fe eager lv io d t k fvs stk)
     | (0, t, k, fvs, stk) => CL_Cached_inferPisLeafI mode fe eager lv io d t k fvs stk)
```

## ConLeche.Cached.inferBodyI  (ConLeche/Cached/CoreC.lean:1534-1640)

Lean:
```lean
/-- Twin of `inferBody`. -/
def inferBodyI (eager : Bool) (lv : Nat) (io : Bool) : Nat → Expr → CheckCM Expr :=
  fun depth e => do
    match e with
    | .sort u => do
      let su ← pure (.succ u)
      pure (Expr.sort su)
    | .fvar idx ty =>
      if idx < depth then pure ty
      else throw (.invalid "free variable out of scope")
    | .const n us => do
      let nm ← pure n
      match fe.find? nm with
      | none => throw (unknownConstError nm)
      | some ci =>
        let cv := ci.toConstantVal
        unless us.length = cv.levelParams.length do
          throw (.invalid s!"incorrect number of universe levels for {nm}")
        constTyAtM fe n nm us
    | .lit (.natVal n) => do
      if fe.natLit then do
        -- a numeral entering the checker is bounded by `maxNatSize` too
        -- (official `infer_lit`)
        let maxNatSize ← maxNatSizeM
        if natSizeBytes n > maxNatSize then throw natNumeralTooBig
        let ni ← pure natName
        pure (Expr.const ni [])
      else throw (.invalid "Nat literal without the Nat basis declarations")
    | .lit (.strVal _) => do
      if fe.strLit then do
        let si ← pure stringName
        pure (Expr.const si [])
      else throw (.notImplemented
        "string literals before the String support declarations")
    | .forallE ty body => do
      -- Binder-telescope loop (task #72 discipline; the codomain sort
      -- is inferred).
      let tty ← inferI eager lv io depth ty
      let wtty ← whnfI eager lv depth tty
      match wtty with
      | .sort u => do
        let fv ← pure (Expr.fvar depth ty)
        let fuel ← peelFuelM
        inferPisI eager lv io depth fuel body 1 #[fv] [u]
      | _ => throw (.invalid "expected a sort")
    | .lam ty body => do
      let tty ← inferI eager lv io depth ty
      let wtty ← whnfI eager lv depth tty
      match wtty with
      | .sort _ => do
        -- Binder-telescope loop (task #72): peel the whole λ-chain,
        -- open in bulk, rebuild with `abstractRange`.
        let fv ← pure (Expr.fvar depth ty)
        let fuel ← peelFuelM
        inferLamsI eager lv io depth fuel body 1 #[fv] [ty]
      | _ => throw (.invalid "expected a sort")
    | .app _ _ => do
      -- Bulk telescope consumption (task #50): infer the spine head
      -- once and walk its Π-telescope against the whole spine.
      let h ← pure (Expr.getAppFn e)
      let args ← pure (Expr.getAppArgsC e)
      let tf ← inferI eager lv io depth h
      inferSpineI eager lv io depth tf #[] args
    | .proj sn i pe => do
      let tpe ← inferI eager lv io depth pe
      let te ← whnfI eager lv depth tpe
      match Expr.getAppFn te with
      | .const T us => do
        let Tn ← pure T
        match fe.findProj? Tn i with
        | some entry => do
          let targs ← pure (Expr.getAppArgsC te)
          -- the node names the subject type's head, at its arity
          -- (official `infer_proj`)
          unless T = sn do
            throw (.invalid "invalid projection: the node names another structure")
          unless targs.length = entry.numParams do
            throw (.invalid "projection parameter mismatch")
          if us.length = entry.levelParams.length then do
            -- the official `infer_proj` restriction, as in the spec body
            checkProjGuardI eager lv entry us
            -- the body at the arguments and the subject, as in the
            -- spec body (task #175 S1) — through the memoized,
            -- sharing-preserving `Expr` instantiations
            -- (`ProjEntry.typeAtI`; the spec's `typeAt` is a tree walk
            -- that copied the subject and the parameters — the affine
            -- frontier's out-of-memory, DESIGN.md "The affine frontier")
            pure (entry.typeAtI us targs pe)
          else throw (.notImplemented "projection without a native entry")
        | none =>
          throw (projMissError fe.find? (fe.findTable? Tn).isSome Tn sn i
            (Expr.getAppArgsC te).length)
      | _ => throw (.invalid "invalid projection: not a structure-like type, or no such field")
    | .letE ty v b => do
      -- official `infer_let`: the `let`'s type is a type, the value's
      -- type matches it, then the body with the value substituted —
      -- the ζ reduct, as Lean's kernel infers it
      let tty ← inferI eager lv io depth ty
      let _ ← ensureSortI eager lv depth tty
      let tv ← inferI eager lv io depth v
      unless ← defeqI eager lv depth tv ty do
        throw (.invalid "let value type mismatch")
      let ob ← inst1M b v
      inferI eager lv io depth ob
    | .bvar _ =>
      throw (.notImplemented "inferType beyond the supported fragment")
termination_by (lv, 48, 0, 0)
```
HOL4 (theorem `CL_Cached_inferBodyI_def`, derived):
```
  CL_Cached_inferBodyI mode (fe:CL_FEnv) eager lv io depth e =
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
     | CL_Expr_lit (CL_Literal_strVal _) =>
           (if fe.strLit then
              CL_StateT_bind (CL_StateT_pure CL_stringName) (\si. CL_StateT_pure (CL_Expr_const si []))
            else
              CL_StateT_throw
                (CL_CheckError_notImplemented
                   (CL_Str "string literals before the String support declarations")))
     | CL_Expr_forallE ty body =>
           CL_StateT_bind (CL_Cached_inferI mode fe eager lv io depth ty) (\tty.
           CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tty) (\wtty.
           case wtty of
             CL_Expr_sort u =>
                 CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth ty)) (\fv.
                 CL_StateT_bind CL_Cached_peelFuelM (\fuel.
                 CL_Cached_inferPisI mode fe eager lv io depth fuel body 1 [fv] [u]))
           | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort"))))
     | CL_Expr_lam ty body =>
           CL_StateT_bind (CL_Cached_inferI mode fe eager lv io depth ty) (\tty.
           CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tty) (\wtty.
           case wtty of
             CL_Expr_sort _ =>
                 CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth ty)) (\fv.
                 CL_StateT_bind CL_Cached_peelFuelM (\fuel.
                 CL_Cached_inferLamsI mode fe eager lv io depth fuel body 1 [fv] [ty]))
           | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort"))))
     | CL_Expr_app _ _ =>
           CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppFn e)) (\h.
           CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC e)) (\args.
           CL_StateT_bind (CL_Cached_inferI mode fe eager lv io depth h) (\tf.
           CL_Cached_inferSpineI mode fe eager lv io depth tf [] args)))
     | CL_Expr_proj sn i pe =>
           CL_StateT_bind (CL_Cached_inferI mode fe eager lv io depth pe) (\tpe.
           CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tpe) (\te.
           case CL_Expr_getAppFn te of
             CL_Expr_const TT us =>
                 CL_StateT_bind (CL_StateT_pure TT) (\Tn.
                 case CL_FEnv_findProjQ fe Tn i of
                   SOME (entry:CL_ProjEntry) =>
                       CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC te)) (\targs.
                       let xdo_jp = (\xr.
                                let xdo_jp = (\xr1.
                                         if LENGTH us = LENGTH entry.levelParams then
                                           CL_StateT_bind (CL_Cached_checkProjGuardI mode fe eager lv entry us) (\xr2.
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
           | _ =>
                 CL_StateT_throw
                   (CL_CheckError_invalid
                      (CL_Str "invalid projection: not a structure-like type, or no such field"))))
     | CL_Expr_letE ty v b =>
           CL_StateT_bind (CL_Cached_inferI mode fe eager lv io depth ty) (\tty.
           CL_StateT_bind (CL_Cached_ensureSortI mode fe eager lv depth tty) (\xx.
           CL_StateT_bind (CL_Cached_inferI mode fe eager lv io depth v) (\tv.
           CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth tv ty) (\r.
           let xdo_jp = (\xr.
                    CL_StateT_bind (CL_Cached_inst1M b v 0) (\ob.
                    CL_Cached_inferI mode fe eager lv io depth ob)) in
           if r then
             xdo_jp ()
           else
             CL_StateT_bind (CL_StateT_throw (CL_CheckError_invalid (CL_Str "let value type mismatch"))) (\xr.
             xdo_jp xr)))))
     | CL_Expr_bvar _ =>
           CL_StateT_throw (CL_CheckError_notImplemented (CL_Str "inferType beyond the supported fragment")))
```

## ConLeche.Cached.inferBodyIOI  (ConLeche/Cached/CoreC.lean:1642-1692)

Lean:
```lean
/-- **The io-grade inference body** (task #172 B4): `inferBodyI` with
the application, ∀, λ and `let` clauses changed — the spine walk is
`inferSpineIOI` (no argument check), the binder clauses are chained
(the λ's runs no domain-sort check) and the `let` clause checks
neither the type nor the value, as `inferBodyIO` does.  Every other
view dispatches to `inferBodyI`'s own clause.
Recursion grade: every inference here is the io entry point one level
down (`inferI … true`), and the clauses it shares with `inferBodyI` run
there at `io := true` — the grade propagates exactly as official's
`infer_only` does. -/
def inferBodyIOI (eager : Bool) (lv : Nat) : Nat → Expr → CheckCM Expr :=
  fun depth e => do
    match e with
    | .app _ _ => do
      let h ← pure (Expr.getAppFn e)
      let args ← pure (Expr.getAppArgsC e)
      let tf ← inferI eager lv true depth h
      inferSpineIOI eager lv depth tf #[] args
    | .forallE ty body => do
      -- the pure io ∀ clause, **chained** (deliberately not the
      -- task-#72 telescope loop: the loops are the front door's
      -- optimization, and looping the io lane would owe the whole
      -- loop-identification walk family a second, io-graded instance
      -- for a lane whose subjects are internal re-inferences —
      -- recorded in the B4 seal as a measured-need follow-up)
      let tty ← inferI eager lv true depth ty
      let wtty ← whnfI eager lv depth tty
      match wtty with
      | .sort u => do
        let fv ← pure (Expr.fvar depth ty)
        let ob ← inst1M body fv
        let bt ← inferI eager lv true (depth + 1) ob
        let v ← ensureSortI eager lv (depth + 1) bt
        let iu ← pure (.imax u v)
        pure (Expr.sort iu)
      | _ => throw (.invalid "expected a sort")
    | .lam ty body => do
      -- the pure io λ clause, chained; no domain-sort run (task #168
      -- stage 2, as in the spec)
      let fv ← pure (Expr.fvar depth ty)
      let ob ← inst1M body fv
      let bt ← inferI eager lv true (depth + 1) ob
      let bAbs ← abstract1M bt depth
      pure (Expr.forallE ty bAbs)
    | .letE _ v b => do
      -- official `infer_let` at `infer_only`: the body at its value,
      -- no check of the type or the value (task #342 R-C)
      let ob ← inst1M b v
      inferI eager lv true depth ob
    | _ => inferBodyI eager lv true depth e
termination_by (lv, 49, 0, 0)
```
HOL4 (theorem `CL_Cached_inferBodyIOI_def`, derived):
```
  CL_Cached_inferBodyIOI mode (fe:CL_FEnv) eager lv depth e =
    (case e of
       CL_Expr_app _ _ =>
           CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppFn e)) (\h.
           CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC e)) (\args.
           CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth h) (\tf.
           CL_Cached_inferSpineIOI mode fe eager lv depth tf [] args)))
     | CL_Expr_forallE ty body =>
           CL_StateT_bind (CL_Cached_inferI mode fe eager lv T depth ty) (\tty.
           CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth tty) (\wtty.
           case wtty of
             CL_Expr_sort u =>
                 CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth ty)) (\fv.
                 CL_StateT_bind (CL_Cached_inst1M body fv 0) (\ob.
                 CL_StateT_bind (CL_Cached_inferI mode fe eager lv T (depth + 1) ob) (\bt.
                 CL_StateT_bind (CL_Cached_ensureSortI mode fe eager lv (depth + 1) bt) (\v.
                 CL_StateT_bind (CL_StateT_pure (CL_Level_imax u v)) (\iu. CL_StateT_pure (CL_Expr_sort iu))))))
           | _ => CL_StateT_throw (CL_CheckError_invalid (CL_Str "expected a sort"))))
     | CL_Expr_lam ty body =>
           CL_StateT_bind (CL_StateT_pure (CL_Expr_fvar depth ty)) (\fv.
           CL_StateT_bind (CL_Cached_inst1M body fv 0) (\ob.
           CL_StateT_bind (CL_Cached_inferI mode fe eager lv T (depth + 1) ob) (\bt.
           CL_StateT_bind (CL_Cached_abstract1M bt depth) (\bAbs. CL_StateT_pure (CL_Expr_forallE ty bAbs)))))
     | CL_Expr_letE _ v b =>
           CL_StateT_bind (CL_Cached_inst1M b v 0) (\ob. CL_Cached_inferI mode fe eager lv T depth ob)
     | _ => CL_Cached_inferBodyI mode fe eager lv T depth e)
```

## ConLeche.Cached.defeqBindersInnerI  (ConLeche/Cached/CoreC.lean:1694-1703)

Lean:
```lean
/-- Twin of `defeqBindersInner`. -/
def defeqBindersInnerI (eager : Bool) (lv : Nat) (lam : Bool) (depth : Nat) (b₁ b₂ : Expr) :
    CheckCM Bool := do
  unless ← defeqI eager lv (depth + 1) b₁ b₂ do return false
  if lam && mode.verifiedChecks then do
    let t₁ ← inferI eager lv false (depth + 1) b₁
    let t₂ ← inferI eager lv false (depth + 1) b₂
    unless ← defeqI eager lv (depth + 1) t₁ t₂ do return false
  pure true
termination_by (lv, 51, 0, 0)
```
HOL4 (theorem `CL_Cached_defeqBindersInnerI_def`, derived):
```
  CL_Cached_defeqBindersInnerI mode (fe:CL_FEnv) eager lv lam depth b1 b2 =
    CL_StateT_bind (CL_Cached_defeqI mode fe eager lv (depth + 1) b1 b2) (\r.
    if r then
      let xdo_jp = (\xr. CL_StateT_pure T) in
      if lam /\ CL_CheckMode_verifiedChecks mode then
        CL_StateT_bind (CL_Cached_inferI mode fe eager lv F (depth + 1) b1) (\t1.
        CL_StateT_bind (CL_Cached_inferI mode fe eager lv F (depth + 1) b2) (\t2.
        CL_StateT_bind (CL_Cached_defeqI mode fe eager lv (depth + 1) t1 t2) (\r1.
        if r1 then xdo_jp () else CL_StateT_pure F)))
      else
        xdo_jp ()
    else
      CL_StateT_pure F)
```

## ConLeche.Cached.defeqDomainI  (ConLeche/Cached/CoreC.lean:1705-1711)

Lean:
```lean
/-- Twin of `defeqDomain`. -/
def defeqDomainI (eager : Bool) (lv : Nat) (depth : Nat) (fvs : Array Expr) (ty₁ ty₂ dom₂ : Expr) :
    CheckCM Bool :=
  if ty₁ == ty₂ then pure true else do
    let dom₁ ← instListRevM ty₁ fvs
    defeqI eager lv depth dom₁ dom₂
termination_by (lv, 52, 0, 0)
```
HOL4 (theorem `CL_Cached_defeqDomainI_def`, derived):
```
  CL_Cached_defeqDomainI mode (fe:CL_FEnv) eager lv depth fvs ty1 ty2 dom2 =
    (if ty1 = ty2 then
       CL_StateT_pure T
     else
       CL_StateT_bind (CL_Cached_instListRevM ty1 fvs 0) (\dom1.
       CL_Cached_defeqI mode fe eager lv depth dom1 dom2))
```

## ConLeche.Cached.defeqBindersI  (ConLeche/Cached/CoreC.lean:1713-1729)

Lean:
```lean
/-- Twin of `defeqBinders`: the variables so far are an `Array`,
outermost first (the spec's list reversed), so that each opening is
one `instantiateRev` walk over it. -/
def defeqBindersI (eager : Bool) (lv : Nat) (lam : Bool) :
    Nat → Nat → Array Expr → Expr → Expr → Expr → Expr → CheckCM Bool
  | fuel, depth, fvs, ty₁, body₁, ty₂, body₂ => do
    let dom₂ ← instListRevM ty₂ fvs
    unless ← defeqDomainI eager lv depth fvs ty₁ ty₂ dom₂ do return false
    let fvs' ← pure (fvs.push (Expr.fvar depth dom₂))
    match fuel, Expr.binderPair? lam body₁ body₂ with
    | fuel + 1, some (ty₁', body₁', ty₂', body₂') =>
      defeqBindersI eager lv lam fuel (depth + 1) fvs' ty₁' body₁' ty₂' body₂'
    | _, _ => do
      let b₁ ← instListRevM body₁ fvs'
      let b₂ ← instListRevM body₂ fvs'
      defeqBindersInnerI eager lv lam depth b₁ b₂
termination_by f _ _ _ _ _ _ => (lv, 53, f, 0)
```
HOL4 (theorem `CL_Cached_defeqBindersI_def`, derived):
```
  CL_Cached_defeqBindersI mode (fe:CL_FEnv) eager lv lam x x1 x2 x3 x4 x5 x6 =
    (let (fuel, depth, fvs, ty1, body1, ty2, body2) = (x, x1, x2, x3, x4, x5, x6) in
     CL_StateT_bind (CL_Cached_instListRevM ty2 fvs 0) (\dom2.
     CL_StateT_bind (CL_Cached_defeqDomainI mode fe eager lv depth fvs ty1 ty2 dom2) (\r.
     if r then
       CL_StateT_bind (CL_StateT_pure (SNOC (CL_Expr_fvar depth dom2) fvs)) (\fvs'.
       case (fuel, CL_Expr_binderPairQ lam body1 body2) of
         (SUC fuel1, SOME (ty1', (body1', (ty2', body2')))) =>
             CL_Cached_defeqBindersI mode fe eager lv lam fuel1 (depth + 1) fvs' ty1' body1' ty2' body2'
       | (_, _) =>
             CL_StateT_bind (CL_Cached_instListRevM body1 fvs' 0) (\b1.
             CL_StateT_bind (CL_Cached_instListRevM body2 fvs' 0) (\b2.
             CL_Cached_defeqBindersInnerI mode fe eager lv lam depth b1 b2)))
     else
       CL_StateT_pure F)))
```

## ConLeche.Cached.quickDefEqI  (ConLeche/Cached/CoreC.lean:1731-1747)

Lean:
```lean
/-- Twin of `quickDefEq`. -/
def quickDefEqI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM (Option Bool) :=
  if a == b then pure (some true) else
  match a, b with
  | .sort u, .sort v => do
    let ok ← liftFueled "level comparison" (← isEquivLM u v)
    pure (some ok)
  | .lit l₁, .lit l₂ => pure (some (l₁ == l₂))
  | .forallE ty₁ body₁, .forallE ty₂ body₂ => do
    let ok ← defeqBindersI eager lv false bindersFuel depth #[] ty₁ body₁ ty₂ body₂
    pure (some ok)
  | .lam ty₁ body₁, .lam ty₂ body₂ => do
    let ok ← defeqBindersI eager lv true bindersFuel depth #[] ty₁ body₁ ty₂ body₂
    pure (some ok)
  | _, _ => pure none
termination_by (lv, 54, 0, 0)
```
HOL4 (theorem `CL_Cached_quickDefEqI_def`, derived):
```
  CL_Cached_quickDefEqI mode (fe:CL_FEnv) eager lv depth a b =
    (if a = b then
       CL_StateT_pure (SOME T)
     else
       case (a, b) of
         (CL_Expr_sort u, CL_Expr_sort v) =>
             CL_StateT_bind (CL_Cached_isEquivLM u v) (\r.
             CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r) (\ok. CL_StateT_pure (SOME ok)))
       | (CL_Expr_lit l1, CL_Expr_lit l2) => CL_StateT_pure (SOME (l1 = l2))
       | (CL_Expr_forallE ty1 body1, CL_Expr_forallE ty2 body2) =>
             CL_StateT_bind (CL_Cached_defeqBindersI mode fe eager lv F CL_bindersFuel depth [] ty1 body1 ty2 body2) (\ok.
             CL_StateT_pure (SOME ok))
       | (CL_Expr_lam ty1 body1, CL_Expr_lam ty2 body2) =>
             CL_StateT_bind (CL_Cached_defeqBindersI mode fe eager lv T CL_bindersFuel depth [] ty1 body1 ty2 body2) (\ok.
             CL_StateT_pure (SOME ok))
       | (_, _) => CL_StateT_pure NONE)
```

## ConLeche.Cached.defeqOffsetI  (ConLeche/Cached/CoreC.lean:1749-1759)

Lean:
```lean
/-- Twin of `defeqOffset`. -/
def defeqOffsetI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM (Option Bool) :=
  if a.isNatZero && b.isNatZero then pure (some true) else
  if a.isLit && b.isLit then pure none else
  match a.natPred?, b.natPred? with
  | some x, some y => do
    let ok ← defeqI eager lv depth x y
    pure (some ok)
  | _, _ => pure none
termination_by (lv, 55, 0, 0)
```
HOL4 (theorem `CL_Cached_defeqOffsetI_def`, derived):
```
  CL_Cached_defeqOffsetI mode (fe:CL_FEnv) eager lv depth a b =
    (if CL_Expr_isNatZero a /\ CL_Expr_isNatZero b then
       CL_StateT_pure (SOME T)
     else if CL_Expr_isLit a /\ CL_Expr_isLit b then
       CL_StateT_pure NONE
     else
       case (CL_Expr_natPredQ a, CL_Expr_natPredQ b) of
         (SOME x, SOME y) =>
             CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth x y) (\ok. CL_StateT_pure (SOME ok))
       | (_, _) => CL_StateT_pure NONE)
```

## ConLeche.Cached.tryUnfoldProjAppI  (ConLeche/Cached/CoreC.lean:1761-1768)

Lean:
```lean
/-- Twin of `tryUnfoldProjApp`. -/
def tryUnfoldProjAppI (eager : Bool) (lv : Nat) (depth : Nat) (e : Expr) :
    CheckCM (Option Expr) :=
  if Expr.headIsProj e then do
    let e' ← whnfCoreI eager lv false depth e
    if e' == e then pure none else pure (some e')
  else pure none
termination_by (lv, 56, 0, 0)
```
HOL4 (theorem `CL_Cached_tryUnfoldProjAppI_def`, derived):
```
  CL_Cached_tryUnfoldProjAppI mode (fe:CL_FEnv) eager lv depth e =
    (if CL_Expr_headIsProj e then
       CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv F depth e) (\e'.
       if e' = e then CL_StateT_pure NONE else CL_StateT_pure (SOME e'))
     else
       CL_StateT_pure NONE)
```

## ConLeche.Cached.deltaQuickI  (ConLeche/Cached/CoreC.lean:1770-1776)

Lean:
```lean
/-- Twin of `deltaQuick`. -/
def deltaQuickI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) : CheckCM DeltaStep := do
  match ← quickDefEqI eager lv depth a b with
  | some true => pure .eq
  | some false => pure .diff
  | none => pure (.cont a b)
termination_by (lv, 57, 0, 0)
```
HOL4 (theorem `CL_Cached_deltaQuickI_def`, derived):
```
  CL_Cached_deltaQuickI mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_Cached_quickDefEqI mode fe eager lv depth a b) (\r.
    case r of
      SOME T => CL_StateT_pure CL_DeltaStep_eq
    | SOME F => CL_StateT_pure CL_DeltaStep_diff
    | NONE => CL_StateT_pure (CL_DeltaStep_cont a b))
```

## ConLeche.Cached.lazyDeltaStepI  (ConLeche/Cached/CoreC.lean:1778-1826)

Lean:
```lean
/-- Twin of `lazyDeltaStep`. -/
def lazyDeltaStepI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM DeltaStep := do
  match ← pure (unfoldableHeadC fe a), ← pure (unfoldableHeadC fe b) with
  | false, false => pure .unknown
  | true, false =>
    match ← tryUnfoldProjAppI eager lv depth b with
    | some b₂ => deltaQuickI eager lv depth a b₂
    | none =>
      match ← unfoldDefinitionI fe a with
      | some a₂ => do
        let a₃ ← whnfCoreI eager lv true depth a₂
        deltaQuickI eager lv depth a₃ b
      | none => pure .unknown
  | false, true =>
    match ← tryUnfoldProjAppI eager lv depth a with
    | some a₂ => deltaQuickI eager lv depth a₂ b
    | none =>
      match ← unfoldDefinitionI fe b with
      | some b₂ => do
        let b₃ ← whnfCoreI eager lv true depth b₂
        deltaQuickI eager lv depth a b₃
      | none => pure .unknown
  | true, true => do
    let ha ← pure (headHintC fe a)
    let hb ← pure (headHintC fe b)
    if ReducibilityHint.lt hb ha then
      match ← unfoldDefinitionI fe a with
      | some a₂ => do
        let a₃ ← whnfCoreI eager lv true depth a₂
        deltaQuickI eager lv depth a₃ b
      | none => pure .unknown
    else if ReducibilityHint.lt ha hb then
      match ← unfoldDefinitionI fe b with
      | some b₂ => do
        let b₃ ← whnfCoreI eager lv true depth b₂
        deltaQuickI eager lv depth a b₃
      | none => pure .unknown
    else if ← (if ReducibilityHint.sameRegular ha hb &&
        (← pure (sameConstHeadsC a b)) then
        defeqSpineI eager lv depth a b else pure false) then pure .eq
    else
      match ← unfoldDefinitionI fe a, ← unfoldDefinitionI fe b with
      | some a₂, some b₂ => do
        let a₃ ← whnfCoreI eager lv true depth a₂
        let b₃ ← whnfCoreI eager lv true depth b₂
        deltaQuickI eager lv depth a₃ b₃
      | _, _ => pure .unknown
termination_by (lv, 58, 0, 0)
```
HOL4 (theorem `CL_Cached_lazyDeltaStepI_def`, derived):
```
  CL_Cached_lazyDeltaStepI mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_StateT_pure (CL_Cached_unfoldableHeadC fe a)) (\r.
    CL_StateT_bind (CL_StateT_pure (CL_Cached_unfoldableHeadC fe b)) (\r1.
    case (r, r1) of
      (F, F) => CL_StateT_pure CL_DeltaStep_unknown
    | (T, F) =>
          CL_StateT_bind (CL_Cached_tryUnfoldProjAppI mode fe eager lv depth b) (\r2.
          case r2 of
            SOME b2 => CL_Cached_deltaQuickI mode fe eager lv depth a b2
          | NONE =>
                CL_StateT_bind (CL_Cached_unfoldDefinitionI fe a) (\r3.
                case r3 of
                  SOME a2 =>
                      CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv T depth a2) (\a3.
                      CL_Cached_deltaQuickI mode fe eager lv depth a3 b)
                | NONE => CL_StateT_pure CL_DeltaStep_unknown))
    | (F, T) =>
          CL_StateT_bind (CL_Cached_tryUnfoldProjAppI mode fe eager lv depth a) (\r2.
          case r2 of
            SOME a2 => CL_Cached_deltaQuickI mode fe eager lv depth a2 b
          | NONE =>
                CL_StateT_bind (CL_Cached_unfoldDefinitionI fe b) (\r3.
                case r3 of
                  SOME b2 =>
                      CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv T depth b2) (\b3.
                      CL_Cached_deltaQuickI mode fe eager lv depth a b3)
                | NONE => CL_StateT_pure CL_DeltaStep_unknown))
    | (T, T) =>
          CL_StateT_bind (CL_StateT_pure (CL_Cached_headHintC fe a)) (\(ha:CL_ReducibilityHint).
          CL_StateT_bind (CL_StateT_pure (CL_Cached_headHintC fe b)) (\(hb:CL_ReducibilityHint).
          if CL_ReducibilityHint_lt hb ha then
            CL_StateT_bind (CL_Cached_unfoldDefinitionI fe a) (\r2.
            case r2 of
              SOME a2 =>
                  CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv T depth a2) (\a3.
                  CL_Cached_deltaQuickI mode fe eager lv depth a3 b)
            | NONE => CL_StateT_pure CL_DeltaStep_unknown)
          else if CL_ReducibilityHint_lt ha hb then
            CL_StateT_bind (CL_Cached_unfoldDefinitionI fe b) (\r2.
            case r2 of
              SOME b2 =>
                  CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv T depth b2) (\b3.
                  CL_Cached_deltaQuickI mode fe eager lv depth a b3)
            | NONE => CL_StateT_pure CL_DeltaStep_unknown)
          else
            CL_StateT_bind (CL_StateT_pure (CL_Cached_sameConstHeadsC a b)) (\r2.
            CL_StateT_bind (if CL_ReducibilityHint_sameRegular ha hb /\ r2 then
                 CL_Cached_defeqSpineI mode fe eager lv depth a b
               else
                 CL_StateT_pure F) (\r3.
            if r3 then
              CL_StateT_pure CL_DeltaStep_eq
            else
              CL_StateT_bind (CL_Cached_unfoldDefinitionI fe a) (\r4.
              CL_StateT_bind (CL_Cached_unfoldDefinitionI fe b) (\r5.
              case (r4, r5) of
                (SOME a2, SOME b2) =>
                    CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv T depth a2) (\a3.
                    CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv T depth b2) (\b3.
                    CL_Cached_deltaQuickI mode fe eager lv depth a3 b3))
              | (_, _) => CL_StateT_pure CL_DeltaStep_unknown))))))))
```

## ConLeche.Cached.lazyDeltaReductionI  (ConLeche/Cached/CoreC.lean:1828-1853)

Lean:
```lean
/-- Twin of `lazyDeltaReduction`. -/
def lazyDeltaReductionI (eager : Bool) (lv : Nat) (depth : Nat) :
    Nat → Expr → Expr → CheckCM LazyRes
  | 0, _, _ => throw (.internal "fuel exhausted: defeq loop")
  | n + 1, a, b => do
    match ← defeqOffsetI eager lv depth a b with
    | some v => pure (.verdict v)
    | none =>
    -- the eager flag (task #353) folds with free variables present
    let fold ← pure (eager || (!Expr.hasFvar a && !Expr.hasFvar b))
    match ← (if fold then reduceNatI eager lv depth a else pure none) with
    | some a₂ => do
      let v ← defeqI eager lv depth a₂ b
      pure (.verdict v)
    | none =>
    match ← (if fold then reduceNatI eager lv depth b else pure none) with
    | some b₂ => do
      let v ← defeqI eager lv depth a b₂
      pure (.verdict v)
    | none =>
    match ← lazyDeltaStepI eager lv depth a b with
    | .cont a' b' => lazyDeltaReductionI eager lv depth n a' b'
    | .eq => pure (.verdict true)
    | .diff => pure (.verdict false)
    | .unknown => pure (.unknown a b)
termination_by n _ _ => (lv, 59, n, 0)
```
HOL4 (theorem `CL_Cached_lazyDeltaReductionI_def`, derived):
```
  CL_Cached_lazyDeltaReductionI mode (fe:CL_FEnv) eager lv depth x x1 x2 =
    (case (x, x1, x2) of
       (0, _, _) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: defeq loop"))
     | (SUC n, a, b) =>
           CL_StateT_bind (CL_Cached_defeqOffsetI mode fe eager lv depth a b) (\r.
           case r of
             SOME v => CL_StateT_pure (CL_LazyRes_verdict v)
           | NONE =>
                 CL_StateT_bind (CL_StateT_pure (eager \/ ~CL_Expr_hasFvar a /\ ~CL_Expr_hasFvar b)) (\fold.
                 CL_StateT_bind (if fold then CL_Cached_reduceNatI mode fe eager lv depth a else CL_StateT_pure NONE) (\r1.
                 case r1 of
                   SOME a2 =>
                       CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth a2 b) (\v.
                       CL_StateT_pure (CL_LazyRes_verdict v))
                 | NONE =>
                       CL_StateT_bind (if fold then
                            CL_Cached_reduceNatI mode fe eager lv depth b
                          else
                            CL_StateT_pure NONE) (\r2.
                       case r2 of
                         SOME b2 =>
                             CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth a b2) (\v.
                             CL_StateT_pure (CL_LazyRes_verdict v))
                       | NONE =>
                             CL_StateT_bind (CL_Cached_lazyDeltaStepI mode fe eager lv depth a b) (\r3.
                             case r3 of
                               CL_DeltaStep_cont a' b' =>
                                   CL_Cached_lazyDeltaReductionI mode fe eager lv depth n a' b'
                             | CL_DeltaStep_eq => CL_StateT_pure (CL_LazyRes_verdict T)
                             | CL_DeltaStep_diff => CL_StateT_pure (CL_LazyRes_verdict F)
                             | CL_DeltaStep_unknown => CL_StateT_pure (CL_LazyRes_unknown a b)))))))
```

## ConLeche.Cached.lazyDeltaProjReductionI  (ConLeche/Cached/CoreC.lean:1855-1870)

Lean:
```lean
/-- Twin of `lazyDeltaProjReduction`. -/
def lazyDeltaProjReductionI (eager : Bool) (lv : Nat) (depth : Nat)
    (sn : Name) (i : Nat) : Nat → Expr → Expr → CheckCM Bool
  | 0, _, _ => throw (.internal "fuel exhausted: lazy delta projection loop")
  | n + 1, a, b => do
    match ← lazyDeltaStepI eager lv depth a b with
    | .cont a' b' => lazyDeltaProjReductionI eager lv depth sn i n a' b'
    | .eq => pure true
    | .diff | .unknown =>
      match ← reduceProjCoreI eager lv depth sn i a with
      | some x =>
        match ← reduceProjCoreI eager lv depth sn i b with
        | some y => defeqI eager lv depth x y
        | none => defeqI eager lv depth a b
      | none => defeqI eager lv depth a b
termination_by n _ _ => (lv, 60, n, 0)
```
HOL4 (theorem `CL_Cached_lazyDeltaProjReductionI_def`, derived):
```
  CL_Cached_lazyDeltaProjReductionI mode (fe:CL_FEnv) eager lv depth sn i x x1 x2 =
    (case (x, x1, x2) of
       (0, _, _) =>
           CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: lazy delta projection loop"))
     | (SUC n, a, b) =>
           CL_StateT_bind (CL_Cached_lazyDeltaStepI mode fe eager lv depth a b) (\r.
           case r of
             CL_DeltaStep_cont a' b' =>
                 CL_Cached_lazyDeltaProjReductionI mode fe eager lv depth sn i n a' b'
           | CL_DeltaStep_eq => CL_StateT_pure T
           | CL_DeltaStep_diff =>
                 CL_StateT_bind (CL_Cached_reduceProjCoreI mode fe eager lv depth sn i a) (\r1.
                 case r1 of
                   SOME x3 =>
                       CL_StateT_bind (CL_Cached_reduceProjCoreI mode fe eager lv depth sn i b) (\r2.
                       case r2 of
                         SOME y => CL_Cached_defeqI mode fe eager lv depth x3 y
                       | NONE => CL_Cached_defeqI mode fe eager lv depth a b)
                 | NONE => CL_Cached_defeqI mode fe eager lv depth a b)
           | CL_DeltaStep_unknown =>
                 CL_StateT_bind (CL_Cached_reduceProjCoreI mode fe eager lv depth sn i a) (\r1.
                 case r1 of
                   SOME x3 =>
                       CL_StateT_bind (CL_Cached_reduceProjCoreI mode fe eager lv depth sn i b) (\r2.
                       case r2 of
                         SOME y => CL_Cached_defeqI mode fe eager lv depth x3 y
                       | NONE => CL_Cached_defeqI mode fe eager lv depth a b)
                 | NONE => CL_Cached_defeqI mode fe eager lv depth a b)))
```

## ConLeche.Cached.defeqProjPairI  (ConLeche/Cached/CoreC.lean:1872-1881)

Lean:
```lean
/-- Twin of `defeqProjPair`. -/
def defeqProjPairI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM Bool :=
  match a, b with
  | .proj s₁ i₁ e₁, .proj s₂ i₂ e₂ =>
    if s₁ == s₂ && i₁ == i₂ then
      lazyDeltaProjReductionI eager lv depth s₁ i₁ defeqLoopFuel e₁ e₂
    else pure false
  | _, _ => pure false
termination_by (lv, 61, 0, 0)
```
HOL4 (theorem `CL_Cached_defeqProjPairI_def`, derived):
```
  CL_Cached_defeqProjPairI mode (fe:CL_FEnv) eager lv depth a b =
    (case (a, b) of
       (CL_Expr_proj s1 i1 e1, CL_Expr_proj s2 i2 e2) =>
           (if s1 = s2 /\ i1 = i2 then
              CL_Cached_lazyDeltaProjReductionI mode fe eager lv depth s1 i1 CL_defeqLoopFuel e1 e2
            else
              CL_StateT_pure F)
     | (_, _) => CL_StateT_pure F)
```

## ConLeche.Cached.defeqStuckI  (ConLeche/Cached/CoreC.lean:1883-1931)

Lean:
```lean
/-- Twin of `defeqStuck`. -/
def defeqStuckI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) :
    CheckCM Bool :=
  match a, b with
  | .lit l, .app fO _x => do
    match l, fO with
    | .strVal s, .const cO usO =>
      if (← pure (cO == stringOfListName)) ∧ usO = [] ∧ fe.strLit then do
        let sc ← pure (strLitToConstructor s)
        defeqI eager lv depth sc b
      else stuckIrrelI eager lv depth a b
    | _, _ => stuckIrrelI eager lv depth a b
  | .app fO _x, .lit l => do
    match l, fO with
    | .strVal s, .const cO usO =>
      if (← pure (cO == stringOfListName)) ∧ usO = [] ∧ fe.strLit then do
        let sc ← pure (strLitToConstructor s)
        defeqI eager lv depth a sc
      else stuckIrrelI eager lv depth a b
    | _, _ => stuckIrrelI eager lv depth a b
  | .fvar i _, .fvar j _ =>
    if i == j then pure true
    else stuckIrrelI eager lv depth a b
  | .const n us, .const n' us' =>
    if n = n' then do
      if ← liftFueled "level comparison" (← isEquivListLM us us') then
        pure true
      else stuckIrrelI eager lv depth a b
    else stuckIrrelI eager lv depth a b
  | .app _f₁ _a₁, .app _f₂ _a₂ => do
    -- spine-wise congruence, as in the spec (official `is_def_eq_app`)
    let as₁ ← pure (Expr.getAppArgsC a)
    let as₂ ← pure (Expr.getAppArgsC b)
    if as₁.length = as₂.length then do
      let h₁ ← pure (Expr.getAppFn a)
      let h₂ ← pure (Expr.getAppFn b)
      if ← defeqI eager lv depth h₁ h₂ then do
        if ← defEqListI eager lv depth as₁ as₂ then pure true
        else stuckIrrelI eager lv depth a b
      else stuckIrrelI eager lv depth a b
    else stuckIrrelI eager lv depth a b
  | .lam ty₁ body₁, _ => do
    if ← etaCertI eager lv depth ty₁ body₁ b then pure true
    else stuckIrrelI eager lv depth a b
  | _, .lam ty₂ body₂ => do
    if ← etaCertI eager lv depth ty₂ body₂ a then pure true
    else stuckIrrelI eager lv depth a b
  | _, _ => stuckIrrelI eager lv depth a b
termination_by (lv, 62, 0, 0)
```
HOL4 (theorem `CL_Cached_defeqStuckI_def`, derived):
```
  CL_Cached_defeqStuckI mode (fe:CL_FEnv) eager lv depth a b =
    (case (a, b) of
       (CL_Expr_lit l, CL_Expr_app fO _) =>
           (case (l, fO) of
              (CL_Literal_strVal s, CL_Expr_const cO usO) =>
                  CL_StateT_bind (CL_StateT_pure (cO = CL_stringOfListName)) (\r.
                  if r /\ usO = [] /\ fe.strLit then
                    CL_StateT_bind (CL_StateT_pure (CL_strLitToConstructor s)) (\sc.
                    CL_Cached_defeqI mode fe eager lv depth sc b)
                  else
                    CL_Cached_stuckIrrelI mode fe eager lv depth a b)
            | (_, _) => CL_Cached_stuckIrrelI mode fe eager lv depth a b)
     | (CL_Expr_app fO _, CL_Expr_lit l) =>
           (case (l, fO) of
              (CL_Literal_strVal s, CL_Expr_const cO usO) =>
                  CL_StateT_bind (CL_StateT_pure (cO = CL_stringOfListName)) (\r.
                  if r /\ usO = [] /\ fe.strLit then
                    CL_StateT_bind (CL_StateT_pure (CL_strLitToConstructor s)) (\sc.
                    CL_Cached_defeqI mode fe eager lv depth a sc)
                  else
                    CL_Cached_stuckIrrelI mode fe eager lv depth a b)
            | (_, _) => CL_Cached_stuckIrrelI mode fe eager lv depth a b)
     | (CL_Expr_fvar i _, CL_Expr_fvar j _) =>
           (if i = j then CL_StateT_pure T else CL_Cached_stuckIrrelI mode fe eager lv depth a b)
     | (CL_Expr_const n us, CL_Expr_const n' us') =>
           (if n = n' then
              CL_StateT_bind (CL_Cached_isEquivListLM us us') (\r.
              CL_StateT_bind (CL_liftFueled (CL_Str "level comparison") r) (\r1.
              if r1 then CL_StateT_pure T else CL_Cached_stuckIrrelI mode fe eager lv depth a b))
            else
              CL_Cached_stuckIrrelI mode fe eager lv depth a b)
     | (CL_Expr_app _ _, CL_Expr_app _ _) =>
           CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC a)) (\as1.
           CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppArgsC b)) (\as2.
           if LENGTH as1 = LENGTH as2 then
             CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppFn a)) (\h1.
             CL_StateT_bind (CL_StateT_pure (CL_Expr_getAppFn b)) (\h2.
             CL_StateT_bind (CL_Cached_defeqI mode fe eager lv depth h1 h2) (\r.
             if r then
               CL_StateT_bind (CL_Cached_defEqListI mode fe eager lv depth as1 as2) (\r1.
               if r1 then CL_StateT_pure T else CL_Cached_stuckIrrelI mode fe eager lv depth a b)
             else
               CL_Cached_stuckIrrelI mode fe eager lv depth a b)))
           else
             CL_Cached_stuckIrrelI mode fe eager lv depth a b))
     | (CL_Expr_lam ty1 body1, _) =>
           CL_StateT_bind (CL_Cached_etaCertI mode fe eager lv depth ty1 body1 b) (\r.
           if r then CL_StateT_pure T else CL_Cached_stuckIrrelI mode fe eager lv depth a b)
     | (_, CL_Expr_lam ty2 body2) =>
           CL_StateT_bind (CL_Cached_etaCertI mode fe eager lv depth ty2 body2 a) (\r.
           if r then CL_StateT_pure T else CL_Cached_stuckIrrelI mode fe eager lv depth a b)
     | (_, _) => CL_Cached_stuckIrrelI mode fe eager lv depth a b)
```

## ConLeche.Cached.defeqLazyI  (ConLeche/Cached/CoreC.lean:1933-1955)

Lean:
```lean
/-- Twin of `defeqLazy`. -/
def defeqLazyI (eager : Bool) (lv : Nat) (depth : Nat) (a b : Expr) : CheckCM Bool := do
  match ← quickDefEqI eager lv depth a b with
  | some v => pure v
  | none =>
  -- task #333: proof irrelevance before any head normalization
  if ← propIrrelI eager lv depth a b then pure true else
  let a' ← whnfCoreI eager lv true depth a
  let b' ← whnfCoreI eager lv true depth b
  match ← quickDefEqI eager lv depth a' b' with
  | some v => pure v
  | none =>
  match ← lazyDeltaReductionI eager lv depth defeqLoopFuel a' b' with
  | .verdict v => pure v
  | .unknown a₁ b₁ =>
  if ← defeqProjPairI eager lv depth a₁ b₁ then pure true else
  if !(Expr.headIsProj a₁) && !(Expr.headIsProj b₁) then
    defeqStuckI eager lv depth a₁ b₁ else
  let a₂ ← whnfCoreI eager lv false depth a₁
  let b₂ ← whnfCoreI eager lv false depth b₁
  if a₂ == a₁ && b₂ == b₁ then defeqStuckI eager lv depth a₁ b₁
  else defeqI eager lv depth a₂ b₂
termination_by (lv, 63, 0, 0)
```
HOL4 (theorem `CL_Cached_defeqLazyI_def`, derived):
```
  CL_Cached_defeqLazyI mode (fe:CL_FEnv) eager lv depth a b =
    CL_StateT_bind (CL_Cached_quickDefEqI mode fe eager lv depth a b) (\r.
    case r of
      SOME v => CL_StateT_pure v
    | NONE =>
          CL_StateT_bind (CL_Cached_propIrrelI mode fe eager lv depth a b) (\r1.
          if r1 then
            CL_StateT_pure T
          else
            CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv T depth a) (\a'.
            CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv T depth b) (\b'.
            CL_StateT_bind (CL_Cached_quickDefEqI mode fe eager lv depth a' b') (\r2.
            case r2 of
              SOME v => CL_StateT_pure v
            | NONE =>
                  CL_StateT_bind (CL_Cached_lazyDeltaReductionI mode fe eager lv depth CL_defeqLoopFuel a' b') (\r3.
                  case r3 of
                    CL_LazyRes_verdict v => CL_StateT_pure v
                  | CL_LazyRes_unknown a1 b1 =>
                        CL_StateT_bind (CL_Cached_defeqProjPairI mode fe eager lv depth a1 b1) (\r4.
                        if r4 then
                          CL_StateT_pure T
                        else if ~CL_Expr_headIsProj a1 /\ ~CL_Expr_headIsProj b1 then
                          CL_Cached_defeqStuckI mode fe eager lv depth a1 b1
                        else
                          CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv F depth a1) (\a2.
                          CL_StateT_bind (CL_Cached_whnfCoreI mode fe eager lv F depth b1) (\b2.
                          if a2 = a1 /\ b2 = b1 then
                            CL_Cached_defeqStuckI mode fe eager lv depth a1 b1
                          else
                            CL_Cached_defeqI mode fe eager lv depth a2 b2)))))))))
```

## ConLeche.Cached.defeqBodyI  (ConLeche/Cached/CoreC.lean:1957-1977)

Lean:
```lean
/-- Twin of `defeqBody`. -/
def defeqBodyI (eager : Bool) (lv : Nat) : Nat → Expr → Expr → CheckCM Bool :=
  fun depth a b => do
    if a == b then pure true else
    match ctorTargetForC fe eager a b with
    | some c =>
      let w ← whnfI eager lv depth a
      match ctorHeadAgainstC fe c w with
      | some true => defeqLazyI eager lv depth w b
      | some false => pure false
      | none => defeqLazyI eager lv depth a b
    | none =>
    match ctorTargetForC fe eager b a with
    | some c =>
      let w ← whnfI eager lv depth b
      match ctorHeadAgainstC fe c w with
      | some true => defeqLazyI eager lv depth a w
      | some false => pure false
      | none => defeqLazyI eager lv depth a b
    | none => defeqLazyI eager lv depth a b
termination_by (lv, 64, 0, 0)
```
HOL4 (theorem `CL_Cached_defeqBodyI_def`, derived):
```
  CL_Cached_defeqBodyI mode (fe:CL_FEnv) eager lv depth a b =
    (if a = b then
       CL_StateT_pure T
     else
       case CL_Cached_ctorTargetForC fe eager a b of
         SOME c =>
             CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth a) (\w.
             case CL_Cached_ctorHeadAgainstC fe c w of
               SOME T => CL_Cached_defeqLazyI mode fe eager lv depth w b
             | SOME F => CL_StateT_pure F
             | NONE => CL_Cached_defeqLazyI mode fe eager lv depth a b)
       | NONE =>
             (case CL_Cached_ctorTargetForC fe eager b a of
                SOME c =>
                    CL_StateT_bind (CL_Cached_whnfI mode fe eager lv depth b) (\w.
                    case CL_Cached_ctorHeadAgainstC fe c w of
                      SOME T => CL_Cached_defeqLazyI mode fe eager lv depth a w
                    | SOME F => CL_StateT_pure F
                    | NONE => CL_Cached_defeqLazyI mode fe eager lv depth a b)
              | NONE => CL_Cached_defeqLazyI mode fe eager lv depth a b))
```

## ConLeche.Cached.whnfCoreI  (ConLeche/Cached/CoreC.lean:1979-1984)

Lean:
```lean
/-- **The whnfCore entry point** at knot level `lv`: the loop, which
looks its terms up in the mode's memo (`whnfCoreLoopI`). -/
def whnfCoreI (eager : Bool) : Nat → Bool → Nat → Expr → CheckCM Expr
  | 0, _, _, _ => throw (.internal "fuel exhausted: whnfCore")
  | lv + 1, c, d, e => whnfCoreBodyI eager lv c d e
termination_by lv _ _ _ => (lv, 0, 0, 0)
```
HOL4 (theorem `CL_Cached_whnfCoreI_def`, derived):
```
  CL_Cached_whnfCoreI mode (fe:CL_FEnv) eager x x1 x2 x3 =
    (case (x, x1, x2, x3) of
       (0, _, _, _) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: whnfCore"))
     | (SUC lv, c, d, e) => CL_Cached_whnfCoreBodyI mode fe eager lv c d e)
```

## ConLeche.Cached.whnfI  (ConLeche/Cached/CoreC.lean:1986-1995)

Lean:
```lean
/-- **The whnf entry point**; its easy cases (`whnfEasy`) return before
the memo, as official: each computed literal would otherwise become a
`lit ↦ lit` entry (task #549: 14.5 GB of keys on CFSG's C20). -/
def whnfI (eager : Bool) : Nat → Nat → Expr → CheckCM Expr
  | 0, _, _ => throw (.internal "fuel exhausted: whnf")
  | lv + 1, d, e =>
    if whnfEasy e then pure e
    else memoEI (·.whnfC) (fun st mp => { st with whnfC := mp })
      (fun d e => whnfBodyI eager lv d e) d e
termination_by lv _ _ => (lv, 0, 0, 0)
```
HOL4 (theorem `CL_Cached_whnfI_def`, derived):
```
  CL_Cached_whnfI mode (fe:CL_FEnv) eager x x1 x2 =
    (case (x, x1, x2) of
       (0, _, _) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: whnf"))
     | (SUC lv, d, e) =>
           (if CL_Cached_whnfEasy e then
              CL_StateT_pure e
            else
              CL_Cached_memoEI (\(x3:CL_Cached_CState). x3.whnfC)
                (\(st:CL_Cached_CState) mp.
                   (<| constTyAt := st.constTyAt ; constValAt := st.constValAt ; ruleBodyAt := st.ruleBodyAt ; whnfCoreC := st.whnfCoreC ; whnfCoreCheapC := st.whnfCoreCheapC ; whnfC := mp ; inferC := st.inferC ; inferIOC := st.inferIOC ; defeqC := st.defeqC ; lsimpC := st.lsimpC ; lnzC := st.lnzC ; eqvC := st.eqvC ; instC := st.instC ; eagerMemos := st.eagerMemos ; maxNatSize := st.maxNatSize |> : CL_Cached_CState))
                (\d1 e1. CL_Cached_whnfBodyI mode fe eager lv d1 e1)
                d
                e))
```

## ConLeche.Cached.inferI  (ConLeche/Cached/CoreC.lean:1997-2010)

Lean:
```lean
/-- **The inference entry point**, at the full grade (`io := false`) or
at the io grade (`io := true`, task #170 / #172 B4, task #346:
official's `infer_only`).  The io body runs under its OWN memo
(`CState.inferIOC` — the task-#170 memo ruling: a hit in the io memo
never serves a full-infer query). -/
def inferI (eager : Bool) : Nat → Bool → Nat → Expr → CheckCM Expr
  | 0, _, _, _ => throw (.internal "fuel exhausted: infer")
  | lv + 1, io, d, e =>
    if io then
      memoEI (·.inferIOC) (fun st mp => { st with inferIOC := mp })
        (fun d e => inferBodyIOI eager lv d e) d e
    else memoEI (·.inferC) (fun st mp => { st with inferC := mp })
      (fun d e => inferBodyI eager lv false d e) d e
termination_by lv _ _ _ => (lv, 0, 0, 0)
```
HOL4 (theorem `CL_Cached_inferI_def`, derived):
```
  CL_Cached_inferI mode (fe:CL_FEnv) eager x x1 x2 x3 =
    (case (x, x1, x2, x3) of
       (0, _, _, _) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: infer"))
     | (SUC lv, io, d, e) =>
           (if io then
              CL_Cached_memoEI (\(x4:CL_Cached_CState). x4.inferIOC)
                (\(st:CL_Cached_CState) mp.
                   (<| constTyAt := st.constTyAt ; constValAt := st.constValAt ; ruleBodyAt := st.ruleBodyAt ; whnfCoreC := st.whnfCoreC ; whnfCoreCheapC := st.whnfCoreCheapC ; whnfC := st.whnfC ; inferC := st.inferC ; inferIOC := mp ; defeqC := st.defeqC ; lsimpC := st.lsimpC ; lnzC := st.lnzC ; eqvC := st.eqvC ; instC := st.instC ; eagerMemos := st.eagerMemos ; maxNatSize := st.maxNatSize |> : CL_Cached_CState))
                (\d1 e1. CL_Cached_inferBodyIOI mode fe eager lv d1 e1)
                d
                e
            else
              CL_Cached_memoEI (\(x4:CL_Cached_CState). x4.inferC)
                (\(st:CL_Cached_CState) mp.
                   (<| constTyAt := st.constTyAt ; constValAt := st.constValAt ; ruleBodyAt := st.ruleBodyAt ; whnfCoreC := st.whnfCoreC ; whnfCoreCheapC := st.whnfCoreCheapC ; whnfC := st.whnfC ; inferC := mp ; inferIOC := st.inferIOC ; defeqC := st.defeqC ; lsimpC := st.lsimpC ; lnzC := st.lnzC ; eqvC := st.eqvC ; instC := st.instC ; eagerMemos := st.eagerMemos ; maxNatSize := st.maxNatSize |> : CL_Cached_CState))
                (\d1 e1. CL_Cached_inferBodyI mode fe eager lv F d1 e1)
                d
                e))
```

## ConLeche.Cached.defeqI  (ConLeche/Cached/CoreC.lean:2012-2016)

Lean:
```lean
/-- **The definitional-equality entry point**, in the tower `eager`. -/
def defeqI (eager : Bool) : Nat → Nat → Expr → Expr → CheckCM Bool
  | 0, _, _, _ => throw (.internal "fuel exhausted: defeq")
  | lv + 1, d, a, b => memoBI (fun d a b => defeqBodyI eager lv d a b) d a b
termination_by lv _ _ _ => (lv, 0, 0, 0)
```
HOL4 (theorem `CL_Cached_defeqI_def`, derived):
```
  CL_Cached_defeqI mode (fe:CL_FEnv) eager x x1 x2 x3 =
    (case (x, x1, x2, x3) of
       (0, _, _, _) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: defeq"))
     | (SUC lv, d, a, b) =>
           CL_Cached_memoBI (\d1 a1 b1. CL_Cached_defeqBodyI mode fe eager lv d1 a1 b1) d a b)
```

## ConLeche.Cached.defeqEI  (ConLeche/Cached/CoreC.lean:2018-2026)

Lean:
```lean
/-- **The eager entry point** (task #353): the comparison in the eager
tower — the bodies at `eager := true` one level down — on its own memos,
kept in the state between eager comparisons (`withEagerMemos`, task #361:
an eager entry never serves a plain query). -/
def defeqEI (eager : Bool) : Nat → Nat → Expr → Expr → CheckCM Bool
  | 0, _, _, _ => throw (.internal "fuel exhausted: defeq")
  | lv + 1, d, a, b =>
    withEagerMemos eager (memoBI (fun d a b => defeqBodyI true lv d a b) d a b)
termination_by lv _ _ _ => (lv, 0, 0, 0)
```
HOL4 (theorem `CL_Cached_defeqEI_def`, derived):
```
  CL_Cached_defeqEI mode (fe:CL_FEnv) eager x x1 x2 x3 =
    (case (x, x1, x2, x3) of
       (0, _, _, _) => CL_StateT_throw (CL_CheckError_internal (CL_Str "fuel exhausted: defeq"))
     | (SUC lv, d, a, b) =>
           CL_Cached_withEagerMemos eager
             (CL_Cached_memoBI (\d1 a1 b1. CL_Cached_defeqBodyI mode fe T lv d1 a1 b1) d a b))
```
