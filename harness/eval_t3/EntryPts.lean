open ConLeche ConLeche.Cached

/-! Entry points of the checker's mutual block (whnfI, whnfCoreI, inferI, ensureSortI, defeqI, defeqEI) on small hand-made terms over a small hand-made
    environment (axioms, defs of every reducibility hint, a theorem, proofs for proof irrelevance), at fuel 2^62 and at small fuels.  Oracle: the real
    Lean functions run in `CheckCM` from a fresh `CState`; only the value (or the exact error) is compared (the memo tables differ in representation). -/

def nm (s : String) : Name := .str .anonymous s
def cst (s : String) : Expr := .const (nm s) []
def cv (s : String) (ty : Expr) : ConstantVal := { name := nm s, levelParams := [], type := ty }
def A : Expr := cst "A"
def B : Expr := cst "B"
def P : Expr := cst "P"
def ax (s : String) (ty : Expr) : ConstantInfo := .axiomInfo (cv s ty)
def epEnv : Env :=
  { consts :=
      [ .thmInfo (cv "th" P)
      , .defnInfo (cv "Aalias" (.sort (.succ .zero))) A .abbrev
      , .defnInfo (cv "constA" (.forallE A (.forallE B A))) (.lam A (.lam B (.bvar 1))) (.regular 2)
      , .defnInfo (cv "idA" (.forallE A A)) (.lam A (.bvar 0)) (.regular 1)
      , .defnInfo (cv "opq" A) (cst "a") .opaque
      , ax "q" P, ax "p" P, ax "b" B, ax "a" A, ax "P" (.sort .zero), ax "B" (.sort (.succ .zero)), ax "A" (.sort (.succ .zero)) ]
    tables := [] }

def aA := cst "a"
def bB := cst "b"
def idA := cst "idA"
def constA := cst "constA"
def u : Level := .param (nm "u")

/-- terms: well typed, ill typed, reducible -/
def terms : List Expr :=
  [ .sort .zero, .sort (.succ .zero), .sort (.max .zero (.succ .zero)), .sort (.imax (.succ .zero) .zero), A, aA, P, cst "p", cst "th",
    .app idA aA, .app (.app constA aA) bB, .app (cst "Aalias") aA, cst "Aalias", .lam A (.bvar 0), .lam A (.app idA (.bvar 0)),
    .forallE A B, .forallE A P, .forallE P A, .forallE A (.forallE (.bvar 0) (.sort .zero)),
    .letE A aA (.bvar 0), .letE A aA (.app idA (.bvar 0)), .app (.lam A (.bvar 0)) aA, .app (.lam A (.app idA (.bvar 0))) aA,
    .app (.lam (.sort .zero) (.bvar 0)) P, cst "opq", .app idA (cst "opq"),
    .app aA aA, cst "zzz", .bvar 0, .lam aA (.bvar 0), .app idA bB, .forallE aA A, .lit (.natVal 3), .lit (.strVal "s"),
    .proj (nm "A") 0 aA, .const (nm "A") [.zero], .app (.app (.lam A (.lam B (.bvar 1))) aA) bB, .lam A (.lam B (.app (.app constA (.bvar 1)) (.bvar 0))),
    .app (.app constA aA) (.app (.app constA bB) bB) ]

def fuels : List Nat := [4611686018427387904, 0, 1, 3]

def st0 : CState := { maxNatSize := maxNatSizeDefault }

instance : Sx CheckError := ⟨fun _ e => match e with
  | .notImplemented s => par ["notImplemented", qstr s] | .invalid s => par ["invalid", qstr s] | .internal s => par ["internal", qstr s]⟩

def resS {α} [Sx α] (r : Except CheckError α) : String :=
  match r with | .ok a => par ["ok", sx ({} : Pool) a] | .error e => par ["error", sx ({} : Pool) e]

def fe : String := par ["mkfenv", sxEnvRaw {} epEnv]
def FE : FEnv := mkFEnv epEnv
def sxx (e : Expr) : String := sx ({} : Pool) e
def modeS : String := "verified"

def epCases : List (String × List String × String) := Id.run do
  let mut out : List (String × List String × String) := []
  for eager in [false, true] do
    for lv in fuels do
      let eg := sx ({} : Pool) eager
      let lvS := toString lv
      -- term-only entry points
      let ts := if lv == fuels.head! then terms else terms.take 12
      for e in ts do
        for d in [0, 2] do
          if lv == fuels.head! || d == 0 then
            out := out ++ [("CL_EvalWrap_whnfI", [modeS, fe, eg, lvS, toString d, sxx e], resS ((whnfI .verified FE eager lv d e).run' st0))]
            out := out ++ [("CL_EvalWrap_ensureSortI", [modeS, fe, eg, lvS, toString d, sxx e], resS ((ensureSortI .verified FE eager lv d e).run' st0))]
            for io in [false, true] do
              out := out ++ [("CL_EvalWrap_inferI", [modeS, fe, eg, lvS, sx ({} : Pool) io, toString d, sxx e], resS ((inferI .verified FE eager lv io d e).run' st0))]
            for cheap in [false, true] do
              out := out ++ [("CL_EvalWrap_whnfCoreI", [modeS, fe, eg, lvS, sx ({} : Pool) cheap, toString d, sxx e], resS ((whnfCoreI .verified FE eager lv cheap d e).run' st0))]
      -- pairs
      if lv == fuels.head! || lv == 3 then
        let tl := terms.take 40
        for e1 in tl do
          for e2 in (tl.filter fun x => x != e1).take 40 do
            if (hash e1 + hash e2) % 7 == 0 || e1 == aA || e2 == aA then
              out := out ++ [("CL_EvalWrap_defeqI", [modeS, fe, eg, lvS, "0", sxx e1, sxx e2], resS ((defeqI .verified FE eager lv 0 e1 e2).run' st0))]
              out := out ++ [("CL_EvalWrap_defeqEI", [modeS, fe, eg, lvS, "0", sxx e1, sxx e2], resS ((defeqEI .verified FE eager lv 0 e1 e2).run' st0))]
  return out

/-! ## Added cases: β through `betaPeelI`, level comparisons through `isEquivLM`

The cases above stay as they are (same terms, same environment, same 420-line sample per function).  They do not notice three one-line
mutations of the block (`mutate.py`, mutations 9-11), for these reasons:
* `betaPeelI`'s own recursive call is reached only by a λ with ≥ 2 binders applied to ≥ 2 arguments (`whnfAppI` peels the first binder);
  stepping the spine index by 2 there is invisible unless ≥ 3 arguments are present, because `instantiateRevRange` clamps its upper bound
  to the number of arguments.  No term above has a spine of 3 arguments.
* `betaPeelI`'s `mkAppRange` (the arguments left over) runs only when a λ has fewer binders than arguments: no such term above.
* `isEquivLM`'s `l == r` test is taken by the cases above (a probe answering `none` there changes 32 of the 420 old `defeqI` lines), but
  only as `isEquivLM zero zero` for the proof side (`p`, `th`) of a pair whose other side is not a proof or does not infer: `proofIrrelI`'s
  and `propIrrelI`'s `okA && okB` is then false, or an error follows, whatever the test answers.  Where the answer would matter the test is
  not reached: every constant above has no level parameters (`isEquivListLM [] []` never calls it), two sorts with equal levels are caught
  by `a == b` before it, and two proofs are answered by the syntactic readers (`isProofFast`) first.
The terms below over-apply and exactly apply λs of 1-3 binders to 2-4 arguments, compare constants at level lists that agree syntactically
in one component and only semantically in the other, and compare proofs whose type is a β-redex (`(fun X : Prop => X) P`: unknown to the
syntactic readers, so `propIrrelI`/`proofIrrelI` infer `Sort 0` and ask `isEquivLM zero zero`).  They run over `epEnv2` (`epEnv` plus 7
constants) and are appended after the old lines of each golden file. -/

def lw : Level := .param (nm "v")
def l1 : Level := .succ .zero
def S0 : Expr := .sort .zero
def S1 : Expr := .sort l1
def S2 : Expr := .sort (.succ l1)
def cstL (s : String) (us : List Level) : Expr := .const (nm s) us
def ap2 (f x y : Expr) : Expr := .app (.app f x) y
def ap3 (f x y z : Expr) : Expr := .app (.app (.app f x) y) z
def AA : Expr := .forallE A A
def ABA : Expr := .forallE A (.forallE B A)
/-- `(fun X : Prop => X) P`: a proposition whose sort the syntactic readers (`typeSortPW`) do not see -/
def TP : Expr := .app (.lam S0 (.bvar 0)) P

def epEnv2 : Env :=
  { consts :=
      [ ax "g3" (ap3 (.lam S1 (.lam S1 (.lam S1 (.forallE (.bvar 2) (.bvar 1))))) A B B)     -- g3 : (fun X Y Z => X → Z) A B B
      , ax "pr2" TP, ax "pr1" TP
      , .defnInfo { name := nm "idU", levelParams := [nm "u"], type := .forallE (.sort u) (.forallE (.bvar 0) (.bvar 1)) }
          (.lam (.sort u) (.lam (.bvar 0) (.bvar 0))) (.regular 1)
      , .axiomInfo { name := nm "C2", levelParams := [nm "u", nm "v"], type := .forallE (.sort u) (.sort (.max u lw)) }
      , ax "f3" (.forallE A (.forallE B (.forallE A A))), ax "a2" A ] ++ epEnv.consts
    tables := [] }

def a2 := cst "a2"
def lamK : Expr := .lam A (.lam B (.bvar 1))
/-- 2 binders, 3 arguments: `(fun (g : A → A) (x : A) => g) idA a a2 ↦ idA a2` -/
def over23 : Expr := ap3 (.lam AA (.lam A (.bvar 1))) idA aA a2
/-- 3 binders, 3 arguments: `(fun x y z => f3 x y z) a b a2 ↦ f3 a b a2` -/
def exact3 : Expr := ap3 (.lam A (.lam B (.lam A (ap3 (cst "f3") (.bvar 2) (.bvar 1) (.bvar 0))))) aA bB a2
/-- 1 binder, 3 arguments: `(fun h => h) constA a b ↦ constA a b` -/
def over13 : Expr := ap3 (.lam ABA (.bvar 0)) constA aA bB
/-- 1 binder, 2 arguments -/
def over12 : Expr := ap2 (.lam AA (.bvar 0)) idA aA
/-- 3 binders, 2 arguments: `↦ fun z => a` -/
def under32 : Expr := ap2 (.lam A (.lam B (.lam A (.bvar 2)))) aA bB
/-- the reduct is a β-redex again: `(fun h => h) (fun x y => x) a b ↦ (fun x y => x) a b ↦ a` -/
def nestedHead : Expr := ap3 (.lam ABA (.bvar 0)) lamK aA bB
/-- ζ in the head, then β -/
def letHead : Expr := ap2 (.letE ABA lamK (.bvar 0)) aA bB
/-- 2 binders, 4 arguments: `(fun h x => h) constA a2 a b ↦ constA a b` -/
def over24 : Expr := .app (ap3 (.lam ABA (.lam A (.bvar 1))) constA a2 aA) bB
/-- types: `(fun (X : Sort 2) (Y Z : Sort 1) => Z) (Sort 1) (Sort 0) A ↦ A`, and `=> Y`: `↦ Sort 0` -/
def ty3 : Expr := ap3 (.lam S2 (.lam S1 (.lam S1 (.bvar 0)))) S1 S0 A
def sort3 : Expr := ap3 (.lam S2 (.lam S1 (.lam S1 (.bvar 1)))) S1 S0 A
/-- `(fun F => F) (fun X => X) A ↦ (fun X => X) A ↦ A`, and with `fun X => Sort 1`: `↦ Sort 1` -/
def tyOver : Expr := ap2 (.lam (.forallE S1 S1) (.bvar 0)) (.lam S1 (.bvar 0)) A
def sortOver : Expr := ap2 (.lam (.forallE S1 S2) (.bvar 0)) (.lam S1 S1) A
def c2 (x y : Level) : Expr := cstL "C2" [x, y]
def muv : Level := .max u lw
def mvu : Level := .max lw u
def iuv : Level := .imax u lw
def idU (l : Level) (x : Expr) : Expr := ap2 (cstL "idU" [l]) A x
def hT (i : Nat) : Expr := .fvar i TP
/-- β under binders, on free variables: `fun x y z => (fun p q r => f3 p q r) x y z`, η-equal to `f3` -/
def etaBeta3 : Expr :=
  .lam A (.lam B (.lam A (ap3 (.lam A (.lam B (.lam A (ap3 (cst "f3") (.bvar 2) (.bvar 1) (.bvar 0))))) (.bvar 2) (.bvar 1) (.bvar 0))))

/-- the first 12 also run at the small fuels 2, 3, 4 (`whnfCoreI` of a β-redex needs 2, `whnfI` 3) -/
def terms2 : List Expr :=
  [ over23, exact3, over13, over12, under32, nestedHead, letHead, over24,
    ty3, sort3, tyOver, sortOver,
    .app (.lam ty3 (.bvar 0)) aA, .app (.lam tyOver (.bvar 0)) aA, .app (cst "g3") aA, cst "g3",   -- inference has to β-reduce a type
    c2 u muv, .app (c2 l1 muv) A, cstL "C2" [u], cstL "idU" [u], idU l1 aA, idU l1 (.app idA aA), idU (.succ l1) aA,
    .sort muv, .sort iuv, .forallE (.sort muv) (.sort u),
    hT 0, cst "pr1", .letE P (cst "p") (.bvar 0), .app (.lam P (.bvar 0)) (cst "p"), .fvar 0 A, .fvar 1 P, .app (.fvar 0 AA) aA,
    etaBeta3 ]

/-- pairs for `defeqI`/`defeqEI`: (depth, a, b); all run at fuel 2^62 and 3, the first 12 also at 2, 4, 5 -/
def pairs2 : List (Nat × Expr × Expr) :=
  [ -- β: the two sides are equal exactly when the peel substitutes the right arguments and keeps the rest of the spine
    (0, over23, a2), (0, over23, aA), (0, exact3, ap3 (cst "f3") aA bB a2), (0, exact3, ap3 (cst "f3") a2 bB aA),
    (0, over13, aA), (0, over24, aA), (0, ty3, A), (0, sortOver, S1),
    -- levels: `isEquivLM` on a syntactically equal pair, then on a pair equal only after `simplify`
    (0, c2 u muv, c2 u mvu), (0, .app (c2 l1 muv) A, .app (c2 l1 mvu) A), (0, cst "pr1", cst "pr2"), (0, idU l1 aA, idU l1 (.app idA aA)),
    -- β, the rest
    (0, a2, over23), (0, over13, a2), (0, over12, aA), (0, over12, a2), (0, under32, .lam A aA), (0, under32, .lam A a2),
    (0, nestedHead, aA), (0, nestedHead, a2), (0, letHead, aA), (0, letHead, a2), (0, over24, a2), (0, over13, over24), (0, over23, over24),
    (0, over23, .app (.lam A (.bvar 0)) a2), (0, ty3, B), (0, A, ty3), (0, sort3, S0), (0, sort3, S1), (0, tyOver, A), (0, tyOver, B),
    (0, sortOver, S2),
    -- constants at level lists
    (0, c2 muv (.succ u), c2 mvu (.succ u)), (0, c2 u lw, c2 u u), (0, c2 u lw, c2 lw lw), (0, c2 (.succ u) iuv, c2 (.succ u) iuv),
    (0, c2 iuv .zero, c2 iuv (.imax lw .zero)), (0, c2 iuv .zero, c2 iuv l1), (0, .app (c2 l1 muv) A, .app (c2 l1 iuv) A),
    (0, .app (c2 l1 muv) A, .app (c2 l1 muv) B),
    -- a universe-polymorphic definition: the spine comparison (`defeqSpineI`) and what follows when its levels differ
    (0, idU (.max l1 .zero) aA, idU l1 aA), (0, idU (.succ l1) aA, idU l1 a2), (0, idU (.succ l1) aA, idU l1 aA), (0, idU l1 aA, aA),
    (0, idU l1 aA, .app idA a2),
    -- sorts (never the `l == r` test: equal sorts are equal terms)
    (0, .sort muv, .sort mvu), (0, .sort iuv, .sort muv), (0, .sort (.succ muv), .sort (.max (.succ u) (.succ lw))),
    (0, .sort (.imax u .zero), S0), (0, .sort (.imax u (.succ lw)), .sort (.max u (.succ lw))), (0, .sort u, .sort lw),
    (0, .sort (.max u u), .sort u), (0, .sort (.succ u), .sort (.succ lw)), (0, .sort (.max u (.succ u)), .sort (.succ u)),
    (0, .sort (.succ u), .sort (.succ u)), (0, .forallE (.sort muv) (.sort u), .forallE (.sort mvu) (.sort u)),
    (0, .lam (.sort muv) (.bvar 0), .lam (.sort mvu) (.bvar 0)),
    -- proofs the syntactic readers do not recognise, free variables
    (2, hT 0, hT 1), (0, hT 0, hT 1), (2, hT 0, cst "p"), (2, hT 0, .fvar 1 A), (0, cst "pr1", cst "p"), (0, cst "pr1", aA),
    (0, .letE P (cst "p") (.bvar 0), cst "q"), (0, .app (.lam P (.bvar 0)) (cst "p"), cst "q"), (2, .fvar 0 A, .fvar 1 A),
    (2, .fvar 0 P, .fvar 1 P), (2, .app (.fvar 0 AA) aA, .app (.fvar 0 AA) (.app idA aA)), (2, .app (.fvar 0 AA) aA, .app (.fvar 1 AA) aA),
    -- β under binders (the arguments are the binders' free variables), with η
    (0, etaBeta3, cst "f3"), (0, cst "f3", etaBeta3), (0, etaBeta3, .lam A (.lam B (.lam A (ap3 (cst "f3") (.bvar 0) (.bvar 1) (.bvar 2))))),
    (0, lamK, .lam A (.lam B (ap2 constA (.bvar 1) (.bvar 0)))) ]

def fe2 : String := par ["mkfenv", sxEnvRaw {} epEnv2]
def FE2 : FEnv := mkFEnv epEnv2

def epCases2 : List (String × List String × String) := Id.run do
  let mut out : List (String × List String × String) := []
  let big := fuels.head!
  let bS (b : Bool) : String := sx ({} : Pool) b
  -- term-only entry points: (eager, fuel, depth, terms)
  let runs : List (Bool × Nat × Nat × List Expr) :=
    [(false, big, 0, terms2), (false, big, 2, terms2), (true, big, 0, terms2.take 16),
     (false, 2, 0, terms2.take 12), (false, 3, 0, terms2.take 12), (false, 4, 0, terms2.take 12)]
  for (eager, lv, d, ts) in runs do
    for e in ts do
      let pre := [modeS, fe2, bS eager, toString lv]
      out := out ++ [("CL_EvalWrap_whnfI", pre ++ [toString d, sxx e], resS ((whnfI .verified FE2 eager lv d e).run' st0))]
      out := out ++ [("CL_EvalWrap_ensureSortI", pre ++ [toString d, sxx e], resS ((ensureSortI .verified FE2 eager lv d e).run' st0))]
      for io in [false, true] do
        out := out ++ [("CL_EvalWrap_inferI", pre ++ [bS io, toString d, sxx e], resS ((inferI .verified FE2 eager lv io d e).run' st0))]
      for cheap in [false, true] do
        out := out ++ [("CL_EvalWrap_whnfCoreI", pre ++ [bS cheap, toString d, sxx e], resS ((whnfCoreI .verified FE2 eager lv cheap d e).run' st0))]
  -- pairs: (eager, fuel, pairs)
  let pruns : List (Bool × Nat × List (Nat × Expr × Expr)) :=
    [(false, big, pairs2), (true, big, pairs2), (false, 3, pairs2), (false, 2, pairs2.take 12), (false, 4, pairs2.take 12),
     (false, 5, pairs2.take 12)]
  for (eager, lv, ps) in pruns do
    for (d, e1, e2) in ps do
      let args := [modeS, fe2, bS eager, toString lv, toString d, sxx e1, sxx e2]
      out := out ++ [("CL_EvalWrap_defeqI", args, resS ((defeqI .verified FE2 eager lv d e1 e2).run' st0))]
      out := out ++ [("CL_EvalWrap_defeqEI", args, resS ((defeqEI .verified FE2 eager lv d e1 e2).run' st0))]
  return out

/-- the lines of each function, in order of first appearance -/
def groupLines (cs : List (String × List String × String)) : Array String × Std.HashMap String (Array String) := Id.run do
  let mut byFn : Std.HashMap String (Array String) := {}
  let mut order : Array String := #[]
  for (fn, a, r) in cs do
    let line := "\t".intercalate (fn :: a ++ [r])
    match byFn.get? fn with
    | none => byFn := byFn.insert fn #[line]; order := order.push fn
    | some xs => byFn := byFn.insert fn (xs.push line)
  return (order, byFn)

def main (args : List String) : IO Unit := do
  let dir := args.getD 0 "golden_ep"
  IO.FS.createDirAll dir
  let (order, byFn) := groupLines epCases
  let (_, byFn2) := groupLines epCases2
  for fn in order do
    -- the old sample (420 lines of the old cases, as before), then every added case
    let old := stridel ((byFn.get? fn).getD #[]).toList 420
    let added := ((byFn2.get? fn).getD #[]).toList
    IO.FS.writeFile (dir ++ "/" ++ fn ++ ".tsv") ("\n".intercalate (old ++ added) ++ "\n")
    IO.println s!"{fn}: old={old.length} added={added.length}"
  IO.FS.writeFile (dir ++ "/pool.tsv") "\n"
  IO.println s!"cases={epCases.length} added={epCases2.length}"
