/-! Cases of the evaluation harness (assembled after Head.lean and Fixtures.lean by regen.sh).  Every `cN "Fn" f args` records the HOL call `Fn args`
    and Lean's value `f args` (as an S-expression); see Head.lean. -/
open Fragment

/-! ## decidable forms of the quantified predicates (test-side only) -/
instance decGetElem {α} (l : List α) (P : Nat → α → Prop) [∀ i a, Decidable (P i a)] :
    Decidable (∀ i f, l[i]? = some f → P i f) :=
  decidable_of_iff (∀ (i : Nat) (h : i < l.length), P i l[i]) (by
    constructor
    · intro h i f hf
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hf
      exact h i hlt
    · intro h i hi
      exact h i _ (List.getElem?_eq_getElem hi))

instance (env : Env) (ps : List Name) (k : Nat) (e : Expr) : Decidable (Expr.Scoped env ps k e) := by
  unfold Expr.Scoped; exact inferInstance
instance (S : IndSpec) (env : Env) (k : Nat) (f : Field) : Decidable (S.fieldScoped env k f) := by
  cases f <;> simp only [IndSpec.fieldScoped] <;> exact inferInstance
instance (earlier : List Field) (f : Field) : Decidable (IndSpec.fieldNoRecDep earlier f) := by
  cases f <;> simp only [IndSpec.fieldNoRecDep] <;> exact inferInstance
instance (o : Option Expr) : Decidable (∃ ℓ : Level, o = some (Expr.sort ℓ)) :=
  match o with
  | some (.sort ℓ) => isTrue ⟨ℓ, rfl⟩
  | none => isFalse (by rintro ⟨ℓ, h⟩; cases h)
  | some (.bvar _) => isFalse (by rintro ⟨ℓ, h⟩; cases h)
  | some (.const _ _) => isFalse (by rintro ⟨ℓ, h⟩; cases h)
  | some (.app _ _) => isFalse (by rintro ⟨ℓ, h⟩; cases h)
  | some (.lam _ _) => isFalse (by rintro ⟨ℓ, h⟩; cases h)
  | some (.pi _ _) => isFalse (by rintro ⟨ℓ, h⟩; cases h)
  | some (.letE _ _ _) => isFalse (by rintro ⟨ℓ, h⟩; cases h)
/-- the field clause of `NestInfo.Positive`, verbatim -/
def PosField (N : NestInfo) (c : CtorSpec) (i : Nat) : Field → Prop
  | Field.ordinary A => A = Expr.bvar (N.memberVar (c.fields.length - 1 - i)) ∨
        (A.usesVar (N.memberVar (c.fields.length - 1 - i)) = false ∧
          ∀ i' f', c.fields[i']? = some f' → i < i' →
            N.isMember (c.fields.length - 1 - i') f' = true → A.usesVar (i' - i - 1) = false)
  | Field.reflexive tele es => tele = [] ∧ es = []
  | Field.container => False
instance (N : NestInfo) (c : CtorSpec) (i : Nat) (f : Field) : Decidable (PosField N c i f) := by
  cases f <;> simp only [PosField] <;> exact inferInstance
instance (N : NestInfo) : Decidable N.Positive := by
  unfold NestInfo.Positive
  change Decidable (_ ∧ _ ∧ _ ∧ _ ∧ ∀ c ∈ N.K.ctors, c.idx = [] ∧ ∀ i f, c.fields[i]? = some f → PosField N c i f)
  exact inferInstance
instance (S : IndSpec) (env : Env) : Decidable (S.NestScoped env) := by
  unfold IndSpec.NestScoped; exact inferInstance
instance (S : IndSpec) (env : Env) : Decidable (S.Scoped env) := by
  unfold IndSpec.Scoped; exact inferInstance
instance (ds : List Decl) (n : Name) (ci : ConstInfo) : Decidable (constantsOf ds n ci) := by
  unfold constantsOf; exact inferInstance

/-- a toy level oracle (the laws `le_iff`, `eq_iff` are not needed to evaluate): `le` compares at the valuation 0, `eq` is syntactic. -/
instance toyOracle : LevelOracle where
  le a b := decide (Level.eval (fun _ => 0) a ≤ Level.eval (fun _ => 0) b)
  eq a b := decide (a = b)
  le_iff := sorry
  eq_iff := sorry
def loH : String := "<| le := (\\a b. Level_eval (\\n. 0) a <= Level_eval (\\n. 0) b); eq := (\\a b. a = b) |>"

instance (S : IndSpec) (v : Level) : Decidable (S.FieldBound v) := by unfold IndSpec.FieldBound; exact inferInstance
instance (S : IndSpec) : Decidable S.NeverProp := by unfold IndSpec.NeverProp; exact inferInstance
instance (S : IndSpec) (v : Level) (i : Nat) (idx : List Expr) : Decidable (S.SubsingletonField v i idx) := by
  unfold IndSpec.SubsingletonField; exact inferInstance

/-- a toy model of the set-theory class on `Nat`: only the operations are used by the evaluated definitions, the laws are not. -/
instance toySet : SetLib Nat where
  Mem a b := a % 3 = b % 3
  sep a _ := 1000 + a
  pt := 7
  one := 8
  univ n := 50 + n
  graph f a := 7 * a + f 0 + 3 * f 1
  piSet a f := 5 * a + f 0 + 2 * f 1
  app a b := 3 * a + b + 1
  ext := sorry
  mem_sep := sorry
  mem_one := sorry
  mem_univ_zero := sorry
  univ_mem_succ := sorry
  univ_mono := sorry
  app_pt := sorry
  app_graph := sorry
  graph_ne_pt := sorry
  graph_congr := sorry
  piSet_congr := sorry
  graph_mem_piSet := sorry
  app_mem_piSet := sorry
  graph_app_eq := sorry
  graph_dom_unique := sorry
  piSet_mem_univ := sorry
  sep_mem_univ := sorry
  pt_not_mem_univ_zero := sorry
  pt_subsingleton := sorry
  graph_not_mem_pt := sorry
def toyH : String := "<| Mem := (\\a b. a MOD 3 = b MOD 3); sep := (\\a P. 1000 + a); pt := 7; one := 8; univv := (\\n. 50 + n); graph := (\\f a. 7 * a + f 0 + 3 * f 1); piSet := (\\a f. 5 * a + f 0 + 2 * f 1); app := (\\a b. 3 * a + b + 1); upair := (\\a b. a + b); sUnion := (\\a. a); power := (\\a. a); image := (\\f a. f a); nat := (\\n. n); omega := 0; tuple := (\\l. 0); tag := (\\n a. a) |>"

instance : Inhabited Level := ⟨.zero⟩
instance : Inhabited Expr := ⟨.bvar 0⟩
/-! ## random terms -/
partial def genLevel (d : Nat) (s : Nat) : Level × Nat :=
  if d == 0 then
    let (r, s) := rnd s 5
    (if r == 0 then .zero else if r == 1 then .param "u" else if r == 2 then .param "v" else if r == 3 then .succ .zero else .param "w", s)
  else
    let (r, s) := rnd s 6
    if r == 0 then let (a, s) := genLevel (d - 1) s; (.succ a, s)
    else if r == 1 then let (a, s) := genLevel (d - 1) s; let (b, s) := genLevel (d - 1) s; (.max a b, s)
    else if r == 2 then let (a, s) := genLevel (d - 1) s; let (b, s) := genLevel (d - 1) s; (.imax a b, s)
    else genLevel 0 s
partial def genLevels (n : Nat) (s : Nat) : List Level × Nat :=
  if n == 0 then ([], s) else
  let (r, s) := rnd s 3; let (l, s) := genLevel r s; let (ls, s) := genLevels (n - 1) s; (l :: ls, s)
partial def genExpr (d : Nat) (s : Nat) : Expr × Nat :=
  if d == 0 then
    let (r, s) := rnd s 4
    if r == 0 then let (i, s) := rnd s 5; (.bvar i, s)
    else if r == 1 then let (l, s) := genLevel 1 s; (.sort l, s)
    else let (c, s) := rnd s 3; let (n, s) := rnd s 3; let (ls, s) := genLevels n s; (.const (["N", "L", "c"].getD c "N") ls, s)
  else
    let (r, s) := rnd s 7
    if r == 0 || r == 5 then let (a, s) := genExpr (d - 1) s; let (b, s) := genExpr (d - 1) s; (.app a b, s)
    else if r == 1 then let (a, s) := genExpr (d - 1) s; let (b, s) := genExpr (d - 1) s; (.lam a b, s)
    else if r == 2 || r == 3 then let (a, s) := genExpr (d - 1) s; let (b, s) := genExpr (d - 1) s; (.pi a b, s)
    else if r == 4 then let (a, s) := genExpr (d - 1) s; let (b, s) := genExpr (d - 1) s; let (c, s) := genExpr (d - 1) s; (.letE a b c, s)
    else genExpr 0 s
def genList {α} (g : Nat → (α × Nat)) (n : Nat) (s : Nat) : List α :=
  match n with
  | 0 => []
  | n + 1 => let (x, s) := g s; x :: genList g n s
def randExprs (n : Nat) (seed : Nat) : List Expr :=
  (List.range n).map fun i => (genExpr (1 + i % 4) (lcg (seed + 7919 * i))).1
def randLevels (n : Nat) (seed : Nat) : List Level :=
  (List.range n).map fun i => (genLevel (i % 4) (lcg (seed + 104729 * i))).1

/-! ## hand-made blocks for the branches no test covers (see docs/EVAL_REPORT.md) -/
def nat0 : Expr := .const "Nat" []
def ty1 : Expr := .sort (.succ .zero)
/-- `Pr (A B : Type) : Type`, `mk (a : A) (b : B) (c : Nat)` -/
def prB : IndBase := ⟨"Pr", [], [ty1, ty1], [], .succ .zero,
  [⟨"mk", [.ordinary nat0, .ordinary (.bvar 1), .ordinary (.bvar 1)], []⟩], "Pr.rec", true, "u"⟩
/-- `Pr' (B A : Type)`, `mk (b : B) (a : A) (n : Nat)` : nested position is the second parameter -/
def prB' : IndBase := ⟨"Pr'", [], [ty1, ty1], [], .succ .zero,
  [⟨"mk", [.ordinary nat0, .ordinary (.bvar 0), .ordinary (.bvar 2)], []⟩], "Pr'.rec", true, "u"⟩
/-- `T (α : Type) : Type`, `node (x : α) (c : Pr (T α) Nat)` -/
def hT0 : IndSpec := ⟨⟨"T", [], [ty1], [], .succ .zero, [⟨"node", [.container, .ordinary (.bvar 0)], []⟩], "T.rec", true, "u"⟩,
  some ⟨prB, [], [nat0], 0, [], "T.rec_1"⟩⟩
def hT1 : IndSpec := ⟨⟨"T", [], [ty1], [], .succ .zero, [⟨"node", [.container, .ordinary (.bvar 0)], []⟩], "T.rec", true, "u"⟩,
  some ⟨prB', [], [nat0], 1, [], "T.rec_1"⟩⟩
/-- indexed block nesting with a non-empty index spine, a reflexive field after the container field -/
def hT2 : IndSpec := ⟨⟨"T", ["v"], [ty1], [nat0], .succ (.param "v"),
  [⟨"node", [.reflexive [nat0] [.bvar 0], .container, .ordinary (.bvar 0)], [.const "Nat.zero" []]⟩,
   ⟨"leaf", [], [.const "Nat.zero" []]⟩], "T.rec", false, "u"⟩,
  some ⟨prB, [], [nat0], 0, [.const "Nat.zero" []], "T.rec_1"⟩⟩
/-- a container field with no class (the field's domain is read through a missing class), and an unreachable catch-all -/
def hT3 : IndSpec := ⟨⟨"U", [], [], [], .zero, [⟨"c", [.container, .ordinary nat0], []⟩], "U.rec", true, "u"⟩, none⟩
/-- a block whose K-parameter fields are classified non-members: container two params, args = 2 -/
def hT4 : IndSpec := ⟨⟨"T", [], [ty1, ty1, ty1], [], .succ .zero, [⟨"node", [.container, .ordinary (.bvar 2)], []⟩], "T.rec", true, "u"⟩,
  some ⟨prB, [], [.bvar 1], 0, [], "T.rec_1"⟩⟩
/-- nested occurrence with a non-closed index expression (`idx = [bvar 0]`), container field after an ordinary one -/
def hT5 : IndSpec := ⟨⟨"T", [], [ty1], [nat0], .succ .zero, [⟨"node", [.container, .ordinary (.bvar 0), .container], [.bvar 1]⟩], "T.rec", true, "u"⟩,
  some ⟨prB, [], [nat0], 0, [.bvar 0], "T.rec_1"⟩⟩
def handSpecs : List (String × IndSpec) :=
  [("hand:Pr", prB.spec), ("hand:Pr'", prB'.spec), ("hand:T/Pr,p=0,args=[Nat]", hT0), ("hand:T/Pr',p=1,args=[Nat]", hT1),
   ("hand:T/Pr,idx!=[],refl+container", hT2), ("hand:U/container without class", hT3), ("hand:T/Pr,args=[bvar]", hT4), ("hand:T/Pr,idx=[bvar 0]", hT5)]

/-! ## the cases -/
def ln := List.range

def allSpecs : List (String × IndSpec) :=
  Fixtures.all.filterMap fun (l, ds) => match ds.getLast? with | some (.ind S) => some (l, S) | _ => none

def main' : M Unit := do
  let fixtures := Fixtures.all
  -- ---------- inputs ----------
  let lvls : List Level := [.zero, .succ .zero, .param "u", .max (.param "u") (.param "v"), .imax (.param "u") .zero,
    .imax .zero (.param "v"), .succ (.max (.succ .zero) (.param "w")), .imax (.param "u") (.succ (.param "v"))] ++ randLevels 24 11
  let nameLists : List (List Name) := [[], ["u"], ["u", "v"], ["v", "u", "w"], ["u", "u"]]
  let lvLists : List (List Level) := [[], [.zero], [.succ .zero, .param "w"], [.param "v", .zero, .succ (.param "u")], [.max (.param "w") .zero, .succ .zero]]
  let ex0 : List Expr := [.bvar 0, .bvar 3, .sort .zero, .sort (.param "u"), nat0, .const "L" [.param "u", .zero],
    .app (.bvar 0) (.bvar 1), .lam ty1 (.bvar 0), .lam (.bvar 0) (.app (.bvar 1) (.bvar 0)), .pi ty1 (.pi (.bvar 0) (.app (.bvar 1) (.bvar 0))),
    .pi nat0 (.pi (.bvar 0) (.pi (.bvar 1) (.app (.app (.bvar 4) (.bvar 1)) (.bvar 0)))),
    .letE ty1 nat0 (.app (.bvar 0) (.bvar 2)), .letE (.bvar 0) (.bvar 1) (.pi (.bvar 0) (.bvar 3)),
    .app (.app (.const "Eq" [.succ .zero]) (.bvar 0)) (.bvar 1), .pi (.sort (.param "v")) (.sort (.param "v"))]
  -- stored types / rule right-hand sides of the fixtures' environments, and their open bodies
  let strip : Expr → Nat → Expr := fun e n => (List.range n).foldl (fun e _ => match e with | .pi _ B => B | .lam _ b => b | e => e) e
  let mut stored : List Expr := []
  for (_, ds) in fixtures do
    let E := applyAll ds Env.empty
    for (_, ci) in E.consts do
      stored := stored ++ [ci.type] ++ (match ci.kind with
        | .recursor _ _ _ _ rs => rs.map (·.rhs) | .defn v => [v] | _ => [])
  let stored' := (stored.filter fun e => (hl e).length < 2500)
  let storedOpen := stored'.map (strip · 3)
  let exAll : List Expr := ex0 ++ randExprs 60 5 ++ (stored'.take 90) ++ ((storedOpen.take 60))
  let exSmall : List Expr := ex0 ++ randExprs 18 99
  let exP ← (exAll.zipIdx).mapM fun (e, i) => pool s!"e{i}" e
  let exSP := exP.take (ex0.length) ++ (exP.drop ex0.length).take 18
  let ns : List Nat := [0, 1, 2, 3]
  let tele : List (List Expr) := [[], [.bvar 0], [nat0, .bvar 0], [ty1, .bvar 0, .sort (.param "v")], [.bvar 2, .bvar 0, nat0, .bvar 1]]
  -- ---------- Frag_Prelude (against Lean core) ----------
  for o in [(none : Option Nat), some 3] do
    for d in [0, 9] do c2 "Option_getD" (fun (o : Option Nat) (d : Nat) => o.getD d) o d
  for l in [([] : List Nat), [4, 5, 6]] do
    for i in [0, 2, 3] do c3 "List_getD" (fun (l : List Nat) (i : Nat) (d : Nat) => l.getD i d) l i 9
  for l in [([] : List Nat), [4, 5, 6], [1, 2, 3, 4, 5]] do
    cx "List_filterMap" s!"List_filterMap (\\n. if n MOD 2 = 0 then SOME (n + 1) else NONE) {hl l}"
      (l.filterMap fun n => if n % 2 == 0 then some (n + 1) else none)
  -- ---------- Level ----------
  for a in ns do for b in ns do c2 "Level_imaxNat" Level.imaxNat a b
  for ps in nameLists do for ls in lvLists do for n in ["u", "v", "w", "x"] do
    c3 "valOf" (fun (ps : List Name) (ls : List Nat) (n : Name) => valOf ps ls n) ps (ls.map (·.eval (fun _ => 1))) n
    c3 "Level_lookupLevel" Level.lookupLevel ps ls n
  for l in lvls do
    for (ps, ns') in [(["u", "v"], [1, 2]), ([], []), (["w", "u"], [3])] do
      cx "Level_eval" s!"Level_eval (valOf {hl ps} {hl ns'}) {hl l}" (l.eval (valOf ps ns'))
    for ps in nameLists.take 4 do for ls in lvLists do
      c3 "Level_subst" Level.subst ps ls l
    for ps in nameLists do c2 "Level_paramsIn" Level.paramsIn ps l
  for xs in lvLists do for ys in lvLists do
    cx "Level_eqList" s!"Level_eqList {loH} {hl xs} {hl ys}" (Level.eqList xs ys)
  -- ---------- Syntax ----------
  for e in exP do
    for (n, k) in [(0, 0), (2, 0), (1, 1), (3, 2)] do c3 "Expr_liftN" (fun n e k => Expr.liftN n e k) n e k
    for k in [0, 1, 2] do c3 "Expr_inst" (fun e a k => Expr.inst e a k) e (Expr.bvar 5) k
    for k in [0, 1] do c3 "Expr_inst" (fun e a k => Expr.inst e a k) e (Expr.app (.const "N" []) (.bvar 0)) k
    for (ps, ls) in [(["u", "v"], [Level.succ (.param "w"), .max (.param "v") .zero]), (["u"], [Level.zero, .zero]), ([], [Level.zero]), (["v", "u"], [Level.succ .zero])] do
      c3 "Expr_instL" Expr.instL ps ls e
    c1 "Expr_piCount" Expr.piCount e
    c1 "Expr_piConcl" Expr.piConcl e
    c1 "Expr_head" Expr.head e
    c1 "Expr_args" Expr.args e
    c1 "Expr_headVarQ" Expr.headVar? e
    c1 "Expr_motivePos" Expr.motivePos e
    for q in [0, 1, 3] do c2 "Expr_piDomQ" Expr.piDom? e q
    for (n, m) in [(6, 1), (9, 2), (0, 0), (3, 1)] do c3 "minorsOf" minorsOf e n m
    for k in [0, 1, 2, 5] do c2 "Expr_closedAt" Expr.closedAt k e
    c1 "Expr_consts" Expr.consts e
    for ps in nameLists.take 4 do c2 "Expr_lparamsIn" Expr.lparamsIn ps e
    for i in [0, 1, 3] do c2 "Expr_usesVar" Expr.usesVar i e
    for n in ns do c2 "Expr_hasPis" Expr.hasPis e n
  let argLists : List (List Expr) := [[], [.bvar 0], [.bvar 0, nat0], [.bvar 0, nat0, .bvar 3], [.sort .zero, .const "c" [], .bvar 1, .bvar 2, .bvar 0]]
  for e in exP do
    for as in argLists do
      c2 "Expr_mkAppN" Expr.mkAppN e as
      c2 "Expr_piDomains" Expr.piDomains e as
      c2 "Expr_piResidual" Expr.piResidual e as
      c2 "Expr_instChain" Expr.instChain e as
      for k in [0, 1, 3] do c3 "Expr_instChainAt" Expr.instChainAt e as k
  for t in tele do for e in exSP do
    c2 "Expr_mkPis" Expr.mkPis t e
    c2 "Expr_mkLams" Expr.mkLams t e
  for a in ns do for b in ns do c2 "Expr_varsAt" Expr.varsAt a b
  for t in tele do
    cx "Expr_liftCtx" s!"Expr_liftCtx (\\k e. Expr_liftN 2 e k) {hl t}" (Expr.liftCtx (fun k e => e.liftN 2 k) t)
    cx "Expr_liftCtx" s!"Expr_liftCtx (\\k e. Expr_inst e (Expr_bvar 7) k) {hl t}" (Expr.liftCtx (fun k e => e.inst (.bvar 7) k) t)
  for e in exSP do for p in [(3, 1, 2, 4, 1), (0, 0, 0, 0, 0), (2, 2, 1, 0, 3), (1, 3, 0, 2, 2)] do
    c6 "Expr_atCtx" Expr.atCtx p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 e
  -- ---------- Environments, declarations ----------
  let mut envs : List (String × List Decl × Env) := []
  for (l, ds) in fixtures do envs := envs ++ [(l, ds, applyAll ds Env.empty)]
  let handDecls : List Decl := [.defn "d" ⟨["v"], .pi (.sort (.param "v")) (.sort (.param "v")), .defn (.lam (.sort (.param "v")) (.bvar 0))⟩,
    .thm "t" ⟨[], .pi (.sort .zero) (.pi (.bvar 0) (.bvar 1)), .assumed⟩ (.lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))),
    .hole "h" ["w"] (.sort (.param "w")), .hole "h" [] nat0]
  let envEmpty ← pool "Eempty" Env.empty
  c0 "Env_empty" Env.empty
  let mut envP : List (String × List Decl × P Env) := []
  let mut kk := 0
  for (l, ds, E) in envs do
    let p ← pool s!"E{kk}" E
    envP := envP ++ [(l, ds, p)]
    let dp ← pool s!"D{kk}" ds
    cx "Decl_apply(fold)" s!"FOLDL (\\E d. Decl_apply d E) Env_empty {hl dp}" E
    cx "Decl_stores(map)" s!"MAP Decl_stores {hl dp}" (ds.map Decl.stores)
    cx "echo(Decl list)" (hl dp) ds
    cx "echo(Env)" (hl p) E
    kk := kk + 1
  let allEnvs : List (P Env) := envEmpty :: envP.map (·.2.2)
  let mut dcount := 0
  for d in handDecls ++ (fixtures.flatMap (·.2)).take 60 do
    let dp ← pool s!"d{dcount}" d
    dcount := dcount + 1
    c1 "Decl_stores" Decl.stores dp
    for E in (allEnvs.take 3) do c2 "Decl_apply" Decl.apply dp E
  for E in allEnvs.take 5 do
    for n in ["Nat", "N", "L", "Eq", "x", "T"] do
      c2 "Env_findQ" Env.find? E n
    for ci in [ConstInfo.mk ["u"] nat0 .assumed, ⟨[], ty1, .defn nat0⟩] do
      c3 "Env_add" Env.add E "Nat" ci
      c3 "Env_add" Env.add E "zz" ci
  let kinds : List ConstKind := [.assumed, .defn nat0, .ctor "I" 1 2, .recursor 1 2 3 4 [], .induct 0 0 [] (hT3)]
  for kd in kinds do
    c1 "ConstKind_valueQ" ConstKind.value? kd
    c1 "ConstInfo_valueQ" ConstInfo.value? (ConstInfo.mk [] nat0 kd)
  -- ---------- specifications ----------
  let specs := allSpecs ++ handSpecs
  let specP ← (specs.zipIdx).mapM fun ((l, S), i) => pool s!"S{i}" S
  -- the environment each spec is meant for: its fixture's declarations before it (K and the constants it mentions), and the whole fixture
  let fixSpec := fixtures.filter fun (_, ds) => match ds.getLast? with | some (.ind _) => true | _ => false
  let mut specEnvs : List (List (P Env)) := []
  let mut ei := 0
  for (_, ds) in fixSpec do
    let pre ← pool s!"Epre{ei}" (applyAll ds.dropLast Env.empty)
    let full ← pool s!"Efull{ei}" (applyAll ds Env.empty)
    specEnvs := specEnvs ++ [[envEmpty, pre, full]]
    ei := ei + 1
  let handEnv ← pool "Ehand" (applyAll [Decl.hole "Nat" [] ty1, .hole "Nat.zero" [] nat0, .ind prB.spec, .ind prB'.spec] Env.empty)
  for _ in handSpecs do specEnvs := specEnvs ++ [[envEmpty, handEnv]]
  let specN : List (P IndSpec × NestInfo) := (specP.zip specs).filterMap fun (p, (_, S)) => S.nest.map (p, ·)
  let nestP ← (specN.zipIdx).mapM fun ((p, N), i) => pool s!"N{i}" N
  let foreignN := nestP.take 1
  let allN : List (P IndSpec × P NestInfo) := (specN.zip nestP).map fun ((p, _), n) => (p, n)
  let ctorsOf (S : IndSpec) := S.ctors.take 3
  let allFields : List Field := (specs.flatMap fun (_, S) => S.ctors.flatMap (·.fields)).eraseDups
  let fieldsP := allFields.take 40
  let ctorP : List (P IndSpec × CtorSpec) := (specP.zip specs).flatMap fun (p, (_, S)) => (ctorsOf S).map (p, ·)
  for (p, Es) in specP.zip specEnvs do
    c1 "IndSpec_nP" IndSpec.nP p
    c1 "IndSpec_nI" IndSpec.nI p
    c1 "IndSpec_n" IndSpec.n p
    c1 "IndSpec_lvls" IndSpec.lvls p
    c1 "IndSpec_ell" IndSpec.ℓ p
    c1 "IndSpec_recLparams" IndSpec.recLparams p
    c1 "IndSpec_recLvls" IndSpec.recLvls p
    c1 "IndSpec_indType" IndSpec.indType p
    c1 "IndSpec_isK" IndSpec.isK p
    c1 "IndSpec_motiveTy" IndSpec.motiveTy p
    c1 "IndSpec_minorsCtx" IndSpec.minorsCtx p
    c1 "IndSpec_recType" IndSpec.recType p
    c1 "IndSpec_rules" IndSpec.rules p
    c1 "IndSpec_indInfo" IndSpec.indInfo p
    c1 "IndSpec_recInfo" IndSpec.recInfo p
    c1 "IndSpec_minorsCtxN" IndSpec.minorsCtxN p
    for E in Es do
      c2 "IndSpec_envInd" IndSpec.envInd p E
      c2 "IndSpec_envCtors" IndSpec.envCtors p E
      c2 "IndSpec_install" IndSpec.install p E
    for n in ns do
      c2 "IndSpec_indicesAt" IndSpec.indicesAt p n
      c2 "IndSpec_famVars" IndSpec.famVars p n
      for xs in [([] : List Expr), [.bvar 0], [nat0, .bvar 1]] do c3 "IndSpec_famAt" IndSpec.famAt p n xs
    for n in [0, 2] do for f in fieldsP.take 30 do c3 "IndSpec_fieldDom" IndSpec.fieldDom p n f
    for fs in [([] : List Field)] ++ [fieldsP.take 2, fieldsP.take 3, (fieldsP.drop 4).take 3] do c2 "IndSpec_fieldCtx" IndSpec.fieldCtx p fs
    -- predicates: scope
    for E in Es do
      cp "IndSpec_Scoped" (par ["IndSpec_Scoped", hl p, hl E]) (IndSpec.Scoped p.v E.v)
      cp "IndSpec_NestScoped" (par ["IndSpec_NestScoped", hl p, hl E]) (IndSpec.NestScoped p.v E.v)
      for n in [0, 1] do for f in fieldsP.take 8 do
        cp "IndSpec_fieldScoped" (par ["IndSpec_fieldScoped", hl p, hl E, hl n, hl f]) (IndSpec.fieldScoped p.v E.v n f)
    cp "IndSpec_NeverProp" (par ["IndSpec_NeverProp", loH, hl p]) (IndSpec.NeverProp p.v)
    for v in lvls.take 6 do
      cp "IndSpec_FieldBound" (par ["IndSpec_FieldBound", loH, hl p, hl v]) (IndSpec.FieldBound p.v v)
      for (i, idx) in [(0, ([] : List Expr)), (1, [Expr.bvar 1]), (0, [Expr.bvar 0, nat0])] do
        cp "IndSpec_SubsingletonField" (par ["IndSpec_SubsingletonField", loH, hl p, hl v, hl i, hl idx]) (IndSpec.SubsingletonField p.v v i idx)
  for (p, c) in ctorP do
    c2 "IndSpec_ctorType" IndSpec.ctorType p c
    c2 "IndSpec_ruleCtx" IndSpec.ruleCtx p c
    c2 "IndSpec_ruleBodyTy" IndSpec.ruleBodyTy p c
    c2 "IndSpec_ruleType" IndSpec.ruleType p c
    c2 "IndSpec_ctorInfo" IndSpec.ctorInfo p c
    for n in [0, 1, 2] do
      c3 "IndSpec_fieldCtxAt" IndSpec.fieldCtxAt p c n
      c3 "IndSpec_minorTy" IndSpec.minorTy p c n
      c3 "IndSpec_minorTyN" IndSpec.minorTyN p c n
      c3 "IndSpec_ruleRhs" IndSpec.ruleRhs p c n
  for c in (ctorP.map (·.2)).eraseDups.take 14 do
    c1 "CtorSpec_recFields" CtorSpec.recFields c
    for n in [0, 1, 3] do
      c2 "IndSpec_ihCtxAt" IndSpec.ihCtxAt c n
      c2 "IndSpec_ihCtx" IndSpec.ihCtx c n
  for p in specP.take 10 do
    for c in ((ctorP.filter (·.1.name == p.name)).map (·.2)).take 2 do
      for (a, b) in [(0, 0), (1, 2), (2, 1)] do for f in (c.fields.take 2) ++ [Field.ordinary nat0] do
        c4 "IndSpec_ihVal" (fun S (a : Nat) (b : Nat) (f : Field) => IndSpec.ihVal S a b f) p a b f
  for (a, b, c, d) in [(0, 0, 0, 0), (1, 0, 2, 1), (2, 1, 1, 0), (0, 2, 1, 3), (3, 1, 0, 2), (1, 1, 1, 1)] do for f in fieldsP do
    c5 "IndSpec_ihTy" IndSpec.ihTy a b c d f
  for (p, n) in allN ++ ((specP.take 4).flatMap fun p => foreignN.map (p, ·)) do
    c2 "IndSpec_oN" IndSpec.oN p n
    c2 "IndSpec_motiveTy1" IndSpec.motiveTy1 p n
    c2 "IndSpec_minorsCtxK" IndSpec.minorsCtxK p n
    c2 "IndSpec_extrasN" IndSpec.extrasN p n
    c2 "IndSpec_recCtxN" IndSpec.recCtxN p n
    c2 "IndSpec_recTypeN" IndSpec.recTypeN p n
    c2 "IndSpec_rec1Ctx" IndSpec.rec1Ctx p n
    c2 "IndSpec_rec1Type" IndSpec.rec1Type p n
    c2 "IndSpec_rulesN" IndSpec.rulesN p n
    c2 "IndSpec_rules1" IndSpec.rules1 p n
    c2 "IndSpec_recInfoN" IndSpec.recInfoN p n
    c2 "IndSpec_rec1Info" IndSpec.rec1Info p n
    for E in allEnvs.take 2 do c3 "IndSpec_installN" IndSpec.installN p n E
    for m in [0, 1, 2] do
      c3 "IndSpec_classArgs" IndSpec.classArgs p n m
      c3 "IndSpec_classTy" IndSpec.classTy p n m
      for f in fieldsP.take 12 ++ ((List.range 5).map fun j => Field.ordinary (.bvar j)) ++ [Field.reflexive [] [], Field.container] do c4 "IndSpec_classField" IndSpec.classField p n m f
    for fs in [fieldsP.take 3, (fieldsP.drop 5).take 4] do c3 "IndSpec_classFields" IndSpec.classFields p n fs
    for c in ((ctorP.filter (·.1.name == p.name)).map (·.2)).take 2 do
      c3 "IndSpec_ruleBodyTyN" IndSpec.ruleBodyTyN p n c
      c3 "IndSpec_ruleCtxN" IndSpec.ruleCtxN p n c
      c3 "IndSpec_ruleTypeN" IndSpec.ruleTypeN p n c
      c3 "IndSpec_rule1BodyTy" IndSpec.rule1BodyTy p n c
      c3 "IndSpec_rule1Type" IndSpec.rule1Type p n c
      c3 "IndSpec_classCtor" IndSpec.classCtor p n c
      for m in [0, 2] do
        c4 "IndSpec_minorTyK" IndSpec.minorTyK p n c m
        c4 "IndSpec_ruleRhsN" IndSpec.ruleRhsN p n c m
        c4 "IndSpec_rule1Rhs" IndSpec.rule1Rhs p n c m
    for m in [0, 1] do for a in [0, 2] do for f in fieldsP.take 10 do
      c5 "IndSpec_ihValN" (fun S N (a : Nat) (b : Nat) (f : Field) => IndSpec.ihValN S N a b f) p n m a f
  -- nested-info functions and field predicates
  for n in nestP do
    c1 "NestInfo_nPK" NestInfo.nPK n
    c1 "NestInfo_KS" NestInfo.KS n
    c1 "NestInfo_nK" NestInfo.nK n
    c1 "NestInfo_memberLevel" NestInfo.memberLevel n
    cp "NestInfo_Positive" (par ["NestInfo_Positive", hl n]) (NestInfo.Positive n.v)
    for d in [0, 1, 3] do c2 "NestInfo_memberVar" NestInfo.memberVar n d
    for k in [0, 1, 2] do for f in [Field.ordinary (.bvar 0), .ordinary (.bvar 1), .ordinary (.bvar 2), .ordinary nat0, .container, .reflexive [] []] do
      c3 "NestInfo_isMember" NestInfo.isMember n k f
  for b in [prB, prB', (allSpecs.headD ("", prB.spec)).2.toIndBase] do
    c1 "IndBase_spec" IndBase.spec b
  for f in fieldsP do c1 "Field_isRec" Field.isRec f
  for fs in [([] : List Field), fieldsP.take 2, fieldsP.take 4, (fieldsP.drop 3).take 4] do
    for f in fieldsP.take 10 do
      cp "IndSpec_fieldNoRecDep" (par ["IndSpec_fieldNoRecDep", hl fs, hl f]) (IndSpec.fieldNoRecDep fs f)
  -- fieldNoRecDep on a systematic grid (earlier recursive fields x telescope/index variables)
  let recF := Field.reflexive [] []
  let ordF := Field.ordinary nat0
  let earliers : List (List Field) := [[recF], [ordF, recF], [recF, recF], [ordF, recF, ordF], [ordF], []]
  let bvs : List Expr := (List.range 4).map Expr.bvar
  let teles : List (List Expr) := [[]] ++ bvs.map (fun b => [b]) ++ bvs.flatMap (fun a => [Expr.bvar 0, Expr.bvar 3].map fun b => [a, b])
  let ess : List (List Expr) := [[]] ++ bvs.map (fun b => [b])
  for ea in earliers do
    for b in bvs do
      cp "IndSpec_fieldNoRecDep" (par ["IndSpec_fieldNoRecDep", hl ea, hl (Field.ordinary b)]) (IndSpec.fieldNoRecDep ea (.ordinary b))
    for t in teles do for es in ess do
      cp "IndSpec_fieldNoRecDep" (par ["IndSpec_fieldNoRecDep", hl ea, hl (Field.reflexive t es)]) (IndSpec.fieldNoRecDep ea (.reflexive t es))
  -- Expr.Scoped / constantsOf
  for (l, ds, Ep) in envP.take 12 do
    for ps in [["v"], ["u", "v"], []] do for k in [0, 1] do for e in (exSP.take 14) ++ exP.take 6 do
      cp "Expr_Scoped" (par ["Expr_Scoped", hl Ep, hl ps, hl k, hl e]) (Expr.Scoped Ep.v ps k e.v)
    let dsP ← pool s!"cd{l}" ds
    for (n, ci) in Ep.v.consts.take 3 do
      cp "constantsOf" (par ["constantsOf", hl dsP, hl n, hl ci]) (constantsOf ds n ci)
    cp "constantsOf" (par ["constantsOf", hl dsP, hl "nope", hl (ConstInfo.mk [] nat0 .assumed)]) (constantsOf ds "nope" ⟨[], nat0, .assumed⟩)
  -- ---------- IsModel / EnvModel / Lib over the toy model ----------
  let rho0 : Nat → Nat := fun i => 10 * i + 1
  let rhoH := "(\\i. 10 * i + 1)"
  let toyL := toyH
  for i in [0, 1, 4] do
    cx "base" s!"base {toyL} {i}" (base (V := Nat) i)
    cx "cons" s!"cons 99 {rhoH} {i}" (cons 99 rho0 i)
  for fvs in [([] : List Nat), [5], [5, 6, 7]] do for f in [0, 3] do
    cx "appList" s!"appList {toyL} {f} {hl fvs}" (appList (V := Nat) f fvs)
  for e in exP.take 40 do
    cx "conclV" s!"(\\p. (FST p, MAP (SND p) (COUNT_LIST 6))) (conclV {toyL} {rhoH} {hl e})"
      (let (e', r) := conclV (V := Nat) rho0 e.v; (e', (List.range 6).map r))
    for vs in [([] : List Nat), [5], [5, 6, 7, 8]] do
      cx "piBodyV" s!"OPTION_MAP (\\p. (FST p, MAP (SND p) (COUNT_LIST 6))) (piBodyV {rhoH} {hl e} {hl vs})"
        ((piBodyV (V := Nat) rho0 e.v vs).map fun (e', r) => (e', (List.range 6).map r))
  cx "SetLib_truthVal" s!"SetLib_truthVal {toyL} T" (SetLib.truthVal (V := Nat) True)
  cx "SetLib_truthVal" s!"SetLib_truthVal {toyL} F" (SetLib.truthVal (V := Nat) False)
  for a in [3, 8] do
    cx "SetLib_piProp" s!"SetLib_piProp {toyL} {a} (\\x. x + 1)" (SetLib.piProp (V := Nat) a (fun x => x + 1))
    for p in [true, false] do
      cx "SetLib_piR" s!"SetLib_piR {toyL} {if p then "T" else "F"} {a} (\\x. x + 1)" (SetLib.piR (V := Nat) p a (fun x => x + 1))
      cx "SetLib_lamR" s!"SetLib_lamR {toyL} {if p then "T" else "F"} {a} (\\x. x + 1)" (SetLib.lamR (V := Nat) p a (fun x => x + 1))
  for n in [0, 1, 3] do cx "SetLib_typeU" s!"SetLib_typeU {toyL} {n}" (SetLib.typeU (V := Nat) n)
  -- input echo: HOL parses what Lean prints, and prints it back identically
  for l in lvls do cx "echo(Level)" (hl l) l
  for e in exAll.take 60 do cx "echo(Expr)" (hl e) e
  for (l, S) in specs do cx "echo(IndSpec)" (hl S) S

def fileOf (fn : String) : String := String.map (fun c => if c.isAlphanum || c == '_' || c == '(' || c == ')' then c else '-') fn

/- writes `<dir>/<fn>.tsv` (`call<TAB>expected`) and `<dir>/pool.tsv`; evaluated with `#eval!` because the toy `SetLib`/`LevelOracle` instances carry `sorry` laws -/
#eval! show IO Unit from do
  let dir := (← IO.getEnv "GOLDEN_DIR").getD "/root/con-leche-hol/harness/eval/golden"
  IO.FS.createDirAll dir
  let ((), st) ← (main').run {}
  let fns := st.cases.foldl (fun (acc : List String) (c : String × String × String) => if acc.contains c.1 then acc else c.1 :: acc) [] |>.reverse
  for fn in fns do
    let lines := st.cases.toList.filter (·.1 == fn) |>.map fun (_, call, res) => call ++ "\t" ++ res
    IO.FS.writeFile s!"{dir}/{fileOf fn}.tsv" ("\n".intercalate lines ++ "\n")
  IO.FS.writeFile s!"{dir}/pool.tsv" ("\n".intercalate (st.pool.toList.map fun (n, t) => n ++ "\t" ++ t) ++ "\n")
  IO.println s!"{st.cases.size} cases, {fns.length} functions, {st.pool.size} pooled inputs"
