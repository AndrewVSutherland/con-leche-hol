set_option maxRecDepth 100000
set_option maxHeartbeats 0
open ConLeche

def W64 : List UInt64 := [0, 1, 2, 32767, 32768, 65535, 65536, 4294967295, 4294967296, 9223372036854775808, 18446744073709551615, 123456789012345]
def W32 : List UInt32 := [0, 1, 2, 65536, 2147483648, 4294967295, 123456789]
def nameU : Name := .str .anonymous "u"
def nameV : Name := .str .anonymous "v"
def nameW : Name := .str .anonymous "w"
def lvHand : List Level :=
  let u := Level.param nameU; let v := Level.param nameV; let w := Level.param nameW
  [.zero, .succ .zero, .succ (.succ .zero), u, v, .succ u, .succ (.succ v), .max u v, .max v u, .max u .zero, .max .zero u,
   .max (.succ u) u, .max u (.succ u), .imax u v, .imax u .zero, .imax .zero u, .imax u (.succ v), .imax (.succ u) .zero,
   .imax u (.max v w), .imax (.max u v) w, .imax u (.imax v w), .max (.imax u v) (.imax v u), .succ (.imax u v),
   .max (.succ .zero) (.succ u), .max u (.max v w), .imax (.imax u v) w, .param (.str .anonymous "α"), .max w (.succ (.succ .zero)),
   .imax (.succ .zero) u]
def nmHand : List Name :=
  [.anonymous, nameU, nameV, nameW, .str .anonymous "Nat", .str (.str .anonymous "Nat") "succ", .str (.str .anonymous "Nat") "rec",
   .str (.str .anonymous "A") "b", .num (.str .anonymous "x") 3, .str .anonymous "α", .num .anonymous 0, .str (.num (.str .anonymous "A") 7) "m",
   .str .anonymous "", .str (.str .anonymous "Eq") "refl", .str .anonymous "And", .str (.str .anonymous "And") "intro"]

def collectLevels (es : List Expr) : List Level :=
  let rec go : Expr → List Level
    | .sort u => [u]
    | .const _ us => us
    | .app f a | .lam f a | .forallE f a => go f ++ go a
    | .letE a b c => go a ++ go b ++ go c
    | .fvar _ t => go t
    | .proj _ _ e => go e
    | _ => []
  (es.flatMap go).eraseDups
def collectNames (es : List Expr) : List Name :=
  let rec go : Expr → List Name
    | .const n _ => [n]
    | .app f a | .lam f a | .forallE f a => go f ++ go a
    | .letE a b c => go a ++ go b ++ go c
    | .fvar _ t => go t
    | .proj n _ e => n :: go e
    | _ => []
  (es.flatMap go).eraseDups

def pwHand : List PropWhen := [.never, .ifAllZero [], .ifAllZero [nameU], .ifAllZero [nameU, nameV], .ifAllZero [nameV, nameU, nameW], .ifAllZero [nameW]]
def tblHand : List NatTbl := [⟨[], 0⟩, ⟨[], 3⟩, ⟨[(nameU, 0)], 1⟩, ⟨[(nameU, 2), (nameV, 0)], 0⟩, ⟨[(nameU, 1), (nameV, 5), (nameW, 0)], 7⟩, ⟨[(nameU, 0), (nameV, 0), (nameW, 0)], 0⟩]

/-- all the cases -/
def allCases (fx : Fx) (p : Pool) : Lines := Id.run do
  let es := fx.es.toList
  let esM := stridel es 60
  let esS := stridel es 24
  let envs := fx.envs.toList.map (·.2)
  let envIx := (List.range envs.length)
  let eEs : List (Env × Expr) := fx.envEs.map fun (i, e) => (envs[i]!, e)
  let eEsM := stridel eEs 80
  let lvs := (lvHand ++ collectLevels (es.take 120)).eraseDups
  let lvsM := stridel lvs 22
  let lvsS := stridel lvs 12
  let nms := (nmHand ++ (collectNames es).take 14 ++ (envs.flatMap fun e => e.consts.take 6 |>.map (·.name))).eraseDups
  let nmsS := stridel nms 10
  let ks := [0, 1, 2, 3, 5]
  let cis : List ConstantInfo := (envs.flatMap fun e => e.consts).eraseDups
  let cisM := stridel cis 60
  let mut L : Lines := #[]
  -- ================= Level =================
  L := L ++ L1 p (hn "Level.isAlwaysZero") Level.isAlwaysZero lvs
  L := L ++ L1 p (hn "Level.isNeverZero") Level.isNeverZero lvs
  L := L ++ L1 p (hn "Level.simplify") Level.simplify lvs
  L := L ++ L1 p (hn "Level.zeronessOf") Level.zeronessOf lvs
  L := L ++ L1 p (hn "levelHasParam") levelHasParam lvs
  L := L ++ L1 p (hn "levelsHaveParam") levelsHaveParam ([[], [.zero], [.zero, .param nameU], [.succ .zero, .max .zero .zero]] ++ (stridel lvs 8).map fun l => [l, .zero])
  L := L ++ L2 p (hn "Level.beq") Level.beq (cross lvsM lvsM)
  L := L ++ L2 p (hn "Level.isEquiv") Level.isEquiv (cross lvsM lvsM)
  L := L ++ L2 p (hn "Level.leq") Level.leq (cross lvsM lvsM)
  L := L ++ L2 p (hn "Level.combining") Level.combining (cross lvsM lvsM)
  L := L ++ L2 p (hn "Level.zeroWhereZero") Level.zeroWhereZero (cross lvsM lvsM)
  L := L ++ L2 p (hn "Level.isEquivList") Level.isEquivList
    ([([], []), ([], [.zero]), ([.zero], [.zero]), ([.succ .zero], [.succ .zero, .zero]), ([.param nameU, .max (.param nameU) .zero], [.param nameU, .param nameU]),
      ([.imax (.param nameU) (.param nameV)], [.imax (.param nameU) (.param nameV)]), ([.zero, .succ .zero], [.zero, .succ (.succ .zero)])])
  L := L ++ L3 p (hn "Level.subst") Level.subst
    (cross3 [[], [nameU], [nameU, nameV], [nameV, nameU]] [[], [.zero], [.succ (.param nameV)], [.zero, .succ .zero], [.max (.param nameV) .zero, .param nameU, .zero]] lvsM)
  L := L ++ L3 p (hn "Level.subst.go") Level.subst.go
    (cross3 [[], [nameU], [nameU, nameV]] [[], [.zero], [.succ .zero, .param nameW], [.zero, .zero, .zero]] nmsS)
  L := L ++ L2 p (hn "Level.allParamsDefined") Level.allParamsDefined (cross [[], [nameU], [nameU, nameV], [nameU, nameV, nameW]] lvsM)
  L := L ++ L0 p (hn "Level.defaultFuel") Level.defaultFuel
  let fuels := [0, 1, 2, 5, Level.defaultFuel]
  let diffs : List Int := [-2, -1, 0, 1, 3]
  L := L ++ L4 p (hn "Level.leqCore") Level.leqCore (cross3 [0, 1, 5, Level.defaultFuel] lvsS lvsS |>.flatMap fun (f, a, b) => [-1, 0, 2].map fun d => (f, a, b, d))
  L := L ++ L5 p (hn "Level.byCases") Level.byCases (cross3 [0, 2, Level.defaultFuel] [nameU, nameV, nameW] (cross lvsS lvsS) |>.flatMap fun (f, n, ab) => [(-1 : Int), 0, 1].map fun d => (f, n, ab.1, ab.2, d))
  L := L ++ L4 p (hn "Level.rest") Level.rest (cross3 [0, 1, 3, Level.defaultFuel] lvsS lvsS |>.flatMap fun (f, a, b) => [-1, 0, 2].map fun d => (f, a, b, d))
  L := L ++ L4 p (hn "Level.imaxRules") Level.imaxRules (cross3 [0, 1, 4, Level.defaultFuel] lvsS lvsS |>.flatMap fun (f, a, b) => [-1, 0, 2].map fun d => (f, a, b, d))
  let _ := fuels; let _ := diffs
  -- PropWhen
  L := L ++ L1 p (hn "PropWhen.isProp") PropWhen.isProp pwHand
  L := L ++ L1 p (hn "PropWhen.isNever") PropWhen.isNever pwHand
  L := L ++ L2 p (hn "PropWhen.inter") PropWhen.inter (cross pwHand pwHand)
  L := L ++ L2 p (hn "PropWhen.holds") (fun (t : NatTbl) w => PropWhen.holds t.fn w) (cross tblHand pwHand)
  L := L ++ L3 p (hn "Level.substPW") Level.substPW
    (cross3 [[], [nameU], [nameU, nameV]] [[], [.zero], [.succ .zero, .zero], [.param nameV, .param nameU]] pwHand)
  let pwT : List PwTbl := [⟨[], .never⟩, ⟨[], .ifAllZero [nameU]⟩, ⟨[(nameU, .never)], .ifAllZero []⟩, ⟨[(nameU, .ifAllZero [nameV]), (nameV, .ifAllZero [nameW, nameU])], .never⟩]
  L := L ++ L2 p (hn "PropWhen.bindZ") (fun (t : PwTbl) w => PropWhen.bindZ t.fn w) (cross pwT pwHand)
  L := L ++ L2 p (hn "PropWhen.bindZ.go") (fun (t : PwTbl) ns => PropWhen.bindZ.go t.fn ns) (cross pwT [[], [nameU], [nameU, nameV], [nameV, nameU, nameW]])
  L := L ++ L2 p (hn "Level.eval") (fun (t : NatTbl) l => Level.eval t.fn l) (cross tblHand lvsM)
  L := L ++ L4 p (hn "Level.substFn") (fun (t : NatTbl) ns ls n => Level.substFn t.fn ns ls n)
    (cross3 tblHand [([] : List Name), [nameU], [nameU, nameV]] ([([] : List Level), [.zero], [.succ (.param nameV), .zero]]) |>.flatMap fun (t, ns, ls) => [nameU, nameV, nameW].map fun n => (t, ns, ls, n))
  -- Level in Expr
  L := L ++ L3 p (hn "Expr.instantiateLevelParams") Expr.instantiateLevelParams
    (cross3 [[], [nameU], [nameU, nameV]] [[], [.zero], [.succ .zero, .param nameW]] esM)
  L := L ++ L2 p (hn "Expr.allLevelParamsDefined") Expr.allLevelParamsDefined (cross [[], [nameU], [nameU, nameV]] esM)
  -- ================= Name / hash words / Nat words =================
  L := L ++ L2 p (hn "Name.beq") Name.beq (cross (stridel nms 40) (stridel nms 40))
  L := L ++ L4 p (hn "packData") packData (cross3 (stridel W64 8) (stridel W64 6) (stridel W64 6) |>.flatMap fun (h, b, f) => [false, true].map fun lp => (h, b, f, lp))
  for (f, nm) in [(hashOfData, "hashOfData"), (bvarOfData, "bvarOfData"), (fvarOfData, "fvarOfData"), (hash32, "hash32"), (satPred, "satPred")] do
    L := L ++ L1 p (hn nm) f (W64 ++ [4294967295 * 4294967296 + 4294967295, 70000, 98304])
  L := L ++ L1 p (hn "lpOfData") lpOfData (W64 ++ [3, 5, 4294967297])
  L := L ++ L1 p (hn "satSucc") satSucc [0, 1, 2, 32765, 32766, 32767, 32768, 65536, 100000, 18446744073709551616, 340282366920938463463374607431768211456]
  L := L ++ L2 p (hn "mix32") mix32 (cross W64 W64)
  L := L ++ L0 p (hn "satRange") satRange
  L := L ++ L0 p (hn "natHashWordBound") natHashWordBound
  L := L ++ L2 p (hn "mixHash32") mixHash32 (cross W32 W32)
  -- ================= Expr: syntactic =================
  L := L ++ L1 p (hn "Expr.isForallE") Expr.isForallE es
  L := L ++ L1 p (hn "Expr.hasFvar") Expr.hasFvar es
  L := L ++ L1 p (hn "Expr.sizeB") Expr.sizeB esM
  L := L ++ L1 p (hn "Expr.sizeF") Expr.sizeF esM
  L := L ++ L1 p (hn "Expr.getAppFn") Expr.getAppFn es
  L := L ++ L1 p (hn "Expr.getAppArgs") Expr.getAppArgs es
  L := L ++ L1 p (hn "Expr.numArgs") Expr.numArgs es
  L := L ++ L1 p (hn "Expr.piResult") Expr.piResult es
  L := L ++ L1 p (hn "Expr.fvarLeaves") Expr.fvarLeaves es
  L := L ++ L1 p (hn "Expr.isNatSuccApp") Expr.isNatSuccApp es
  L := L ++ L1 p (hn "Expr.ioNeutral") Expr.ioNeutral es
  L := L ++ L1 p (hn "rawNatLit?") rawNatLit? es
  L := L ++ L2 p (hn "Expr.mkAppN") Expr.mkAppN (cross esS ([[], [Expr.bvar 0], [Expr.bvar 1, Expr.sort .zero], [Expr.lit (.natVal 2), Expr.bvar 0, Expr.bvar 3]]))
  L := L ++ L3 p (hn "Expr.liftLooseBVars") Expr.liftLooseBVars (cross3 [0, 1, 3] [0, 1, 2, 5] esM)
  L := L ++ L3 p (hn "Expr.instantiate1") (fun a b c => Expr.instantiate1 a b c) (cross3 esM esS [0, 1, 3])
  L := L ++ L3 p (hn "Expr.instantiateList") (fun a b c => Expr.instantiateList a b c) (cross3 esM ([[], [Expr.sort .zero], [Expr.fvar 0 (.sort .zero), Expr.lit (.natVal 1)], [Expr.bvar 0, Expr.bvar 4, Expr.const (.str .anonymous "c") []]]) [0, 1, 2])
  L := L ++ L3 p (hn "Expr.abstract1") (fun a b c => Expr.abstract1 a b c) (cross3 esM [0, 1, 2, 40000] [0, 1, 4])
  L := L ++ L3 p (hn "Expr.instSpine") Expr.instSpine (cross3 [[], [Expr.sort .zero], [Expr.fvar 0 (.sort .zero), Expr.bvar 0], [Expr.lit (.natVal 1), Expr.bvar 1, Expr.bvar 5]] [0, 1, 2, 4] esM)
  L := L ++ L2 p (hn "Expr.stripPis") Expr.stripPis (cross [0, 1, 2, 3, 8] es)
  L := L ++ L2 p (hn "Expr.stripLams") Expr.stripLams (cross [0, 1, 2, 3, 8] es)
  L := L ++ L2 p (hn "Expr.lamBody") Expr.lamBody (cross [0, 1, 2, 5] es)
  L := L ++ L2 p (hn "Expr.peelPis") Expr.peelPis (cross [0, 1, 2, 3, 8] es)
  L := L ++ L2 p (hn "Expr.binderDom") Expr.binderDom (cross [0, 1, 2, 3] es)
  L := L ++ L3 p (hn "Expr.binderPair?") Expr.binderPair? (cross3 [true, false] esS esS)
  L := L ++ L2 p (hn "Expr.hasLooseBVarB") Expr.hasLooseBVarB (cross [0, 1, 2, 3, 6] es)
  L := L ++ L2 p (hn "Expr.looseBVarsBounded") Expr.looseBVarsBounded (cross [0, 1, 2, 3, 6, 40000] es)
  L := L ++ L2 p (hn "Expr.wscopedB") Expr.wscopedB (cross [0, 1, 2, 3, 6] es)
  L := L ++ L3 p (hn "openPisAtFvars") (fun a b c => openPisAtFvars a b c) (cross3 [0, 1, 2, 4] esM [0, 3])
  L := L ++ L2 p (hn "projTele") projTele (cross [0, 1, 2, 3] esM)
  L := L ++ L3 p (hn "projGuardRowsGo") projGuardRowsGo (cross3 [0, 1, 2] [0, 1, 3] esM)
  L := L ++ L3 p (hn "structUsedLater") structUsedLater (cross3 esM [0, 1, 2, 3] [0, 1, 2, 5])
  L := L ++ L2 p (hn "piResidual") piResidual (cross esM [[], [Expr.bvar 0], [Expr.sort .zero, Expr.bvar 1], [Expr.lit (.natVal 1), Expr.bvar 0, Expr.bvar 2]])
  L := L ++ L3 p (hn "unitFieldTele") unitFieldTele (cross3 esM [0, 1, 2, 4] [[], [Expr.bvar 0], [Expr.sort .zero, Expr.bvar 1]])
  L := L ++ L3 p (hn "motiveLevel?") motiveLevel? (cross3 [[], [Expr.sort .zero], [Expr.sort (.succ .zero), Expr.bvar 0], [Expr.sort (.param nameU), Expr.sort (.param nameV), Expr.bvar 1]] [0, 1, 2, 3] esM)
  L := L ++ L2 p (hn "lamProj?") lamProj? (cross [0, 1, 2, 3] es)
  L := L ++ L3 p (hn "etaProjs") etaProjs (cross3 [nameU, .str .anonymous "P"] esS [0, 1, 3])
  L := L ++ L4 p (hn "etaFabArgsE") etaFabArgsE (cross3 [nameU, .str .anonymous "P"] [[], [Expr.sort .zero, Expr.bvar 1]] esS |>.flatMap fun (n, ts, m) => [0, 2].map fun k => (n, ts, m, k))
  L := L ++ L1 p (hn "natLitToConstructor") natLitToConstructor [0, 1, 2, 3, 5, 20]
  L := L ++ L1 p (hn "strLitToConstructor") strLitToConstructor ["", "a", "ab", "αβ", "hello world"]
  -- Expr.bvarBoundGo: result Nat plus the memo's size (both sides print the pair; the memo is a hash map on the Lean side)
  L := L ++ L1 p (hn "Expr.bvarBoundMemo") Expr.bvarBoundMemo es
  -- ================= Name-based Basis constants =================
  L := L ++ L1 p (hn "BasisDSL.bn") BasisDSL.bn ["", "x", "Nat", "αβ"]
  L := L ++ L1 p (hn "BasisDSL.bv") BasisDSL.bv [0, 1, 5]
  L := L ++ L1 p (hn "BasisDSL.srt") BasisDSL.srt lvsS
  L := L ++ L2 p (hn "BasisDSL.cnst") (fun n ls => BasisDSL.cnst n ls) (cross nmsS [[], [.zero], [.param nameU, .succ .zero]])
  L := L ++ L2 p (hn "BasisDSL.piA") BasisDSL.piA (cross (esS.take 12) (esS.take 12))
  L := L ++ L3 p (hn "BasisDSL.pi") BasisDSL.pi (cross3 ["x", "α"] (esS.take 8) (esS.take 8))
  L := L ++ L3 p (hn "BasisDSL.piI") BasisDSL.piI (cross3 ["x", "α"] (esS.take 8) (esS.take 8))
  L := L ++ L3 p (hn "BasisDSL.lm") BasisDSL.lm (cross3 ["x", "α"] (esS.take 8) (esS.take 8))
  L := L ++ L3 p (hn "BasisDSL.lmI") BasisDSL.lmI (cross3 ["x", "α"] (esS.take 8) (esS.take 8))
  L := L ++ L3 p (hn "BasisDSL.ap2") BasisDSL.ap2 (cross3 (esS.take 8) (esS.take 8) (esS.take 6))
  L := L ++ L4 p (hn "BasisDSL.ap3") BasisDSL.ap3 (cross3 (esS.take 6) (esS.take 5) (esS.take 4) |>.flatMap fun (a, b, c) => esS.take 2 |>.map fun d => (a, b, c, d))
  L := L ++ L5 p (hn "BasisDSL.ap4") BasisDSL.ap4 (cross3 (esS.take 6) (esS.take 6) (esS.take 4) |>.flatMap fun (a, b, c) => (esS.take 3).map fun d => (a, b, c, d, a))
  L := L ++ L3 p (hn "BasisDSL.rule") BasisDSL.rule (cross3 nmsS [0, 1, 2] esS)
  L := L ++ L4 p (hn "BasisDSL.ruleAt") BasisDSL.ruleAt (cross3 nmsS [0, 1, 2] [[], [.zero], [.param nameU, .succ .zero]] |>.flatMap fun (n, k, ls) => (esS.take 4).map fun e => (n, k, ls, e))
  return L
