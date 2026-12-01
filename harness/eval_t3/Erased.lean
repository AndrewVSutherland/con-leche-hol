open ConLeche ConLeche.Cached

/-! The 21 consumers of memo walks (harness/t3/Erasure.lean): the ORIGINAL Lean functions (with `resTerm`/`resBool`/`resNat` and their memo machinery)
    are the oracle for the HOL definitions (= the `eq_erased` equations).  Function arguments are passed as data (decoded to lambdas in eval.sml). -/

structure FvTbl where kvs : List (Nat × Expr)
def FvTbl.fn (x : FvTbl) : Nat → Option Expr := fun n => (x.kvs.find? (·.1 == n)).map (·.2)
instance : Sx FvTbl := ⟨fun p x => par ["fvtbl", sx p x.kvs]⟩
structure AppTbl where kvs : List (Name × Expr)
def AppTbl.fn (x : AppTbl) : Name → List Level → Option Expr := fun n _ => (x.kvs.find? (·.1 == n)).map (·.2)
instance : Sx AppTbl := ⟨fun p x => par ["apptbl", sx p x.kvs]⟩
structure MkFE where e : Env
instance : Sx MkFE := ⟨fun p x => par ["mkfenv", sx p x.e]⟩

partial def collectFVars : Expr → List (Nat × Expr)
  | .fvar i t => (i, t) :: collectFVars t
  | .app f a | .lam f a | .forallE f a => collectFVars f ++ collectFVars a
  | .letE a b c => collectFVars a ++ collectFVars b ++ collectFVars c
  | .proj _ _ e => collectFVars e
  | _ => []

def allErased (fx : Fx) (p : Pool) : Lines := Id.run do
  let es := fx.es.toList
  let envs := fx.envs.toList.map (·.2)
  let eEs : List (Env × Expr) := fx.envEs.map fun (i, e) => (envs[i]!, e)
  let u := Level.param nameU
  let z : Expr := .sort .zero
  let vals : List Expr := [z, .bvar 1, .lam z (.bvar 0), .lit (.natVal 5), .app (.const (.str .anonymous "f") []) (.bvar 0), .const (.str .anonymous "Nat") [u]]
  let v1 := vals.take 1
  let v3 := vals.take 3
  let mut L : Lines := #[]
  let nm1 := fun (e : Expr) => (collectNames [e]).take 1
  let nm3 := fun (e : Expr) => (collectNames [e]).take 3
  L := L ++ L2 p (hn "Expr.mentionsAnyConstC") Expr.mentionsAnyConstC
    (es.flatMap fun e => [([], e), (nm1 e, e), (nm3 e, e), ([Name.str .anonymous "Nat"], e), ([Name.str .anonymous "zzz", (nm1 e).headD .anonymous], e)])
  let lvl2 : List (List Name × List Level) := [([nameU], [.zero]), ([nameU, nameV], [.succ .zero, .param nameW]), ([nameV, nameU], [.max (.param nameV) .zero, .succ u]), ([], []), ([nameU], [])]
  L := L ++ L3 p (hn "Expr.instLevelParams") Expr.instLevelParams (es.flatMap fun e => lvl2.map fun (ks, us) => (ks, us, e))
  L := L ++ L2 p (hn "Expr.allLevelParamsDefinedC") Expr.allLevelParamsDefinedC
    (es.flatMap fun e => [([], e), ([nameU], e), ([nameU, nameV], e), ([nameU, nameV, nameW], e)])
  let sc : List Expr := [z, .bvar 2, .app (.const (.str .anonymous "f") []) (.bvar 0)]
  L := L ++ L3 p (hn "Expr.substConstAllC") Expr.substConstAllC
    (es.flatMap fun e => (((collectNames [e]).take 2 ++ [Name.str .anonymous "Nat"]).flatMap fun n => sc.map fun r => (n, r, e)))
  L := L ++ L2 p (hn "Expr.wscopedBC") Expr.wscopedBC (es.flatMap fun e => [0, 1, 2, 5].map fun d => (d, e))
  L := L ++ L2 p (hn "Expr.leavesSubC") Expr.leavesSubC
    (es.flatMap fun e => [([], e), ([(0, z)], e), ([(1, .sort u), (0, z)], e), ([(40000, .sort u)], e), (collectFVars e, e), ((collectFVars e).take 1, e)])
  L := L ++ L3 p (hn "Expr.hasLooseBVarInC") Expr.hasLooseBVarInC
    (es.flatMap fun e => [(0, 1), (0, 3), (1, 1), (2, 0), (0, 5), (3, 2), (40000, 1)].map fun (d, w) => (d, w, e))
  L := L ++ L2 p (hn "Expr.hasLooseBVarBC") Expr.hasLooseBVarBC (es.flatMap fun e => [0, 1, 2, 3, 40000].map fun n => (n, e))
  L := L ++ L3 p (hn "Expr.abstract1C") (fun (e : Expr) (d k : Nat) => Expr.abstract1C e d k) (es.flatMap fun e => [0, 1, 5, 40000].flatMap fun d => [0, 1, 3].map fun k => (e, d, k))
  L := L ++ L4 p (hn "Expr.abstractRangeC") (fun (e : Expr) (d k c : Nat) => Expr.abstractRangeC e d k c)
    (es.flatMap fun e => [0, 1, 5].flatMap fun d => [0, 1, 2, 4].flatMap fun k => [0, 2].map fun c => (e, d, k, c))
  L := L ++ L3 p (hn "Expr.liftLooseBVarsC") (fun (n : Nat) (e : Expr) (d : Nat) => Expr.liftLooseBVarsC n e d) (es.flatMap fun e => [0, 1, 3].flatMap fun n => [0, 1, 2].map fun d => (n, e, d))
  L := L ++ L3 p (hn "Expr.instantiate1C") (fun (e v : Expr) (d : Nat) => Expr.instantiate1C e v d) (es.flatMap fun e => vals.flatMap fun v => [0, 1].map fun d => (e, v, d))
  L := L ++ L3 p (hn "Expr.instantiateListC") (fun (e : Expr) (vs : List Expr) (d : Nat) => Expr.instantiateListC e vs d) (es.flatMap fun e => [[], v1, v3, vals].flatMap fun vs => [0, 1].map fun d => (e, vs, d))
  L := L ++ L3 p (hn "Expr.instantiateLiftC") (fun (e : Expr) (vs : List Expr) (d : Nat) => Expr.instantiateLiftC e vs d) (es.flatMap fun e => [[], v1, v3, vals].flatMap fun vs => [0, 1].map fun d => (e, vs, d))
  L := L ++ L5 p (hn "Expr.instantiateRevRange") (fun e (vs : List Expr) s n d => Expr.instantiateRevRange e vs.toArray s n d)
    (es.flatMap fun e => [(0, 1), (0, 3), (1, 3), (2, 2), (0, 10), (1, 0)].flatMap fun (s, n) => [v3, vals].flatMap fun vs => [0, 1].map fun d => (e, vs, s, n, d))
  L := L ++ L4 p (hn "Expr.targetAbsC") Expr.targetAbsC
    (es.flatMap fun e => [(nm1 e, [u], [Expr.bvar 0]), (nm3 e, [.zero, u], [z, .bvar 1]), ((collectNames [e]).take 2, collectLevels [e] |>.take 2, v3), ([], [], [])].map fun (ns, ls, hs) => (ns, ls, hs, e))
  L := L ++ L4 p (hn "Expr.nestOccC") Expr.nestOccC
    (es.flatMap fun e => [nm1 e, nm3 e, []].flatMap fun ns => [(0, 1), (0, 3), (1, 2), (2, 0)].map fun (lo, hi) => (ns, lo, hi, e))
  L := L ++ L2 p (hn "Expr.replaceFVarsC") (fun (t : FvTbl) e => Expr.replaceFVarsC t.fn e)
    (es.flatMap fun e => [(⟨[]⟩ : FvTbl), ⟨(collectFVars e).map fun (i, _) => (i, Expr.bvar 3)⟩, ⟨((collectFVars e).take 1).map fun (i, _) => (i, z)⟩, ⟨[(1, z), (0, .sort u)]⟩].map fun t => (t, e))
  L := L ++ L4 p (hn "Expr.replaceAppsC") (fun (t : AppTbl) n m e => Expr.replaceAppsC t.fn n m e)
    (es.flatMap fun e => [(⟨[]⟩ : AppTbl), ⟨(collectNames [e]).take 2 |>.map fun n => (n, Expr.bvar 0)⟩, ⟨(collectNames [e]).take 1 |>.map fun n => (n, z)⟩].flatMap fun t =>
      [(0, 0), (1, 2), (2, 1)].map fun (n, m) => (t, n, m, e))
  L := L ++ L1 p (hn "Expr.depthC") Expr.depthC es
  L := L ++ L2 p (hn "Cached.constsResolveFC") (fun (m : MkFE) e => constsResolveFC (mkFEnv m.e) e)
    (eEs.map (fun (env, e) => (MkFE.mk env, e)) ++ (es.flatMap fun e => (envs.take 3).map fun env => (MkFE.mk env, e)))
  return L
