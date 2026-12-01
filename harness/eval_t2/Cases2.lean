set_option maxRecDepth 100000
set_option maxHeartbeats 0
open ConLeche

abbrev TermT := Term.Term
partial def genTG (fuel : Nat) : G TermT := do
  let c ← nxt (if fuel == 0 then 3 else 11)
  if fuel == 0 then
    if c == 0 then return .bvar (← nxt 4) else if c == 1 then return .sort (← nxt 3) else return .prf
  else
    match c with
    | 0 => return .bvar (← nxt 5)
    | 1 => return .sort (← nxt 4)
    | 2 => let i ← nxt 6
           let bc : Term.BConst := [Term.BConst.nat, .natZero, .natSucc, .natRec, .punit, .empty][i]!
           let u ← nxt 3
           return .const bc [u, 1]
    | 3 | 4 => let f ← genTG (fuel - 1); let a ← genTG (fuel - 1); return .app f a
    | 5 => let f ← genTG (fuel - 1); let a ← genTG (fuel - 1); return .lam f a
    | 6 => let f ← genTG (fuel - 1); let a ← genTG (fuel - 1); return .pi f a
    | 7 => let f ← genTG (fuel - 1); let a ← genTG (fuel - 1); return .letE f a
    | 8 => let f ← genTG (fuel - 1); let a ← genTG (fuel - 1); return .eqE f a
    | 9 => return .fst (← genTG (fuel - 1))
    | _ => return .snd (← genTG (fuel - 1))
def termPool : List TermT := Id.run do
  let mut r : Rng := ⟨424242⟩
  let mut out : List TermT := [.bvar 0, .sort 0, .prf, .const .nat [], .app (.bvar 0) (.bvar 2), .lam (.sort 1) (.bvar 0), .bvar 40000]
  for i in [0:26] do
    let (t, r') := (genTG (1 + i % 4)).run r
    r := r'; out := out ++ [t]
  return out

def bigNats : List Nat := [0, 1, 2, 3, 7, 10, 63, 64, 65, 255, 256, 18446744073709551615, 18446744073709551616, 1267650600228229401496703205376]
def opNames : List Name := [natPredName, natAddName, natSubName, natMulName, natPowName, natDivName, natModName, natGcdName, natLandName,
  natLorName, natXorName, natShiftLeftName, natShiftRightName, natBeqName, natBleName, .str .anonymous "Nat.other"]

def allCases2 (fx : Fx) (p : Pool) : Lines := Id.run do
  let es := fx.es.toList
  let esM := stridel es 60
  let esS := stridel es 24
  let envs := fx.envs.toList.map (·.2)
  let eEs : List (Env × Expr) := fx.envEs.map fun (i, e) => (envs[i]!, e)
  let eEsM := stridel eEs 90
  let lvs := (lvHand ++ collectLevels (es.take 120)).eraseDups
  let lvsS := stridel lvs 10
  let nms := (nmHand ++ (collectNames es).take 14 ++ (envs.flatMap fun e => e.consts.take 6 |>.map (·.name))).eraseDups
  let nmsS := stridel nms 10
  let cis : List ConstantInfo := (envs.flatMap fun e => e.consts).eraseDups
  let cisM := stridel cis 70
  let cvs : List ConstantVal := cisM.map (·.toConstantVal)
  let recRules : List RecRule := (cis.flatMap fun c => match c with | .recInfo _ _ _ _ rs => rs | _ => []).eraseDups
  let rrM := stridel recRules 14
  let tbls : List ProjTable := (envs.flatMap fun e => e.tables).eraseDups
  let tblsM := stridel tbls 12
  let entries : List ProjEntry := tblsM.flatMap fun t => (List.range (t.numFields + 1)).take 4 |>.map t.entry
  let caps : List IndCaps := (cis.flatMap fun c => match c with | .indInfo _ k => [k] | _ => []).eraseDups
  let ctorNames : List Name := (cis.flatMap fun c => match c with | .ctorInfo v .. => [v.name] | _ => []).eraseDups
  let mut L : Lines := #[]
  -- ================= hashes (calibration of the opaque model, then the transcribed functions) =================
  let strs := ["", "a", "ab", "abcdefg", "abcdefgh", "abcdefghi", "Nat", "Nat.succ", "αβγ", "x\"y", "0123456789abcdef", "€uro", "𝔸"]
  L := L ++ L2 p "CL_mixHash" mixHash (cross W64 W64)
  L := L ++ L1 p "CL_String_hash" String.hash strs
  L := L ++ L1 p "CL_natBigHash" natBigHash [18446744073709551616, 18446744073709551617, 340282366920938463463374607431768211455, 340282366920938463463374607431768211456, 1267650600228229401496703205376, 123456789012345678901234567890123456789012345678901234567890]
  L := L ++ L1 p (hn "Name.hashData") Name.hashData nms
  L := L ++ L1 p (hn "Level.hashData") Level.hashData lvs
  L := L ++ L1 p (hn "levelHash") levelHash lvs
  L := L ++ L1 p (hn "levelsHash") levelsHash ([[], [.zero], [.param nameU, .succ .zero]] ++ (stridel lvs 8).map fun l => [l, .zero, l])
  L := L ++ L1 p (hn "natHash") natHash [0, 1, 2, 4294967296, 18446744073709551615, 18446744073709551616, 18446744073709551617, 340282366920938463463374607431768211456]
  L := L ++ L1 p (hn "Literal.hash") Literal.hash ([.natVal 0, .natVal 5, .natVal 18446744073709551615, .natVal 18446744073709551616, .strVal "", .strVal "abc", .strVal "αβ"] : List Literal)
  L := L ++ L1 p (hn "Expr.data") Expr.data es
  L := L ++ L1 p (hn "Expr.hash") Expr.hash es
  L := L ++ L1 p (hn "Expr.bvarBRaw") Expr.bvarBRaw es
  L := L ++ L1 p (hn "Expr.bvarB") Expr.bvarB es
  L := L ++ L2 p (hn "Expr.beq") Expr.beq (cross esS esS)
  -- bvarBoundGo from the empty map: (result, memo lookups at the subterms)  -- see Cases note; HashMap as a finite map
  -- ================= natOpResult (Nat/UInt coremap entries: - DIV MOD ** gcd land lor xor shifts) =================
  L := L ++ L3 p (hn "natOpResult") natOpResult (cross3 opNames bigNats bigNats |>.filter fun (c, a, b) =>
      !((c == natPowName || c == natShiftLeftName || c == natShiftRightName) && (b > 130 || (c == natPowName && a > 300 && b > 20))))
  L := L ++ L0 p (hn "Rules.natBinOpNames") Rules.natBinOpNames
  -- ================= Env / ConstantInfo =================
  L := L ++ L2 p (hn "Env.find?") Env.find? (cross envs nms)
  L := L ++ L2 p (hn "Env.findTable?") Env.findTable? ((envs.flatMap fun e => e.tables.map fun t => (e, t.structName)) ++ cross envs nms)
  L := L ++ L3 p (hn "Env.findProj?") Env.findProj? ((envs.flatMap fun e => e.tables.flatMap fun t => [0, t.numFields - 1, t.numFields, t.numFields + 1, 99].map fun i => (e, t.structName, i)) ++ cross3 envs nmsS [0, 1])
  L := L ++ L2 p (hn "ProjTable.entry") ProjTable.entry (cross tblsM [0, 1, 2, 3, 9])
  L := L ++ L1 p (hn "ConstantInfo.name") ConstantInfo.name cisM
  L := L ++ L1 p (hn "ConstantInfo.toConstantVal") ConstantInfo.toConstantVal cisM
  L := L ++ L2 p (hn "ConstantInfo.atLps") ConstantInfo.atLps (cross cisM [[], [nameU], [nameU, nameV, nameW]])
  L := L ++ L2 p (hn "ConstantVal.atLps") ConstantVal.atLps (cross cvs [[], [nameU], [nameU, nameV, nameW]])
  L := L ++ L3 p (hn "RecRuleFire.atLps") RecRuleFire.atLps (cross3 [[], [nameU], [nameU, nameV]] [[], [Level.zero], [.param nameW, .zero]]
      ([.plain, .levels [], .levels [.param nameV], .nested [.param nameU, .zero] [Expr.bvar 0, Expr.sort .zero]] : List RecRuleFire))
  L := L ++ L2 p (hn "recFireLevelCount") recFireLevelCount (cross rrM [[], [nameU], [nameU, nameV, nameW]])
  L := L ++ L5 p (hn "RecRule.iotaReduct") RecRule.iotaReduct (cross3 rrM [[], [nameU, nameV]] [[], [.zero, .succ .zero], [.param nameW]] |>.flatMap fun (r, ns, ls) => [0, 1, 3].map fun k => (r, ns, ls, k, [Expr.sort .zero, Expr.bvar 0, Expr.lit (.natVal 4), Expr.bvar 2]))
  L := L ++ L5 p (hn "RecRule.iotaReduct") RecRule.iotaReduct (cross3 rrM [[nameU]] [[.zero]] |>.flatMap fun (r, ns, ls) => [0, 2, 7].map fun k => (r, ns, ls, k, []))
  L := L ++ L7 p (hn "recFireComparands") recFireComparands (cross3 rrM [0, 1, 3] [[], [nameU]] |>.flatMap fun (r, k, ns) => [[], [Level.zero, .succ .zero]].flatMap fun ls => [[], [nameU, nameV]].flatMap fun ns2 => [[], [Expr.bvar 0, Expr.sort .zero]].flatMap fun es => [0, 2].map fun k2 => (r, k, ns, ls, ns2, es, k2))
  -- ================= expression-with-env functions =================
  L := L ++ L2 p (hn "Expr.constsResolve") Expr.constsResolve eEsM
  L := L ++ L1 p (hn "natLitStored") natLitStored envs
  L := L ++ L1 p (hn "natLitSupported") natLitSupported envs
  L := L ++ L1 p (hn "strLitStored") strLitStored envs
  L := L ++ L1 p (hn "strLitSupported") strLitSupported envs
  L := L ++ L2 p (hn "litToCtorIfNat") litToCtorIfNat (eEs ++ envs.flatMap fun e => [(e, Expr.lit (.natVal 0)), (e, Expr.lit (.natVal 3)), (e, Expr.lit (.strVal "a")), (e, Expr.bvar 0)])
  L := L ++ L2 p (hn "isCtorApp") isCtorApp eEs
  L := L ++ L2 p (hn "unfoldDefinition") unfoldDefinition eEs
  L := L ++ L2 p (hn "unitLikeShape") unitLikeShape eEs
  L := L ++ L2 p (hn "etaCtorPartial") etaCtorPartial eEs
  L := L ++ L3 p (hn "andRescueSlots") andRescueSlots (cross3 envs (andName :: ctorNames.take 6) [0, 1, 2])
  L := L ++ L3 p (hn "andRescueSlotsOf") (fun (x : EnvProj) n k => andRescueSlotsOf x.fn n k) (cross3 (envs.map fun e => (⟨e⟩ : EnvProj)) (andName :: nmsS) [0, 1, 2])
  L := L ++ L4 p (hn "iotaNoCert") (fun (x : EnvFind) b n k => iotaNoCert x.fn b n k) (cross3 (envs.map fun e => (⟨e⟩ : EnvFind)) [true, false] (nmsS ++ ctorNames.take 4) |>.flatMap fun (e, b, n) => [0, 1, 3].map fun k => (e, b, n, k))
  L := L ++ L2 p (hn "ctorFamily") (fun (x : EnvFind) n => ctorFamily x.fn n) (cross (envs.map fun e => (⟨e⟩ : EnvFind)) (ctorNames ++ nmsS))
  L := L ++ L2 p (hn "Model.ctorTypeFamily") (fun (x : EnvFind) c => Model.ctorTypeFamily x.fn c) (cross (envs.take 6 |>.map fun e => (⟨e⟩ : EnvFind)) cvs)
  L := L ++ L5 p (hn "etaRescueTable?") etaRescueTable? (cross3 ([none] ++ (tblsM.take 3).map some) [nameU, .str .anonymous "P"] (cross3 (cvs.take 3) (cvs.take 3) (caps.take 3) |>.map fun (a, b, c) => (a, b, c)) |>.map fun (t, n, (a, b, c)) => (t, n, a, b, c))
  L := L ++ L3 p (hn "projGuardRows") (fun (x : EnvFind) e ls => projGuardRows x.fn e ls) (cross3 (envs.take 8 |>.map fun e => (⟨e⟩ : EnvFind)) entries [[], [.zero], [.param nameU, .succ .zero]])
  L := L ++ L4 p (hn "ProjEntry.typeAt") ProjEntry.typeAt (cross3 entries [[], [.zero], [.param nameU, .succ .zero]] [[], [Expr.sort .zero], [Expr.bvar 1, Expr.lit (.natVal 2), Expr.sort .zero]] |>.flatMap fun (en, ls, as) => (esS.take 4).map fun e => (en, ls, as, e))
  L := L ++ L3 p (hn "peelPisW") (fun (x : EnvFind) k e => peelPisW x.fn k e) (eEsM.flatMap fun (env, e) => [0, 1, 2, 4].map fun k => ((⟨env⟩ : EnvFind), k, e))
  L := L ++ L3 p (hn "unwrapIdDefs") (fun (x : EnvFind) k e => unwrapIdDefs x.fn k e) (eEsM.flatMap fun (env, e) => [0, 1, 3].map fun k => ((⟨env⟩ : EnvFind), k, e))
  L := L ++ L3 p (hn "isProofFast") (fun (x : EnvFind) (t : EnvTable) e => isProofFast x.fn t.fn e) (eEs.map fun (env, e) => ((⟨env⟩ : EnvFind), (⟨env⟩ : EnvTable), e))
  L := L ++ L2 p (hn "typeSortPW") (fun (x : EnvFind) e => typeSortPW x.fn e) (eEs.map fun (env, e) => ((⟨env⟩ : EnvFind), e))
  L := L ++ L4 p (hn "typeSortPWGo") (fun (x : EnvFind) a b k => typeSortPWGo x.fn a b k) (eEsM.flatMap fun (env, e) => [0, 2].map fun k => ((⟨env⟩ : EnvFind), e, e, k))
  L := L ++ L3 p (hn "headProofPW") (fun (x : EnvFind) (t : EnvTable) e => headProofPW x.fn t.fn e) (eEs.map fun (env, e) => ((⟨env⟩ : EnvFind), (⟨env⟩ : EnvTable), e))
  L := L ++ L3 p (hn "proofPW") (fun (x : EnvFind) (t : EnvTable) e => proofPW x.fn t.fn e) (eEs.map fun (env, e) => ((⟨env⟩ : EnvFind), (⟨env⟩ : EnvTable), e))
  L := L ++ L5 p (hn "headTypePW") (fun (x : EnvFind) a b c d => headTypePW x.fn a b c d) (eEsM.flatMap fun (env, e) => [(0, 0), (1, 2)].map fun (k, j) => ((⟨env⟩ : EnvFind), e, k, e, j))
  L := L ++ L1 p (hn "residualPW") residualPW ([none] ++ esM.map some)
  L := L ++ L1 p (hn "formerZ") formerZ cvs
  L := L ++ L1 p (hn "formerResSort") formerResSort es
  L := L ++ L2 p (hn "formerNeverZero") formerNeverZero (cross cvs [[], [.zero], [.succ .zero, .param nameU]])
  L := L ++ L1 p (hn "litShapeOk") litShapeOk cisM
  -- Option ConstantInfo -> Bool recognisers of the pinned basis
  let relNames := [natName, natZeroName, natSuccName, charName, stringName, listName, listNilName, listConsName, charOfNatName, stringOfListName, eqName]
  let opts2 : List (Option ConstantInfo) := (cross envs relNames).map (fun (e, n) => e.find? n) ++ [none, some natA, some natZeroA, some natSuccA, some eqA, some falseA] ++ cisM.map some
  L := L ++ L1 p (hn "natIndOk") natIndOk opts2
  L := L ++ L1 p (hn "natZeroOk") natZeroOk opts2
  L := L ++ L1 p (hn "natSuccOk") natSuccOk opts2
  L := L ++ L1 p (hn "charTyOk") charTyOk opts2
  L := L ++ L1 p (hn "listTyOk") listTyOk opts2
  L := L ++ L1 p (hn "listNilTyOk") listNilTyOk opts2
  L := L ++ L1 p (hn "listConsTyOk") listConsTyOk opts2
  L := L ++ L1 p (hn "charOfNatTyOk") charOfNatTyOk opts2
  L := L ++ L1 p (hn "stringTyOk") stringTyOk opts2
  L := L ++ L1 p (hn "stringOfListTyOk") stringOfListTyOk opts2
  L := L ++ L1 p (hn "pinnedInfo") pinnedInfo (relNames ++ [quotName, quotMkName, quotLiftName, quotIndName, quotSoundName, emptyName, falseName, andName, (.str .anonymous "other")])
  -- ================= Verify / Term / Semantics =================
  L := L ++ L2 p (hn "Verify.levelParamsAt") Verify.levelParamsAt (cross envs nms)
  L := L ++ L3 p (hn "Verify.natLitT") Verify.natLitT (cross3 [Term.Term.bvar 0, .sort 1] [Term.Term.bvar 1, .prf] [0, 1, 4])
  L := L ++ L2 p (hn "Verify.projNV") Verify.projNV (cross [0, 1, 3] (termPool.take 6))
  L := L ++ L6 p (hn "Verify.charListT") Verify.charListT (cross [[], ['a'], ['a', 'α', '€'], ['\n', 'z']] ([(Term.Term.bvar 0, Term.Term.bvar 1, Term.Term.sort 0, Term.Term.prf, Term.Term.bvar 2)]) |>.map fun (cs, (a, b, c, d, e)) => (a, b, c, d, e, cs))
  L := L ++ L3 p (hn "Verify.openRev") Verify.openRev (cross3 [0, 2] [0, 1, 3] esM)
  L := L ++ (cross3 [([] : List Name), [nameU], [nameU, nameV]] [([] : List Name), [nameW], [nameV, nameU, nameW]] tblHand |>.flatMap fun (a, b, t) => [nameU, nameV, nameW].map fun n => (a, b, t, n)).toArray.map fun (a, b, t, n) =>
      (⟨hn "Verify.pinVal", [sx p a, sx p b, sx p t, sx p n], sx p (Verify.pinVal a b t.fn n)⟩ : Line)
  L := L ++ L2 p (hn "Verify.pinnedStructT") (fun n (t : NatTbl) => Verify.pinnedStructT n t.fn) (cross (relNames ++ [quotName, emptyName, falseName, andName, natName.str "rec", emptyName.str "rec"]) tblHand)
  L := L ++ L5 p (hn "Verify.denote") (fun (x : PinFn) env (t : NatTbl) k e => Verify.denote x.fn env t.fn k e)
      ((eEsM.take 60).flatMap fun (env, e) => [0, 2].map fun k => (PinFn.mk 0, env, tblHand[3]!, k, e))
  -- term functions
  L := L ++ L2 p (hn "Term.Term.mkAppN") Term.Term.mkAppN (cross (termPool.take 6) [[], [Term.Term.bvar 0], [Term.Term.sort 1, Term.Term.prf, Term.Term.bvar 3]])
  L := L ++ L3 p (hn "Term.Term.liftN") (fun a b c => Term.Term.liftN a b c) (cross3 [0, 1, 3] termPool [0, 1, 2])
  L := L ++ L3 p (hn "Term.Term.inst") (fun a b c => Term.Term.inst a b c) (cross3 (termPool.take 18) (termPool.take 6) [0, 1, 2])
  L := L ++ L2 p (hn "Term.Term.instRevChain") Term.Term.instRevChain (cross [[], [Term.Term.sort 0], [Term.Term.bvar 0, Term.Term.prf], [Term.Term.sort 1, Term.Term.sort 2, Term.Term.bvar 1]] termPool)
  L := L ++ L2 p (hn "Term.Term.peelPis") Term.Term.peelPis (cross termPool [[], [Term.Term.bvar 0], [Term.Term.bvar 0, Term.Term.sort 1]])
  L := L ++ L2 p (hn "Semantics.mkLamsAV") Semantics.mkLamsAV (cross [[], [Term.Term.sort 0], [Term.Term.bvar 0, Term.Term.prf, Term.Term.sort 3]] termPool)
  L := L ++ L2 p (hn "Semantics.mkPisAV") Semantics.mkPisAV (cross [[], [Term.Term.sort 0], [Term.Term.bvar 0, Term.Term.prf, Term.Term.sort 3]] termPool)
  L := L ++ L2 p (hn "Term.lv") Term.lv (cross [[], [5], [1, 2, 3]] [0, 1, 2, 5])
  L := L ++ L1 p (hn "Term.levMax") Term.levMax [[], [0], [3, 1, 2], [0, 0], [7, 9]]
  L := L ++ L1 p (hn "Term.tupleIdxSort") Term.tupleIdxSort [[], [0], [3, 1, 2], [7, 9]]
  L := L ++ L2 p (hn "Term.tupleFamSort") Term.tupleFamSort (cross [0, 1, 2, 5] [[], [0], [3, 1, 2], [7, 9]])
  return L
