def writeGolden (dir : String) (fx : Fx) (p : Pool) (ls : Lines) : IO Unit := do
  IO.FS.createDirAll dir
  let mut byFn : Std.HashMap String (Array String) := {}
  let mut order : Array String := #[]
  for l in ls do
    let line := "\t".intercalate ((if l.fn.startsWith "PROBE:" then "PROBE" else l.fn) :: l.args ++ [l.res])
    match byFn.get? l.fn with
    | none => byFn := byFn.insert l.fn #[line]; order := order.push l.fn
    | some a => byFn := byFn.insert l.fn (a.push line)
  for fn in order do
    let a := stridel ((byFn.get? fn).getD #[]).toList 420 |>.toArray   -- per-function cap (deterministic stride keeps the spread)
    IO.FS.writeFile (dir ++ "/" ++ (fn.replace ":" "_") ++ ".tsv") ("\n".intercalate a.toList ++ "\n")
  let mut pool : Array String := #[]
  for i in [0:fx.es.size] do pool := pool.push s!"@E{i}\t{sxEntry p fx.es[i]!}"
  for i in [0:p.ev.size] do pool := pool.push s!"@V{i}\t{sxEnvRaw p p.ev[i]!}"
  IO.FS.writeFile (dir ++ "/pool.tsv") ("\n".intercalate pool.toList ++ "\n")
  let mut prov : Array String := #[]
  for i in [0:fx.es.size] do prov := prov.push s!"@E{i}\t{fx.prov[i]!}"
  for i in [0:fx.envs.size] do prov := prov.push s!"@V{i}\treal: env after folding tests/e2e/{fx.envs[i]!.1}.ndjson (prelude + file, the checker's declStep)"
  IO.FS.writeFile (dir ++ "/../provenance.tsv") ("\n".intercalate prov.toList ++ "\n")

def main (args : List String) : IO Unit := do
  let e2e := args.getD 0 "tests/e2e"
  let dir := args.getD 1 "golden"
  let fx ← mkFx e2e
  let mut ex : Std.HashMap Expr Nat := {}
  for i in [0:fx.es.size] do ex := ex.insert fx.es[i]! i
  let p : Pool := { ex := ex, exs := fx.es, ev := fx.envs.map (·.2) }
  let ls := allCases fx p ++ allCases2 fx p ++ allCases0 p ++ allCases3 fx p ++ allProbes p ++ allCasesP fx p
  writeGolden dir fx p ls
  IO.println s!"files={fx.nFiles} decls={fx.nDecls} pool exprs={fx.es.size} envs={fx.envs.size} cases={ls.size}"
