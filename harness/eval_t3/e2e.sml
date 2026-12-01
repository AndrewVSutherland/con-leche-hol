(* end-to-end mode: usage  E2E=<golden e2e tsv> CASES=name1,name2 TMO=secs OUT=<file> hol < e2e.sml
   each line: name TAB declarations(S-expr) TAB Lean's result of `Cached.checkDecls .verified [] maxNatSizeDefault ds`.
   HOL: CL_Cached_checkDecls CL_CheckMode_verified [] 134217728 ds, EVAL, printed in the same grammar, compared as strings. *)
val _ = use "core.sml";
val e2efile = env "E2E" "golden/e2e.tsv";
val cases = case OS.Process.getEnv "CASES" of SOME s => String.tokens (fn c => c = #",") s | NONE => [];
val tmo = case Option.mapPartial Int.fromString (OS.Process.getEnv "TMO") of SOME n => n | NONE => 600;
val out = TextIO.openOut (env "OUT" "/tmp/eval_t3_e2e.txt");
val chk = ``CL_Cached_checkDecls CL_CheckMode_verified [] 134217728``;
val dsTy = ``:CL_Declaration list``;
val _ = List.app (fn l =>
  case tabs l of
    [name, ds, expected] =>
      if not (null cases) andalso not (List.exists (fn c => c = name) cases) then () else
      let val t0 = Time.now ()
          val (ok, got) = (let val tm = mk_comb (chk, dec dsTy (parse_sx ds))
                               val g = pr (rhs (concl (with_timeout tmo (QCONV EVAL) tm)))
                           in (g = expected, g) end)
                          handle TIMEOUT => (false, "TIMEOUT " ^ Int.toString tmo ^ "s") | Fail s => (false, "ERROR " ^ s) | e => (false, "EXN " ^ General.exnMessage e)
          val secs = Real.fmt (StringCvt.FIX (SOME 1)) (Time.toReal (Time.- (Time.now (), t0)))
          val short = if size got > 150 then String.substring (got, 0, 150) ^ "..." else got
      in print ("\nE2E\t" ^ name ^ "\t" ^ (if ok then "EQUAL" else "DIFF") ^ "\t" ^ secs ^ "s\t" ^ (if ok then "" else short) ^ "\n");
         if ok then () else TextIO.output (out, "MISMATCH " ^ name ^ "\n  hol:  " ^ got ^ "\n  lean: " ^ expected ^ "\n");
         TextIO.flushOut out; (!reset_hook) (); memo := Redblackmap.mkDict String.compare end
  | _ => ()) (readLines e2efile);
val _ = TextIO.closeOut out;
