(* trusted_dump.sml -- used by verify.sh:  TD_TRUSTED_FILE=<file of theory names> TD_OUT=<file> TD_HLIB=<harness/hlib.sml> hol < trusted_dump.sml
   (run in a directory whose load path reaches the theories).  Writes one line per axiom, definition and stored theorem of every listed
   theory:  theory TAB kind TAB name TAB tags TAB raw statement   (raw = every constant with its defining theory and type, no notation,
   so the text does not depend on grammars or overloads).  verify.sh compares the dump of the session that checks the top theorems
   (the theory files the proofs were built against) with the dump of a fresh rebuild of the frozen sources.  Ends with TDDONE on stdout. *)
fun env n = case OS.Process.getEnv n of SOME s => s | NONE => "";
val _ = use (env "TD_HLIB");
val trusted = let val i = TextIO.openIn (env "TD_TRUSTED_FILE") val x = TextIO.inputAll i in TextIO.closeIn i; String.tokens Char.isSpace x end;
val _ = List.app (fn t => load (t ^ "Theory")) trusted;
val out = TextIO.openOut (env "TD_OUT");
fun line t kind (n, th) =
  TextIO.output (out, t ^ "\t" ^ kind ^ "\t" ^ n ^ "\t" ^ tags th ^ "\t" ^
                      String.concatWith ", " (map raw_tm (Thm.hyp th)) ^ " |- " ^ raw_tm (Thm.concl th) ^ "\n");
val n = ref 0;
val _ = List.app (fn t =>
          (List.app (fn x => (n := !n + 1; line t "axiom" x)) (DB.axioms t);
           List.app (fn x => (n := !n + 1; line t "definition" x)) (DB.definitions t);
           List.app (fn x => (n := !n + 1; line t "theorem" x)) (DB.theorems t))) trusted;
val _ = TextIO.closeOut out;
val _ = print ("TDDONE\t" ^ Int.toString (length trusted) ^ " theories\t" ^ Int.toString (!n) ^ " entries\n");
val _ = OS.Process.exit OS.Process.success;
