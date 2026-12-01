(* Used by verify.sh:  hol < verify_top.sml   (run in the top theory's directory;
   env: VT_TOP VT_THMS VT_SECONDARY VT_STMTS VT_AXIOMS VT_HLIB  and  VT_TRUSTED_FILE (theory names of the tier's frozen trusted scripts),
   VT_REPO_FILE (theory names of EVERY *Script.sml of the scratch tree; whitespace separated))
   Statement text is parsed with a grammar built ONLY from the trusted theories (Parse.parse_from_grammars (Parse.merge_grammars TRUSTED)); every
   constant / type operator of a top theorem must be defined in a trusted theory or in a theory that is not part of this repository.
   Prints lines  VCHECK<TAB>name<TAB>PASS|FAIL<TAB>detail  and  VDONE  at the very end. *)
fun env n = case OS.Process.getEnv n of SOME s => s | NONE => "";
fun vc name ok detail = print ("VCHECK\t" ^ name ^ "\t" ^ (if ok then "PASS" else "FAIL") ^ "\t" ^ detail ^ "\n");
fun toks f = if f = "" then [] else (let val i = TextIO.openIn f val x = TextIO.inputAll i in TextIO.closeIn i; String.tokens Char.isSpace x end) handle _ => [];
fun mem x l = List.exists (fn y => y = x) l;
fun uniq_sorted l = let fun ins (x, []) = [x] | ins (x, y :: ys) = if x = y then y :: ys else if String.< (x, y) then x :: y :: ys else y :: ins (x, ys)
                    in List.foldl ins [] l end;
val top = env "VT_TOP";
val trusted = toks (env "VT_TRUSTED_FILE");
val repo = toks (env "VT_REPO_FILE");
val untrusted_repo = List.filter (fn t => not (mem t trusted)) repo;       (* repository theories that are NOT frozen-trusted *)
val thmnames = String.tokens Char.isSpace (env "VT_THMS");
val allowed = String.tokens Char.isSpace (env "VT_AXIOMS");     (* "thy:NAME" *)
val _ = (load (top ^ "Theory")) handle e =>
          (vc "load-top" false (top ^ ": " ^ General.exnMessage e); print "VDONE\n"; OS.Process.exit OS.Process.failure);
val _ = vc "load-top" true (top ^ "Theory loaded");
(* statements file: `#` comment lines; `== NAME` starts a term that runs to the next `==` line (same parser as trusted_checks.sml) *)
fun readAll f = let val i = TextIO.openIn f val s = TextIO.inputAll i in TextIO.closeIn i; s end;
fun split [] cur acc = rev (case cur of NONE => acc | SOME c => c :: acc)
  | split (l :: ls) cur acc =
      if String.isPrefix "== " l then
        split ls (SOME (String.extract (l, 3, NONE), [])) (case cur of NONE => acc | SOME c => c :: acc)
      else if String.isPrefix "#" l then split ls cur acc
      else split ls (Option.map (fn (n, b) => (n, l :: b)) cur) acc;
val stmts = map (fn (n, b) => (String.concatWith "" (String.tokens Char.isSpace n), String.concatWith "\n" (rev b)))
                (split (String.fields (fn c => c = #"\n") (readAll (env "VT_STMTS"))) NONE []);
val allok = ref true;
fun fail () = allok := false;
fun check name ok detail = (if ok then () else fail (); vc name ok detail);
(* grammar from the trusted theories ONLY: untrusted Overloads / abbreviations / same-named constants cannot influence the parse.
   (a name unknown to this grammar parses as a free variable; the closedness check below then fails.)  Parsing happens BEFORE hlib
   changes any printing/parsing trace. *)
val _ = check "trusted:given" (not (null trusted) andalso not (null repo))
        (Int.toString (length trusted) ^ " trusted theories, " ^ Int.toString (length repo) ^ " repository theories (" ^ Int.toString (length untrusted_repo) ^ " not trusted)");
val _ = List.app (fn t => (load (t ^ "Theory")) handle e => check ("trusted:load:" ^ t) false (General.exnMessage e)) trusted;
val tmParse = SOME (#2 (Parse.parse_from_grammars (Parse.merge_grammars trusted)))
              handle e => (check "trusted:grammar" false ("Parse.merge_grammars failed: " ^ General.exnMessage e); NONE);
val _ = if isSome tmParse then vc "trusted:grammar" true "statements parsed with Parse.parse_from_grammars (Parse.merge_grammars TRUSTED)" else ();
val parsed = map (fn (n, s) => case tmParse of NONE => (n, NONE, "no trusted grammar")
                  | SOME p => (let val t = p [QUOTE s] in (n, SOME t, "") end handle e => (n, NONE, General.exnMessage e))) stmts;
val _ = use (env "VT_HLIB");
(* ancestors of every trusted theory must not contain a repository theory outside TRUSTED *)
val bad_anc = List.concat (map (fn t => map (fn a => t ^ "<-" ^ a) (List.filter (fn a => mem a untrusted_repo) (Theory.ancestry t))) trusted)
              handle e => ["exception: " ^ General.exnMessage e];
val _ = check "trusted:ancestors" (null bad_anc) (if null bad_anc then Int.toString (length trusted) ^ " trusted theories have no untrusted repository ancestor"
                                                  else "trusted theory has untrusted repository ancestor: " ^ String.concatWith ", " (List.take (bad_anc, Int.min (6, length bad_anc))));
(* constants and type operators of a term, with their defining theories *)
fun tyops ty = if Type.is_vartype ty then [] else
  let val {Thy, Tyop, Args} = Type.dest_thy_type ty in ("type " ^ Thy ^ "." ^ Tyop) :: List.concat (map tyops Args) end;
fun consts_of t =
  if Term.is_var t then tyops (Term.type_of t)
  else if Term.is_const t then let val {Thy, Name, Ty} = Term.dest_thy_const t in ("const " ^ Thy ^ "." ^ Name) :: tyops Ty end
  else if Term.is_comb t then let val (f, x) = Term.dest_comb t in consts_of f @ consts_of x end
  else let val (v, b) = Term.dest_abs t in consts_of v @ consts_of b end;
fun thy_of s = (case String.fields (fn c => c = #" ") s of
                    [_, r] => hd (String.fields (fn c => c = #".") r) | _ => "?");

fun one n =
  let
    val pe = List.find (fn (m, _, _) => m = n) parsed
    val want = Option.join (Option.map #2 pe)
    val perr = case pe of SOME (_, _, e) => e | NONE => "no statement of that name in the statements file"
    val th = DB.fetch top n handle _ => (check ("thm:" ^ n ^ ":found") false ("not in " ^ top); raise Fail "nothing")
    val _ = check ("thm:" ^ n ^ ":found") true (top ^ "." ^ n)
    val _ = print ("THEOREM\t" ^ top ^ "." ^ n ^ "\n  pretty: " ^ stmt th ^ "\n  raw:    " ^
                   String.concatWith ", " (map raw_tm (Thm.hyp th)) ^ " |- " ^ raw_tm (Thm.concl th) ^ "\n")
    val _ = check ("thm:" ^ n ^ ":no-hyps") (null (Thm.hyp th)) (Int.toString (length (Thm.hyp th)) ^ " hypotheses")
    val _ = case want of
        NONE => check ("thm:" ^ n ^ ":statement") false ("statement not parsable with the trusted-only grammar: " ^ perr)
      | SOME w => let val closed = null (Term.free_vars w)
                      val eq = Term.aconv (Thm.concl th) w
                  in check ("thm:" ^ n ^ ":statement") (closed andalso eq)
                       ((if closed then "" else "statement text has free variables under the trusted-only grammar (unknown names?): " ^
                           String.concatWith ", " (map (fn v => #1 (Term.dest_var v)) (Term.free_vars w)) ^ "; ") ^
                        "conclusion " ^ (if eq then "is" else "is NOT") ^ " alpha-equivalent to the statements-file term parsed with the trusted-only grammar; file term: " ^ raw_tm w) end
    (* origin of every constant / type operator of the conclusion *)
    val orig = uniq_sorted (consts_of (Thm.concl th))
    val thys = uniq_sorted (map thy_of orig)
    val offend = List.filter (fn c => mem (thy_of c) untrusted_repo) orig
    val _ = print ("VDEFTHYS\t" ^ top ^ "." ^ n ^ "\t" ^ String.concatWith ", " thys ^ "\n")
    val _ = check ("thm:" ^ n ^ ":origin") (null offend)
            (if null offend then Int.toString (length orig) ^ " constants/type operators, all defined in trusted or non-repository theories"
             else "defined in UNTRUSTED repository theories: " ^ String.concatWith ", " offend)
    val (orcs, axs) = Tag.dest_tag (Thm.tag th)
    val _ = check ("thm:" ^ n ^ ":tags") (orcs = ["DISK_THM"] andalso null axs)
                  ("oracles=[" ^ String.concatWith "," orcs ^ "] axioms=[" ^ String.concatWith "," axs ^ "]")
  in () end handle Fail _ => () | e => check ("thm:" ^ n ^ ":exception") false (General.exnMessage e);
val _ = app one thmnames;
(* secondary statements: absent from the top theory = reported, not failed; present = checked exactly like the primary ones *)
val secondary = String.tokens Char.isSpace (env "VT_SECONDARY");
val _ = app (fn n => if ((DB.fetch top n; true) handle _ => false)
                     then (print ("VSECONDARY\t" ^ n ^ "\tPRESENT\n"); one n)
                     else print ("VSECONDARY\t" ^ n ^ "\tABSENT\n")) secondary;
val _ = check "statements:non-empty" (not (null thmnames)) (Int.toString (length thmnames) ^ " top theorems");
(* parser-free statements (optional, VT_EXPECT = harness/expect/<tier>.sml): the file binds `expected : (string * term) list`, terms built
   with EX_C (a constant by defining theory and name) and EX_inst; each must be alpha-equivalent to the theorem of that name if it is
   in the top theory (a secondary theorem that is absent is skipped). *)
fun EX_C thy name = Term.prim_mk_const {Thy = thy, Name = name};
fun EX_inst tm ty = Term.inst (Type.match_type (Term.type_of tm) ty) tm;
val expected : (string * term) list = [];
val _ = if env "VT_EXPECT" = "" then () else
  (use (env "VT_EXPECT")) handle e => check "expect:load" false (General.exnMessage e);
val _ = if env "VT_EXPECT" = "" then () else
  (check "expect:given" (not (null expected)) (Int.toString (length expected) ^ " hand-built statements in " ^ env "VT_EXPECT");
   List.app (fn (n, tm) =>
     case (SOME (DB.fetch top n) handle _ => NONE) of
       NONE => if mem n thmnames then check ("thm:" ^ n ^ ":handbuilt") false "theorem not in the top theory" else print ("VEXPECT\t" ^ n ^ "\tABSENT\n")
     | SOME th => check ("thm:" ^ n ^ ":handbuilt") (null (Thm.hyp th) andalso Term.aconv (Thm.concl th) tm andalso null (Term.free_vars tm))
                        "no hypotheses and conclusion alpha-equivalent to the term built constant by constant (defining theories explicit, no parser)") expected);

val thys = Lib.sort (fn a => fn b => String.<=(a,b)) (top :: Theory.ancestry top);
val _ = print ("ANCESTRY\t" ^ String.concatWith " " thys ^ "\n");
val axs = List.concat (map (fn t => map (fn (n, th) => (t, n, th)) (sortby (DB.axioms t))) thys);
val _ = app (fn (t, n, th) => print ("AXIOM\t" ^ t ^ "\t" ^ n ^ "\t" ^ stmt th ^ "\n")) axs;
(* every definition and stored theorem of every ancestor (HOL's library included): no oracle tag other than DISK_THM, no axiom tag *)
val nall = ref 0;
val badtags = List.concat (map (fn t => List.mapPartial (fn (n, th) =>
      let val (os, ax) = Tag.dest_tag (Thm.tag th) in
        nall := !nall + 1;
        if List.all (fn s => s = "DISK_THM") os andalso null ax then NONE else SOME (t ^ "." ^ n ^ "[" ^ String.concatWith "," (os @ ax) ^ "]") end)
      (DB.definitions t @ DB.theorems t)) thys);
val _ = check "ancestry:tags" (null badtags)
        (Int.toString (!nall) ^ " definitions and theorems in " ^ Int.toString (length thys) ^ " theories; with an oracle tag other than DISK_THM or an axiom tag: [" ^
         String.concatWith ", " (List.take (badtags, Int.min (8, length badtags))) ^ "]");
val unexpected = List.filter (fn (t, n, _) => not (List.exists (fn a => a = t ^ ":" ^ n) allowed)) axs;
val _ = check "axioms:allow-list" (null unexpected)
        (Int.toString (length axs) ^ " axioms in " ^ Int.toString (length thys) ^ " theories; unexpected: [" ^
         String.concatWith ", " (map (fn (t, n, _) => t ^ "." ^ n) unexpected) ^ "]");
val _ = print ("VERSION\t" ^ version_string () ^ "\n");
val _ = print "VDONE\n";
val _ = OS.Process.exit OS.Process.success;
