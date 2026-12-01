(* HOL4 side of harness/eval_prelude: the 41 hand-written definitions of trusted_t3/CLT3_PreludeScript.sml against Lean.
   Run by run.sh:   GOLDEN=<dir> OUT=<file> [ONLY=f1,f2] [MAXCASES=n] [TIMEOUT=s] [SHOWDEF=thm1,thm2] hol < eval.sml
   in a directory whose Holmakefile INCLUDES reach CLT_PreludeTheory, CLT_Kernel_NameTheory (trusted_t2) and ONE CLT3_PreludeTheory
   (trusted_t3 for the real run; a scratch directory with a mutated copy for mutate.sh).  Only these three trusted theories are loaded,
   so the same script runs against a mutated copy of CLT3_Prelude (the other T3 theories would not link against it).

   golden/<const>.tsv: lines   CONST[:hol type] TAB arg1 TAB .. TAB argN TAB expected
   - CONST is the HOL constant; every type variable is instantiated to num, unless the constant is followed by `:<type>`, the type
     instance to evaluate (e.g. CL_List_forM_exc at unit, CL_HashMap_getD at CL_Name keys);
   - arguments and the expected result are S-expressions in the grammar of harness/eval_t2/Head.lean (numbers, T/F, strings "abc" or
     (s 955 ..), lists [a b], none/(some a), (pair a b), constructors (ok a)/(error e)/(str p "x")/anonymous, (c 955) = Char), plus
       unit                    the value of PUnit / unit
       (tbl [(pair k v) ..] d) a function: the first entry whose key equals the argument, else d (values may be tables: curried functions)
       (inserts [(pair k v) ..])  the finite map FEMPTY |+ (k1,v1) |+ .. (Lean: HashMap.insert in the same order)
       (natrepr) = CL_Nat_repr, (id) = I, (stepfn mul bad) = \b a. if a = bad then error (b + 1000*a) else ok (b*mul + a)   (named test functions,
       defined identically in Prelude.lean)
   Each argument is decoded at the constant's domain type, the application is evaluated with EVAL, the normal form is printed in the
   same grammar and compared as a string with Lean's result.  The S-expression parser, decoder and printer are those of
   harness/eval_t3/core.sml (copied, cut down to the types that occur here, with the generic `tbl`, `inserts`, `unit` added). *)
val _ = List.app load ["CLT_PreludeTheory", "CLT_Kernel_NameTheory", "CLT3_PreludeTheory", "finite_mapTheory", "finite_mapSyntax", "oneSyntax", "stringSyntax", "wordsLib", "intLib"];
val _ = (intLib.deprecate_int (); numLib.prefer_num ());
fun env v d = case OS.Process.getEnv v of SOME x => x | NONE => d;

(* ---------- test-side EVAL rules, all kernel-proved here (no oracle, nothing added to the trusted theories) ----------
   (1) CL_Char is an abstract type (new_type_definition): EVAL needs  toNat (ofNatAux n) = n  and  ofNatAux m = ofNatAux n <=> m = n  on valid
       code points (same statements as harness/eval_t3/CL_EvalLemmasScript.sml);
   (2) HOL4's theorems  k DIV 0 = 0,  k MOD 0 = k  (Lean's Nat semantics; only reached by CL_Nat_toDigits/toDigitsCore at base 0);
   (3) injectivity/distinctness of the CL_ datatypes (for `=` on CL_Name keys). *)
val CL_Char_toNat_ofNatAux = prove (
  ``!n. n < 55296 \/ 57343 < n /\ n < 1114112 ==> CL_Char_toNat (CL_Char_ofNatAux n) = n``,
  rw [] >> irule (iffLR (BETA_RULE (CONJUNCT2 CLT_PreludeTheory.CL_Char_bij))) >> simp []);
val CL_Char_ofNatAux_eq_compute = prove (
  ``!m n. CL_Char_ofNatAux m = CL_Char_ofNatAux n <=>
          if (m < 55296 \/ 57343 < m /\ m < 1114112) /\ (n < 55296 \/ 57343 < n /\ n < 1114112) then m = n
          else CL_Char_ofNatAux m = CL_Char_ofNatAux n``,
  rpt gen_tac >> IF_CASES_TAC >> simp_tac std_ss [] >>
  pop_assum (fn th => assume_tac (CONJUNCT1 th) >> assume_tac (CONJUNCT2 th)) >>
  eq_tac >> simp [] >> disch_tac >>
  `CL_Char_toNat (CL_Char_ofNatAux m) = m /\ CL_Char_toNat (CL_Char_ofNatAux n) = n`
    by (conj_tac >> irule CL_Char_toNat_ofNatAux >> asm_simp_tac std_ss []) >>
  metis_tac []);
val CL_Char_toNat_ofNatAux_compute = prove (
  ``!n. CL_Char_toNat (CL_Char_ofNatAux n) =
        if n < 55296 \/ 57343 < n /\ n < 1114112 then n else CL_Char_toNat (CL_Char_ofNatAux n)``,
  rw [] >> irule CL_Char_toNat_ofNatAux >> simp []);
val _ = if env "NOCHAR" "" = "" then computeLib.add_funs [CL_Char_ofNatAux_eq_compute, CL_Char_toNat_ofNatAux_compute] else ();
val _ = if env "NODIV0" "" = "" then computeLib.add_funs [arithmeticTheory.DIV_0, arithmeticTheory.MOD_0] else ();
val _ = List.app (fn ti => (case TypeBasePure.one_one_of ti of SOME th => computeLib.add_funs [th] | NONE => ();
                            case TypeBasePure.distinct_of ti of SOME th => computeLib.add_funs [th] | NONE => ()))
          (List.filter (fn ti => String.isPrefix "CL_" (#Tyop (dest_thy_type (TypeBasePure.ty_of ti)))) (TypeBase.elts ()));
val _ = print "RULES-OK\n";
(* which CLT3_Prelude was loaded (mutation runs print the mutated definition here) *)
val _ = List.app (fn n => print ("SHOWDEF " ^ n ^ ": " ^ thm_to_string (DB.fetch "CLT3_Prelude" n) ^ "\n") handle _ => print ("SHOWDEF " ^ n ^ ": not found\n"))
          (String.tokens (fn c => c = #",") (env "SHOWDEF" ""));

exception TIMEOUT;
(* one watchdog thread: interrupts the main thread when the current case runs past its deadline *)
val deadline : Time.time option ref = ref NONE;
val main_thread = Thread.self ();
val _ = Thread.fork (fn () => let fun loop () = (OS.Process.sleep (Time.fromMilliseconds 500);
                                  (case !deadline of SOME d => if Time.> (Time.now (), d) then (deadline := NONE; Thread.interrupt main_thread) else () | NONE => ());
                                  loop ()) in loop () end, []);
fun with_timeout secs f x =
  let val _ = deadline := SOME (Time.+ (Time.now (), Time.fromSeconds (LargeInt.fromInt secs)))
      val r = (f x) handle Interrupt => (deadline := NONE; raise TIMEOUT) | e => (deadline := NONE; raise e)
      val _ = deadline := NONE
  in r end;

(* ---------- the seven Char functions outside the region whose code points are ALL golden inputs ----------
   golden/ holds every code point of R = [0, 0x2D00) u [0x1D400, 0x1D800) (11520 + 1024 scalar values).  Prelude.lean runs the seven Lean functions on
   each of the other 1,099,520 scalar values: all false, toUpper c = c (golden/LEAN_CROSSCHECKS.txt).  Here the same statement is PROVED of the seven HOL
   definitions (kernel-checked, test side; tag DISK_THM only), so equality on the golden inputs gives equality on every scalar value.
   One line  REGION <constant> PROVED|FAILED  each; run.sh requires the seven PROVED. *)
val _ =
  let fun d n = DB.fetch "CLT3_Prelude" n
      val defs = map d ["CL_Char_isAlpha_def", "CL_Char_isAlphanum_def", "CL_Char_toUpper_def", "CL_Lean_isLetterLike_def",
                        "CL_Lean_isSubScriptAlnum_def", "CL_Lean_isIdFirst_def", "CL_Lean_isIdRest_def"]
      fun goal body = ``!c. ~(CL_Char_toNat c < 11520 \/ 119808 <= CL_Char_toNat c /\ CL_Char_toNat c < 120832) ==> ^body``
      val goals = [("CL_Char_isAlpha", goal ``~CL_Char_isAlpha c``), ("CL_Char_isAlphanum", goal ``~CL_Char_isAlphanum c``),
                   ("CL_Char_toUpper", goal ``CL_Char_toUpper c = c``), ("CL_Lean_isLetterLike", goal ``~CL_Lean_isLetterLike c``),
                   ("CL_Lean_isSubScriptAlnum", goal ``~CL_Lean_isSubScriptAlnum c``), ("CL_Lean_isIdFirst", goal ``~CL_Lean_isIdFirst c``),
                   ("CL_Lean_isIdRest", goal ``~CL_Lean_isIdRest c``)]
      val tac = gen_tac >> REWRITE_TAC defs >> CONV_TAC (DEPTH_CONV pairLib.let_CONV) >> BETA_TAC >> rw [] >> DECIDE_TAC
  in List.app (fn (nm, g) =>
       let val r = (let val th = with_timeout 120 (fn () => prove (g, tac)) ()
                        val (ors, axs) = Tag.dest_tag (Thm.tag th)
                    in if null axs andalso List.all (fn s => s = "DISK_THM") ors andalso null (hyp th) andalso aconv (concl th) g then "PROVED" else "FAILED (tags)" end)
                   handle _ => "FAILED"
       in print ("\nREGION\t" ^ nm ^ "\t" ^ r ^ "\n") end) goals end;
val golden = env "GOLDEN" "golden";
val outfile = env "OUT" "mismatches.txt";
val only = case OS.Process.getEnv "ONLY" of SOME s => String.tokens (fn c => c = #",") s | NONE => [];
val maxcases = case Option.mapPartial Int.fromString (OS.Process.getEnv "MAXCASES") of SOME n => n | NONE => 1000000;
val timeout = case Option.mapPartial Int.fromString (OS.Process.getEnv "TIMEOUT") of SOME n => n | NONE => 60;
fun readLines f = let val ins = TextIO.openIn f
  fun go acc = case TextIO.inputLine ins of NONE => (TextIO.closeIn ins; rev acc)
    | SOME l => go ((if size l > 0 andalso String.sub (l, size l - 1) = #"\n" then String.substring (l, 0, size l - 1) else l) :: acc)
  in go [] end;
fun tabs l = String.fields (fn c => c = #"\t") l;

(* ---------- S-expressions (parser of eval_t3/core.sml) ---------- *)
datatype sx = A of string | S of string | L of sx list | B of sx list;
fun parse_sx (s : string) : sx =
  let val n = size s
      fun ws i = if i < n andalso Char.isSpace (String.sub (s, i)) then ws (i + 1) else i
      fun item i : sx * int =
        let val i = ws i in
          case String.sub (s, i) of
            #"(" => let val (xs, j) = items (i + 1) #")" in (L xs, j) end
          | #"[" => let val (xs, j) = items (i + 1) #"]" in (B xs, j) end
          | #"\"" => let fun go j acc = case String.sub (s, j) of
                          #"\"" => (S (String.implode (rev acc)), j + 1)
                        | #"\\" => go (j + 2) (String.sub (s, j + 1) :: acc)
                        | c => go (j + 1) (c :: acc) in go (i + 1) [] end
          | _ => let fun go j = if j < n andalso not (Char.isSpace (String.sub (s, j))) andalso not (String.sub (s, j) = #")") andalso not (String.sub (s, j) = #"]") then go (j + 1) else j
                     val j = go i in (A (String.substring (s, i, j - i)), j) end
        end
      and items i close = let val i = ws i in
          if String.sub (s, i) = close then ([], i + 1)
          else let val (x, j) = item i val (xs, k) = items j close in (x :: xs, k) end end
      val (x, j) = item 0
  in if ws j = n then x else raise Fail "trailing text after S-expression" end;

(* ---------- decoder: sexp -> HOL term at a given type ---------- *)
fun tyop ty = #Tyop (dest_thy_type ty);
fun is_op nm ty = Type.is_type ty andalso tyop ty = nm;
fun ctors ty = TypeBasePure.constructors_of (valOf (TypeBase.fetch ty));
fun ctor_of ty cn =
  valOf (List.find (fn c => #Name (dest_thy_const c) = tyop ty ^ "_" ^ cn) (ctors ty))
  handle Option => raise Fail ("no constructor " ^ cn ^ " in " ^ type_to_string ty);
val chary = ``:CL_Char``;
val strty = ``:CL_Char list``;
val unitty = ``:unit``;
fun is_digits r = size r > 0 andalso CharVector.all Char.isDigit r;
fun mk_char n = if is_digits n then mk_comb (prim_mk_const {Thy = "CLT_Prelude", Name = "CL_Char_ofNatAux"}, numSyntax.mk_numeral (Arbnum.fromString n)) else raise Fail ("char code " ^ n);
fun codes_of_string s = map (fn c => Int.toString (Char.ord c)) (String.explode s);
fun strip_fun ty = if is_op "fun" ty then let val (a, b) = dom_rng ty val (xs, r) = strip_fun b in (a :: xs, r) end else ([], ty);
fun want b ty what = if b then () else raise Fail (what ^ " at type " ^ type_to_string ty);
val depth = ref 0;
fun dec (ty : hol_type) (x : sx) : term =
  case x of
    A r => dec_atom ty r
  | S s => (want (ty = strty) ty "string"; listSyntax.mk_list (map mk_char (codes_of_string s), chary))
  | B xs => (want (is_op "list" ty) ty "list"; let val ety = hd (snd (dest_type ty)) in listSyntax.mk_list (map (dec ety) xs, ety) end)
  | L (A "s" :: cs) => (want (ty = strty) ty "string"; listSyntax.mk_list (map (fn A n => mk_char n | _ => raise Fail "s") cs, chary))
  | L [A "c", A n] => (want (ty = chary) ty "char"; mk_char n)
  | L [A "some", y] => (want (is_op "option" ty) ty "some"; optionSyntax.mk_some (dec (hd (snd (dest_type ty))) y))
  | L [A "pair", a, b] => (want (is_op "prod" ty) ty "pair"; let val (t1, t2) = pairSyntax.dest_prod ty in pairSyntax.mk_pair (dec t1 a, dec t2 b) end)
  | L [A "inserts", B kvs] =>
      (want (is_op "fmap" ty) ty "inserts";
       let val (kty, vty) = finite_mapSyntax.dest_fmap_ty ty
       in List.foldl (fn (kv, m) => finite_mapSyntax.mk_fupdate (m, dec (pairSyntax.mk_prod (kty, vty)) kv)) (finite_mapSyntax.mk_fempty (kty, vty)) kvs end)
  | L (A c :: args) => if is_op "fun" ty then dec_fun ty c args else dec_ctor ty (ctor_of ty c) args
  | _ => raise Fail "bad sexp"
and dec_ctor ty c args =
  let val (ats, rt) = strip_fun (type_of c)
      val subst = match_type rt ty
      val _ = if length ats = length args then () else raise Fail "constructor arity"
  in list_mk_comb (Term.inst subst c, ListPair.mapEq (fn (t, a) => dec (Type.type_subst subst t) a) (ats, args)) end
and dec_atom ty r =
  if ty = numSyntax.num then (if is_digits r then numSyntax.mk_numeral (Arbnum.fromString r) else raise Fail ("number " ^ r))
  else if ty = bool then (if r = "T" then boolSyntax.T else if r = "F" then boolSyntax.F else raise Fail ("bool " ^ r))
  else if ty = unitty then (if r = "unit" then oneSyntax.one_tm else raise Fail ("unit " ^ r))
  else if is_op "option" ty andalso r = "none" then optionSyntax.mk_none (hd (snd (dest_type ty)))
  else dec_ctor ty (ctor_of ty r) []
(* function-typed arguments: built from data, the same data Lean turns into the closure (Prelude.lean: Tbl.fn, StepFn.fn) *)
and dec_fun ty c args =
  case (c, args) of
    ("tbl", [B kvs, d]) =>
      let val (kty, vty) = dom_rng ty
          val _ = depth := !depth + 1
          val x = mk_var ("x" ^ Int.toString (!depth), kty)
          val dflt = dec vty d
          val body = List.foldr (fn (kv, rest) => case kv of
                         L [A "pair", k, v] => boolSyntax.mk_cond (mk_eq (x, dec kty k), dec vty v, rest)
                       | _ => raise Fail "tbl entry") dflt kvs
          val _ = depth := !depth - 1
      in mk_abs (x, body) end
  | ("natrepr", []) => (want (ty = ``:num -> CL_Char list``) ty "natrepr"; ``CL_Nat_repr``)
  | ("id", []) => (want (ty = ``:CL_Char list -> CL_Char list``) ty "id"; ``I : CL_Char list -> CL_Char list``)
  | ("stepfn", [m, bad]) =>
      (want (ty = ``:num -> num -> (num, num) CL_Except``) ty "stepfn";
       let val m = dec numSyntax.num m val bad = dec numSyntax.num bad
       in ``\(b:num) (a:num). if a = ^bad then (CL_Except_error (b + 1000 * a) : (num, num) CL_Except) else CL_Except_ok (b * ^m + a)`` end)
  | _ => raise Fail ("function argument " ^ c);

(* ---------- printer: term (normal form) -> S-expression string (printer of eval_t3/core.sml) ---------- *)
fun esc s = String.translate (fn #"\"" => "\\\"" | #"\\" => "\\\\" | c => str c) s;
fun char_code t = (case dest_thy_const (rator t) of {Name = "CL_Char_ofNatAux", ...} => Arbnum.toString (numSyntax.dest_numeral (rand t)) | _ => raise Fail "char")
  handle _ => raise Fail ("not a character literal: " ^ term_to_string t);
fun mem_const (c : term) cs = List.exists (fn d => #Name (dest_thy_const d) = #Name (dest_thy_const c) andalso #Thy (dest_thy_const d) = #Thy (dest_thy_const c)) cs;
fun pr (t : term) : string =
  let val ty = type_of t in
  if numSyntax.is_numeral t then Arbnum.toString (numSyntax.dest_numeral t)
  else if aconv t boolSyntax.T then "T"
  else if aconv t boolSyntax.F then "F"
  else if ty = unitty andalso aconv t oneSyntax.one_tm then "unit"
  else if ty = chary then "(c " ^ char_code t ^ ")"
  else if ty = strty andalso listSyntax.is_list t then
    let val cs = map char_code (#1 (listSyntax.dest_list t))
        val ok = List.all (fn c => let val n = valOf (Int.fromString c) in n >= 32 andalso n < 127 end) cs
    in if ok then "\"" ^ esc (String.implode (map (fn c => Char.chr (valOf (Int.fromString c))) cs)) ^ "\""
       else "(s " ^ String.concatWith " " cs ^ ")" end
  else if listSyntax.is_list t then "[" ^ String.concatWith " " (map pr (#1 (listSyntax.dest_list t))) ^ "]"
  else if pairSyntax.is_pair t then let val (a, b) = pairSyntax.dest_pair t in "(pair " ^ pr a ^ " " ^ pr b ^ ")" end
  else if optionSyntax.is_none t then "none"
  else if optionSyntax.is_some t then "(some " ^ pr (optionSyntax.dest_some t) ^ ")"
  else case (TypeBase.fetch ty handle _ => NONE) of
      SOME ti =>
        let val (h, args) = strip_comb t in
          if is_const h andalso mem_const h (TypeBasePure.constructors_of ti) then
            let val nm = #Name (dest_thy_const h) val p = tyop ty ^ "_"
                val nm' = if String.isPrefix p nm then String.extract (nm, size p, NONE) else nm in
              if null args then nm' else "(" ^ String.concatWith " " (nm' :: map pr args) ^ ")" end
          else "?<" ^ term_to_string t ^ ">" end
    | NONE => "?<" ^ term_to_string t ^ ">"
  end;

(* ---------- driver ---------- *)
(* `CONST` (type variables := num) or `CONST:<type instance>` *)
fun const_of spec =
  let val (nm, tyo) = case CharVector.findi (fn (_, c) => c = #":") spec of
                        SOME (i, _) => (String.substring (spec, 0, i), SOME (String.extract (spec, i + 1, NONE)))
                      | NONE => (spec, NONE)
      val c = prim_mk_const {Thy = "CLT3_Prelude", Name = nm} handle _ => raise Fail ("unknown constant " ^ nm)
  in case tyo of
       NONE => Term.inst (map (fn v => v |-> numSyntax.num) (type_vars_in_term c)) c
     | SOME s => let val ty = Parse.Type [QUOTE (":" ^ s)] in Term.inst (match_type (type_of c) ty) c end
  end;
fun runCase (fields : string list) : bool * string * string =
  (let val nm :: rest = fields
       val args = List.take (rest, length rest - 1)
       val expected = List.last rest
       val c = const_of nm
       val (ats, _) = strip_fun (type_of c)
       val _ = if length ats < length args then raise Fail "too many args" else ()
       val _ = depth := 0
       val tm = list_mk_comb (c, ListPair.mapEq (fn (t, a) => dec t (parse_sx a)) (List.take (ats, length args), args))
       val got = pr (rhs (concl (with_timeout timeout (QCONV EVAL) tm)))
   in (got = expected, got, expected) end)
  handle TIMEOUT => (false, "TIMEOUT", List.last fields) | Fail s => (false, "ERROR " ^ s, List.last fields)
       | e => (false, "EXN " ^ General.exnMessage e, List.last fields);

val files = List.filter (fn f => String.isSuffix ".tsv" f)
  (let val d = OS.FileSys.openDir golden fun go a = case OS.FileSys.readDir d of NONE => rev a | SOME f => go (f :: a) in go [] end);
val files = Listsort.sort String.compare files;
val out = TextIO.openOut outfile;
val tot = ref 0; val totbad = ref 0; val nfiles = ref 0;
val tstart = Time.now ();
val _ = List.app (fn f =>
  let val fn_ = String.substring (f, 0, size f - 4) in
  if not (null only) andalso not (List.exists (fn o' => o' = fn_) only) then () else
  let val all = List.filter (fn l => l <> "") (readLines (golden ^ "/" ^ f))
      val lines = if length all > maxcases then List.take (all, maxcases) else all
      val t0 = Time.now ()
      val res = map (fn l => runCase (tabs l)) lines
      val bad = List.filter (fn (ok, _, _) => not ok) res
      fun clip n s = if size s > n then String.substring (s, 0, n) ^ "..." else s
      val _ = ListPair.app (fn (l, (ok, g, e)) => if ok then () else
                TextIO.output (out, "MISMATCH " ^ fn_ ^ "\n  call: " ^ clip 1500 l ^ "\n  hol:  " ^ clip 800 g ^ "\n  lean: " ^ clip 800 e ^ "\n")) (lines, res)
      val _ = TextIO.flushOut out
      val _ = (tot := !tot + length lines; totbad := !totbad + length bad; nfiles := !nfiles + 1)
  in print ("\nROW\t" ^ fn_ ^ "\t" ^ Int.toString (length lines) ^ "\t" ^ Int.toString (length bad) ^ "\t" ^
            Real.fmt (StringCvt.FIX (SOME 1)) (Time.toReal (Time.- (Time.now (), t0))) ^ "s\n") end end) files;
val _ = TextIO.closeOut out;
val _ = print ("\nDONE\tfiles=" ^ Int.toString (!nfiles) ^ "\tcases=" ^ Int.toString (!tot) ^ "\tmismatches=" ^ Int.toString (!totbad) ^ "\teval_seconds=" ^
               Real.fmt (StringCvt.FIX (SOME 1)) (Time.toReal (Time.- (Time.now (), tstart))) ^ "\n");
