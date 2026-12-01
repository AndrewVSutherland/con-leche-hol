(* HOL4 side of harness/eval_coremap3: the HOL terms that harness/t3/coremap3.py produces, evaluated against the real Lean core functions.
   Run by run.sh:   GOLDEN=<dir> OUT=<file> TEMPLATES=<tsv> THEORIES=<thy1,thy2,..> [ONLY=id1,id2] [MAXCASES=n] [TIMEOUT=s] [USES=0] hol < eval.sml
   in a directory whose Holmakefile INCLUDES reach trusted_t2 and trusted_t3 (both only loaded).

   TEMPLATES (templates.tsv, written by mktemplates.py from the table itself; wrong.tsv for the sanity check) has a header line and the columns
     id        probe id = golden/<id>.tsv
     template  the HOL text the generator emits for the entry, with the placeholders a<i> for the translated value arguments
     binders   a<i>:<HOL type> ; ..   the placeholders at the test instance
     restype   type annotation of the whole term ("-" = none)
     variant   (optional) label of a deliberately wrong translation
   The term evaluated for a golden line  id TAB arg1 .. argN TAB expected  is
        (\(a_i1:ty1) .. (a_ik:tyk). (<template>) : restype) arg1 .. argN
   parsed by HOL4's parser with the theories of the trusted tiers loaded (so the constants are those of the generated theories; the parsed
   term and the theory of each of its constants are printed, TEMPLATE lines), each argument decoded at the type of its position (the binders
   first, then the argument types of the template's own type: the state of a state-monad computation).  EVAL's normal form is printed in the
   grammar of harness/eval_t2/Head.lean and compared as a string with Lean's result.
   S-expression grammar: numbers (also at word types: n2w; at int: -5), T/F, strings "abc" or (s 955 ..), lists [a b], none/(some a), (pair a b),
   unit, (inl a)/(inr b), constructors (ok a)/(error e)/(str p "x")/anonymous/(bvar 0).., (rec f1 .. fn) a record, (c 955) a Char,
   (tbl [(pair k v) ..] d) a function: the first entry whose key equals the argument, else d (curried functions: tables of tables),
   (inserts [(pair k v) ..]) the finite map FEMPTY |+ (k1,v1) |+ ..;  results of finite-map type are printed (map [(pair k v) ..]) sorted by key text.
   Parser, decoder and printer are those of harness/eval_prelude/eval.sml (copied) with words, integers, sums, records and finite-map results added. *)
fun env v d = case OS.Process.getEnv v of SOME x => x | NONE => d;
val _ = List.app load (["CLT_PreludeTheory", "CLT_Kernel_NameTheory", "CLT_Kernel_ExprTheory", "CLT3_PreludeTheory", "CLT3_Kernel_NameTheory",
                        "CLT3_Kernel_Inductives_PositivityTheory", "finite_mapTheory", "finite_mapSyntax", "oneSyntax", "stringSyntax", "sumSyntax",
                        "wordsLib", "wordsSyntax", "intLib", "intSyntax", "pred_setLib", "rich_listTheory"] @
                       String.tokens (fn c => c = #",") (env "THEORIES" ""));
val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* ---------- test-side EVAL rules, all kernel-proved here (no oracle, nothing added to the trusted theories) ----------
   (1) CL_Char is an abstract type (new_type_definition): EVAL needs  toNat (ofNatAux n) = n  and  ofNatAux m = ofNatAux n <=> m = n  on valid
       code points (the statements of harness/eval_prelude/eval.sml);
   (2) HOL4's theorems  k DIV 0 = 0,  k MOD 0 = k  (Lean's Nat semantics; only reached by CL_Nat_toDigits at base 0, not probed here);
   (3) injectivity/distinctness of the constructors of the CL_ datatypes (for `=` on CL_Name / CL_Expr / CL_NestKey keys and elements);
   (4) (f |+ (k, v) = FEMPTY) = F  (from finite_mapTheory.NOT_EQ_FEMPTY_FUPDATE): decides `m = FEMPTY` (Std.HashMap.isEmpty) on a map given by its
       insertions; without it EVAL stops at `FEMPTY |+ (0,0) = FEMPTY`.
   `CARD (FDOM m)` (Std.HashMap.size) and `x IN FDOM s` (Std.HashSet.contains) compute with the stock compset. *)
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
val _ = computeLib.add_funs [arithmeticTheory.DIV_0, arithmeticTheory.MOD_0];
val FUPDATE_EQ_FEMPTY_compute = prove (
  ``(!(f : 'a |-> 'b) k v. (f |+ (k, v) = FEMPTY) = F) /\ (!(f : 'a |-> 'b) k v. (FEMPTY = f |+ (k, v)) = F)``,
  rw [finite_mapTheory.NOT_EQ_FEMPTY_FUPDATE]);
val _ = if env "NOFMAP" "" = "" then computeLib.add_funs [FUPDATE_EQ_FEMPTY_compute] else ();
val _ = List.app (fn ti => (case TypeBasePure.one_one_of ti of SOME th => computeLib.add_funs [th] | NONE => ();
                            case TypeBasePure.distinct_of ti of SOME th => computeLib.add_funs [th] | NONE => ()))
          (List.filter (fn ti => String.isPrefix "CL_" (#Tyop (dest_thy_type (TypeBasePure.ty_of ti)))) (TypeBase.elts ()));
val _ = print "RULES-OK\n";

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

val golden = env "GOLDEN" "golden";
val outfile = env "OUT" "mismatches.txt";
val tfile = env "TEMPLATES" "templates.tsv";
val only = case OS.Process.getEnv "ONLY" of SOME s => String.tokens (fn c => c = #",") s | NONE => [];
val maxcases = case Option.mapPartial Int.fromString (OS.Process.getEnv "MAXCASES") of SOME n => n | NONE => 1000000;
val timeout = case Option.mapPartial Int.fromString (OS.Process.getEnv "TIMEOUT") of SOME n => n | NONE => 60;
fun readLines f = let val ins = TextIO.openIn f
  fun go acc = case TextIO.inputLine ins of NONE => (TextIO.closeIn ins; rev acc)
    | SOME l => go ((if size l > 0 andalso String.sub (l, size l - 1) = #"\n" then String.substring (l, 0, size l - 1) else l) :: acc)
  in go [] end;
fun tabs l = String.fields (fn c => c = #"\t") l;

(* ---------- S-expressions (parser of eval_prelude/eval.sml) ---------- *)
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
  | L [A "inl", a] => (want (is_op "sum" ty) ty "inl"; let val (t1, t2) = sumSyntax.dest_sum ty in sumSyntax.mk_inl (dec t1 a, t2) end)
  | L [A "inr", b] => (want (is_op "sum" ty) ty "inr"; let val (t1, t2) = sumSyntax.dest_sum ty in sumSyntax.mk_inr (dec t2 b, t1) end)
  | L [A "inserts", B kvs] =>
      (want (is_op "fmap" ty) ty "inserts";
       let val (kty, vty) = finite_mapSyntax.dest_fmap_ty ty
       in List.foldl (fn (kv, m) => finite_mapSyntax.mk_fupdate (m, dec (pairSyntax.mk_prod (kty, vty)) kv)) (finite_mapSyntax.mk_fempty (kty, vty)) kvs end)
  | L (A "rec" :: args) => dec_ctor ty (hd (ctors ty)) args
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
  else if wordsSyntax.is_word_type ty then
    (if is_digits r then wordsSyntax.mk_n2w (numSyntax.mk_numeral (Arbnum.fromString r), wordsSyntax.dest_word_type ty) else raise Fail ("word " ^ r))
  else if ty = intSyntax.int_ty then
    (if is_digits r then intSyntax.mk_injected (numSyntax.mk_numeral (Arbnum.fromString r))
     else if size r > 1 andalso String.sub (r, 0) = #"-" andalso is_digits (String.extract (r, 1, NONE)) then
       intSyntax.mk_negated (intSyntax.mk_injected (numSyntax.mk_numeral (Arbnum.fromString (String.extract (r, 1, NONE)))))
     else raise Fail ("int " ^ r))
  else if is_op "option" ty andalso r = "none" then optionSyntax.mk_none (hd (snd (dest_type ty)))
  else dec_ctor ty (ctor_of ty r) []
(* function-typed arguments: built from data, the same data Lean turns into the closure (Probes3.lean: Tbl.fn) *)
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
  | _ => raise Fail ("function argument " ^ c);

(* ---------- printer: term (normal form) -> S-expression string ---------- *)
fun esc s = String.translate (fn #"\"" => "\\\"" | #"\\" => "\\\\" | c => str c) s;
fun char_code t = (case dest_thy_const (rator t) of {Name = "CL_Char_ofNatAux", ...} => Arbnum.toString (numSyntax.dest_numeral (rand t)) | _ => raise Fail "char")
  handle _ => raise Fail ("not a character literal: " ^ term_to_string t);
fun mem_const (c : term) cs = List.exists (fn d => #Name (dest_thy_const d) = #Name (dest_thy_const c) andalso #Thy (dest_thy_const d) = #Thy (dest_thy_const c)) cs;
fun strip_fupdate t = if finite_mapSyntax.is_fupdate t then let val (m, kv) = finite_mapSyntax.dest_fupdate t val (b, kvs) = strip_fupdate m in (b, kv :: kvs) end else (t, []);
fun pr (t : term) : string =
  let val ty = type_of t in
  if numSyntax.is_numeral t then Arbnum.toString (numSyntax.dest_numeral t)
  else if aconv t boolSyntax.T then "T"
  else if aconv t boolSyntax.F then "F"
  else if ty = unitty andalso aconv t oneSyntax.one_tm then "unit"
  else if ty = chary then "(c " ^ char_code t ^ ")"
  else if wordsSyntax.is_word_type ty andalso wordsSyntax.is_n2w t andalso numSyntax.is_numeral (rand t) then Arbnum.toString (numSyntax.dest_numeral (rand t))
  else if ty = intSyntax.int_ty andalso intSyntax.is_int_literal t then
    let val i = intSyntax.int_of_term t in (if Arbint.< (i, Arbint.zero) then "-" else "") ^ Arbnum.toString (Arbint.toNat (Arbint.abs i)) end
  else if ty = strty andalso listSyntax.is_list t then
    let val cs = map char_code (#1 (listSyntax.dest_list t))
        val ok = List.all (fn c => let val n = valOf (Int.fromString c) in n >= 32 andalso n < 127 end) cs
    in if ok then "\"" ^ esc (String.implode (map (fn c => Char.chr (valOf (Int.fromString c))) cs)) ^ "\""
       else "(s " ^ String.concatWith " " cs ^ ")" end
  else if listSyntax.is_list t then "[" ^ String.concatWith " " (map pr (#1 (listSyntax.dest_list t))) ^ "]"
  else if pairSyntax.is_pair t then let val (a, b) = pairSyntax.dest_pair t in "(pair " ^ pr a ^ " " ^ pr b ^ ")" end
  else if optionSyntax.is_none t then "none"
  else if optionSyntax.is_some t then "(some " ^ pr (optionSyntax.dest_some t) ^ ")"
  else if sumSyntax.is_inl t then "(inl " ^ pr (#1 (sumSyntax.dest_inl t)) ^ ")"
  else if sumSyntax.is_inr t then "(inr " ^ pr (#1 (sumSyntax.dest_inr t)) ^ ")"
  else if is_op "fmap" ty then
    (* FEMPTY |+ (k1,v1) |+ ..: the bindings are read back with FLOOKUP (EVAL, i.e. the kernel decides which insertion a key keeps);
       the keys are the keys of the chain; Lean prints the association list sorted by the text of the key, and so does this *)
    let val (base, kvs) = strip_fupdate t
        val _ = if finite_mapSyntax.is_fempty base then () else raise Fail ("not an insertion chain: " ^ term_to_string t)
        val keys = HOLset.listItems (HOLset.addList (Term.empty_tmset, map (#1 o pairSyntax.dest_pair) kvs))
        fun one k = let val r = rhs (concl (QCONV EVAL (finite_mapSyntax.mk_flookup (t, k))))
                    in if optionSyntax.is_some r then (pr k, pr (optionSyntax.dest_some r)) else raise Fail ("FLOOKUP not evaluated: " ^ term_to_string r) end
        val ps = Listsort.sort (fn ((a, _), (b, _)) => String.compare (a, b)) (map one keys)
        fun dedup ((a, x) :: (b, y) :: r) = if a = b then dedup ((b, y) :: r) else (a, x) :: dedup ((b, y) :: r)
          | dedup l = l
    in "(map [" ^ String.concatWith " " (map (fn (k, v) => "(pair " ^ k ^ " " ^ v ^ ")") (dedup ps)) ^ "])" end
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

(* ---------- templates ---------- *)
type tmpl = {id : string, variant : string, text : string, tm : term};
fun col hdr name = let fun go i [] = NONE | go i (h :: t) = if h = name then SOME i else go (i + 1) t in go 0 hdr end;
fun parse_template (text, binders, restype) =
  let val body = if restype = "-" then "(" ^ text ^ ")" else "((" ^ text ^ ") : " ^ restype ^ ")"
      val s = if binders = "-" orelse binders = "" then body
              else "\\" ^ String.concatWith " " (map (fn b => "(" ^ b ^ ")") (String.tokens (fn c => c = #";") binders)) ^ ". " ^ body
      val tm = Parse.Term [QUOTE s]
  in Term.inst (map (fn v => v |-> numSyntax.num) (type_vars_in_term tm)) tm end;
val templates : tmpl list =
  let val (hdr, rows) = case map tabs (List.filter (fn l => l <> "") (readLines tfile)) of h :: r => (h, r) | [] => raise Fail "empty template file"
      fun get name row = case col hdr name of SOME i => List.nth (row, i) | NONE => raise Fail ("no column " ^ name)
      fun opt name row = case col hdr name of SOME i => List.nth (row, i) | NONE => ""
  in map (fn row => {id = get "id" row, variant = opt "variant" row, text = get "template" row,
                     tm = parse_template (get "template" row, get "binders" row, get "restype" row)
                          handle e => (print ("\nTEMPLATE-ERROR\t" ^ get "id" row ^ "\t" ^ get "template" row ^ "\t" ^ General.exnMessage e ^ "\n"); raise e)}) rows end;
fun consts_of tm = map (fn c => let val {Thy, Name, ...} = dest_thy_const c in Thy ^ "$" ^ Name end)
                       (HOLset.listItems (HOLset.addList (Term.empty_tmset, find_terms is_const tm)));
fun uniq (a :: b :: r) = if a = b then uniq (b :: r) else a :: uniq (b :: r) | uniq l = l;
val _ = List.app (fn {id, variant, text, tm} =>
          print ("\nTEMPLATE\t" ^ id ^ "\t" ^ variant ^ "\t" ^ text ^ "\t" ^ String.concatWith " " (uniq (Listsort.sort String.compare (consts_of tm))) ^ "\t" ^
                 type_to_string (type_of tm) ^ "\n")) templates;

(* ---------- where the stored trusted T3 theorems contain an instance of a template (a count; USES=0 skips it) ----------
   The template's term is matched against every subterm of every stored definition/theorem of the loaded CLT3_* theories, comparing constants by
   theory and name only (types are not compared: the test instance is at num, the checker's at CL_Expr ..); a placeholder, or a placeholder applied
   to arguments, matches any term.  A template that is a bare placeholder (Array.toList, String.ofList ..) is not counted. *)
fun is_ph v = is_var v andalso (let val s = #1 (dest_var v) in size s >= 2 andalso String.sub (s, 0) = #"a" andalso is_digits (String.extract (s, 1, NONE)) end);
fun pmatch pat tm =
  if is_ph (#1 (strip_comb pat)) then true
  else if is_const pat then is_const tm andalso (let val a = dest_thy_const pat val b = dest_thy_const tm in #Name a = #Name b andalso #Thy a = #Thy b end)
  else if is_comb pat then is_comb tm andalso pmatch (rator pat) (rator tm) andalso pmatch (rand pat) (rand tm)
  else if is_abs pat then is_abs tm andalso pmatch (body pat) (body tm)
  else is_var tm;
fun count_in pat tm =
  (if pmatch pat tm then 1 else 0) +
  (if is_comb tm then count_in pat (rator tm) + count_in pat (rand tm) else if is_abs tm then count_in pat (body tm) else 0);
val _ = if env "USES" "1" = "0" then () else
  let val thys = List.filter (String.isPrefix "CLT3_") (ancestry "-")
      val thms = List.concat (map (fn thy => map (fn (n, th) => (thy ^ "." ^ n, concl th))
                   (List.filter (fn (n, _) => not (String.isSuffix "_ind" n)) (DB.definitions thy @ DB.theorems thy))) thys)
      val seen = ref ([] : string list)
  in print ("\nUSES-THEORIES\t" ^ Int.toString (length thys) ^ "\t" ^ Int.toString (length thms) ^ "\n");
     List.app (fn {id, variant, text, tm} =>
       let val key = text ^ " " ^ String.concatWith " " (consts_of tm) in
       if List.exists (fn s => s = key) (!seen) then () else
       let val _ = seen := key :: !seen
           val pat = if String.isPrefix "\\" text then tm else #2 (strip_abs tm)     (* an eta-expanded constant is matched with its binder *)
       in if is_ph pat then print ("\nUSES\t" ^ text ^ "\t-\t-\t\n") else
          let val cs = map (fn (_, c) => count_in pat c) thms
          in print ("\nUSES\t" ^ text ^ "\t" ^ Int.toString (length (List.filter (fn n => n > 0) cs)) ^ "\t" ^ Int.toString (List.foldl op+ 0 cs) ^
                    "\t" ^ String.concatWith " " (uniq (Listsort.sort String.compare (consts_of tm))) ^ "\n") end end end) templates end;

(* ---------- driver ---------- *)
fun runCase (tm : term) (fields : string list) : bool * string * string =
  (let val rest = tl fields
       val args = List.take (rest, length rest - 1)
       val expected = List.last rest
       val (ats, _) = strip_fun (type_of tm)
       val _ = if length ats < length args then raise Fail "too many args" else ()
       val _ = depth := 0
       val call = list_mk_comb (tm, ListPair.mapEq (fn (t, a) => dec t (parse_sx a)) (List.take (ats, length args), args))
       val got = pr (rhs (concl (with_timeout timeout (QCONV EVAL) call)))
   in (got = expected, got, expected) end)
  handle TIMEOUT => (false, "TIMEOUT", List.last fields) | Fail s => (false, "ERROR " ^ s, List.last fields)
       | e => (false, "EXN " ^ General.exnMessage e, List.last fields);

val out = TextIO.openOut outfile;
val tot = ref 0; val totbad = ref 0; val nrows = ref 0;
val tstart = Time.now ();
val _ = List.app (fn {id, variant, text, tm} =>
  if not (null only) andalso not (List.exists (fn o' => o' = id) only) then () else
  let val f = golden ^ "/" ^ id ^ ".tsv"
      val all = (List.filter (fn l => l <> "") (readLines f)) handle _ => []
      val lines = if length all > maxcases then List.take (all, maxcases) else all
      val t0 = Time.now ()
      val ntimeouts = ref 0     (* after 3 time-outs the rest of the probe is not evaluated (reported as differing) *)
      val res = map (fn l => if !ntimeouts >= 3 then (false, "NOT EVALUATED (3 time-outs before)", List.last (tabs l))
                             else let val r = runCase tm (tabs l) in (if #2 r = "TIMEOUT" then ntimeouts := !ntimeouts + 1 else ()); r end) lines
      val bad = List.filter (fn (ok, _, _) => not ok) res
      fun clip n s = if size s > n then String.substring (s, 0, n) ^ "..." else s
      val _ = ListPair.app (fn (l, (ok, g, e)) => if ok then () else
                TextIO.output (out, "MISMATCH " ^ id ^ (if variant = "" then "" else " [" ^ variant ^ "]") ^ "\n  term: " ^ text ^ "\n  call: " ^ clip 1500 l ^
                                    "\n  hol:  " ^ clip 800 g ^ "\n  lean: " ^ clip 800 e ^ "\n")) (lines, res)
      val _ = TextIO.flushOut out
      val _ = (tot := !tot + length lines; totbad := !totbad + length bad; nrows := !nrows + 1)
  in print ("\nROW\t" ^ id ^ "\t" ^ variant ^ "\t" ^ Int.toString (length lines) ^ "\t" ^ Int.toString (length bad) ^ "\t" ^
            Real.fmt (StringCvt.FIX (SOME 1)) (Time.toReal (Time.- (Time.now (), t0))) ^ "s\n") end) templates;
val _ = TextIO.closeOut out;
val _ = print ("\nDONE\trows=" ^ Int.toString (!nrows) ^ "\tcases=" ^ Int.toString (!tot) ^ "\tmismatches=" ^ Int.toString (!totbad) ^ "\teval_seconds=" ^
               Real.fmt (StringCvt.FIX (SOME 1)) (Time.toReal (Time.- (Time.now (), tstart))) ^ "\n");
