(* HOL4 side of the T2 evaluation harness.  Run from harness/eval_t2 by run.sh (after Holmake there):
     GOLDEN=<dir> OUT=<file> [ONLY=f1,f2] hol < eval.sml
   golden/<fn>.tsv: lines  HOL-const-name TAB arg1 TAB .. TAB argN TAB expected  (all S-expressions, grammar in Head.lean;
   `@X12` = pooled value of golden/pool.tsv).  The call is built by decoding each argument at the constant's domain type,
   evaluated with EVAL, printed in the same grammar and compared as strings with Lean's result. *)
val thys = "CLT_Prelude" :: List.filter (fn s => s <> "")
  (let val i = TextIO.openIn "../../docs/check_t2/theories.txt"
       fun go a = case TextIO.inputLine i of NONE => rev a | SOME l => go (String.substring (l, 0, size l - 1) :: a) in go [] end);
val _ = List.app (fn s => load (s ^ "Theory")) (thys @ ["CL_EvalLemmas", "finite_map"]);
val _ = List.app load ["stringSyntax", "wordsLib", "intLib"];
val _ = (intLib.deprecate_int (); numLib.prefer_num ());
val _ = computeLib.add_funs [CL_EvalLemmasTheory.CL_Char_ofNatAux_eq_compute, CL_EvalLemmasTheory.CL_Char_toNat_ofNatAux_compute,
                             arithmeticTheory.DIV_0, arithmeticTheory.MOD_0, listTheory.ZIP_def];  (* ZIP_def has the truncating clauses ZIP([],l)=[], ZIP(l,[])=[] that default EVAL lacks *)   (* HOL4 theorems  k DIV 0 = 0, k MOD 0 = k: Lean's Nat semantics *)

(* record literals `<|f := x; ..|>` are chains of `_fupd` on ARB, which EVAL cannot decide `=` on: use the generated component_equality theorems *)
val _ = List.app (fn tn => case List.mapPartial (fn thy => SOME (DB.fetch thy (tn ^ "_component_equality")) handle HOL_ERR _ => NONE) thys of
                       th :: _ => computeLib.add_funs [th] | [] => print ("NO component_equality for " ^ tn ^ "\n"))
          ["CL_ConstantVal", "CL_IndCaps", "CL_RecRule", "CL_ProjTable", "CL_ProjEntry", "CL_Env"];
val reset_hook : (unit -> unit) ref = ref (fn () => ());
(* ---------- model of Lean's three opaque hash functions (CL_mixHash, CL_String_hash, CL_natBigHash are uninterpreted in
   trusted_t2).  Lean's implementations (lean.h lean_uint64_mix_hash; runtime hash_str = MurmurHash64A with seed 11;
   native/nat_hash.c) are re-implemented here and installed as ORACLE computation rules for EVAL only; they are themselves
   tested against Lean by the golden files CL_mixHash / CL_String_hash / CL_natBigHash.  Without them, definitions that
   mention Expr.data cannot be evaluated (EVAL gets stuck on the uninterpreted hash). *)
structure HashModel = struct
  val m = LargeWord.fromLargeInt (valOf (StringCvt.scanString (LargeInt.scan StringCvt.HEX) "c6a4a7935bd1e995"))
  fun w64 (a : Arbnum.num) = LargeWord.fromLargeInt (valOf (LargeInt.fromString (Arbnum.toString a)))
  fun tonum (w : LargeWord.word) = Arbnum.fromString (LargeInt.toString (LargeWord.toLargeInt w))
  fun xr (w : LargeWord.word) = LargeWord.xorb (w, LargeWord.>> (w, 0w47))
  fun mix (h, k) = let val k = LargeWord.* (k, m) val k = LargeWord.xorb (xr k, m) val h = LargeWord.xorb (h, k) in LargeWord.* (h, m) end
  fun utf8 c = if c < 128 then [c] else if c < 2048 then [192 + c div 64, 128 + c mod 64]
    else if c < 65536 then [224 + c div 4096, 128 + (c div 64) mod 64, 128 + c mod 64]
    else [240 + c div 262144, 128 + (c div 4096) mod 64, 128 + (c div 64) mod 64, 128 + c mod 64]
  fun strhash (bytes : int list) =
    let val len = length bytes
        val h0 = LargeWord.xorb (0w11, LargeWord.* (LargeWord.fromInt len, m))
        fun blocks h bs = if length bs >= 8 then
              let val blk = List.take (bs, 8) val rest = List.drop (bs, 8)
                  val k = #1 (List.foldl (fn (b, (acc, sh)) => (LargeWord.orb (acc, LargeWord.<< (LargeWord.fromInt b, Word.fromInt sh)), sh + 8)) (0w0, 0) blk)
                  val k = LargeWord.* (k, m) val k = LargeWord.* (xr k, m)
                  val h = LargeWord.* (LargeWord.xorb (h, k), m)
              in blocks h rest end else (h, bs)
        val (h, tail) = blocks h0 bytes
        val h = if null tail then h else
                let val x = #1 (List.foldl (fn (b, (acc, sh)) => (LargeWord.xorb (acc, LargeWord.<< (LargeWord.fromInt b, Word.fromInt sh)), sh + 8)) (h, 0) tail)
                in LargeWord.* (x, m) end
        val h = LargeWord.* (xr h, m)
    in xr h end
  fun nathash (n : Arbnum.num) =
    let val two64 = Arbnum.pow (Arbnum.two, Arbnum.fromInt 64)
        fun limbs n = if n = Arbnum.zero then [] else Arbnum.mod (n, two64) :: limbs (Arbnum.div (n, two64))
        val ls = limbs n
    in case ls of [] => 0w0 | l0 :: rest => List.foldl (fn (l, h) => mix (h, w64 l)) (w64 l0) rest end
end;
local
  fun mk_or nm lhs rhs = Thm.mk_oracle_thm nm ([], mk_eq (lhs, rhs))
  fun evn t = rhs (concl (QCONV EVAL t))
  fun codes_of l = map (fn c => case dest_thy_const (rator c) of {Name = "CL_Char_ofNatAux", ...} => valOf (Int.fromString (Arbnum.toString (numSyntax.dest_numeral (rand c)))) | _ => raise Fail "char") (#1 (listSyntax.dest_list l))
  fun wl w = wordsSyntax.mk_word (HashModel.tonum w, Arbnum.fromInt 64)
in
  val _ = computeLib.add_conv (``CL_mixHash``, 2, fn t =>
    let val (_, [a, b]) = strip_comb t
        val a' = evn a val b' = evn b
    in mk_or "LeanOpaque" t (wl (HashModel.mix (HashModel.w64 (wordsSyntax.dest_word_literal a'), HashModel.w64 (wordsSyntax.dest_word_literal b')))) end) computeLib.the_compset;
  val _ = computeLib.add_conv (``CL_String_hash``, 1, fn t =>
    let val (_, [a]) = strip_comb t
        val cs = codes_of (evn a)
    in mk_or "LeanOpaque" t (wl (HashModel.strhash (List.concat (map HashModel.utf8 cs)))) end) computeLib.the_compset;
  val _ = computeLib.add_conv (``CL_natBigHash``, 1, fn t =>
    let val (_, [a]) = strip_comb t
    in mk_or "LeanOpaque" t (wl (HashModel.nathash (numSyntax.dest_numeral (evn a)))) end) computeLib.the_compset
end;

(* CL_Expr_data's equations repeat `CL_Expr_data f` up to 4 times per clause; EVAL does not share, so evaluation is exponential in the
   depth.  Test-side (untrusted, kernel-checked) rewrite: each clause is proved equal to a `let`-shared form, and the compset uses that. *)
local
  val dconst = ``CL_Expr_data``
  fun occurrences t = (* distinct `CL_Expr_data v`, v a variable, occurring >= 2 times *)
    let fun go t acc = if is_comb t then
                         (if same_const (rator t) dconst andalso is_var (rand t) then t :: acc else go (rand t) (go (rator t) acc))
                       else if is_abs t then go (snd (dest_abs t)) acc else acc
        val all = go t []
        val uniq = HOLset.listItems (HOLset.addList (HOLset.empty Term.compare, all))
    in List.filter (fn u => length (List.filter (fn x => aconv x u) all) >= 2) uniq end
  and same_const a b = is_const a andalso is_const b andalso #Name (dest_thy_const a) = #Name (dest_thy_const b)
  fun share (cl : thm) : thm =
    let val (l, r) = dest_eq (concl cl)
        val occs = occurrences r
        fun build r [] _ = r
          | build r (o' :: os) i =
              let val d = mk_var ("d" ^ Int.toString i, ``:word64``)
                  val body = subst [o' |-> d] r
              in build (boolSyntax.mk_let (mk_abs (d, body), o')) os (i + 1) end
        val r' = build r occs 0
        val th = prove (mk_eq (r, r'), SIMP_TAC bool_ss [boolTheory.LET_THM] >> NO_TAC ORELSE SIMP_TAC bool_ss [])
    in TRANS cl th end
  val clauses = map (fn c => SPEC_ALL c) (CONJUNCTS CLT_Kernel_ExprTheory.CL_Expr_data_def)
in
  val data_shared = map share clauses
  (* memoised evaluation of CL_Expr_data: each distinct subterm is evaluated once, by rewriting with the (let-shared) definition clause
     and evaluating the right-hand side; the child calls come back here.  Every theorem is kernel-derived (no oracle). *)
  val memo_data : (term, thm) Redblackmap.dict ref = ref (Redblackmap.mkDict Term.compare)
  val memo_count = ref 0
  fun data_conv t =
    case Redblackmap.peek (!memo_data, t) of
      SOME th => th
    | NONE =>
        let fun try [] = NONE | try (c :: cs) = (SOME (REWR_CONV c t) handle HOL_ERR _ => try cs)
        in case try data_shared of
             SOME th0 =>
               let val th = CONV_RULE (RAND_CONV (QCONV EVAL)) th0
               in (if !memo_count > 3000 then (memo_data := Redblackmap.mkDict Term.compare; memo_count := 0) else ());   (* bound the memory *)
                  memo_count := !memo_count + 1; memo_data := Redblackmap.insert (!memo_data, t, th); th end
           | NONE => (* argument not yet a constructor term: normalise it first *)
               let val a = rand t
                   val tha = QCONV EVAL a
                   val t' = mk_comb (dconst, rhs (concl tha))
                   val th' = data_conv t'
               in TRANS (AP_TERM dconst tha) th' end
        end
  val _ = reset_hook := (fn () => (memo_data := Redblackmap.mkDict Term.compare; memo_count := 0))
  val _ = computeLib.del_consts [dconst]
  val _ = computeLib.add_conv (dconst, 1, data_conv) computeLib.the_compset
  (* a definition already in the compset keeps the callee rules it was compiled against: re-add every definition that (transitively)
     calls CL_Expr_data, repeatedly (callees before callers; pass count >= call-chain depth) *)
  val defs = List.concat (map (fn thy => map snd (DB.definitions thy)) (List.filter (fn t => String.isPrefix "CLT_" t) thys))
  fun headname th = (case strip_comb (lhs (concl (SPEC_ALL (hd (CONJUNCTS (SPEC_ALL th)))))) of (h, _) => #Name (dest_thy_const h)) handle _ => ""
  fun mentions th names = List.exists (fn c => is_const c andalso List.exists (fn n => n = #Name (dest_thy_const c)) names) (find_terms is_const (concl th))
  fun fix names = let val new = List.mapPartial (fn th => let val h = headname th in if h <> "" andalso not (List.exists (fn n => n = h) names) andalso mentions th names then SOME h else NONE end) defs
                  in if null new then names else fix (new @ names) end
  val callers = fix ["CL_Expr_data"]
  val caller_defs = List.filter (fn th => List.exists (fn n => n = headname th) callers andalso headname th <> "CL_Expr_data") defs
  val _ = print ("data callers re-added: " ^ Int.toString (length caller_defs) ^ " definitions\n")
  val _ = List.app (fn _ => computeLib.add_funs caller_defs) (List.tabulate (12, fn i => i))
end;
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
(* every CL_ datatype/record: its injectivity theorem for EVAL (the compset has the constructors' distinctness, but not `=` on records) *)
val _ = List.app (fn ti => (case TypeBasePure.one_one_of ti of SOME th => computeLib.add_funs [th] | NONE => ();
                            case TypeBasePure.distinct_of ti of SOME th => computeLib.add_funs [th] | NONE => ()))
          (List.filter (fn ti => String.isPrefix "CL_" (#Tyop (dest_thy_type (TypeBasePure.ty_of ti)))) (TypeBase.elts ()));
fun env v d = case OS.Process.getEnv v of SOME x => x | NONE => d;
val golden = env "GOLDEN" "golden";
val outfile = env "OUT" "/tmp/eval_t2_mismatches.txt";
val only = case OS.Process.getEnv "ONLY" of SOME s => String.tokens (fn c => c = #",") s | NONE => [];
val maxcases = case Option.mapPartial Int.fromString (OS.Process.getEnv "MAXCASES") of SOME n => n | NONE => 1000000;
fun readLines f = let val ins = TextIO.openIn f
  fun go acc = case TextIO.inputLine ins of NONE => (TextIO.closeIn ins; rev acc)
    | SOME l => go ((if size l > 0 andalso String.sub (l, size l - 1) = #"\n" then String.substring (l, 0, size l - 1) else l) :: acc)
  in go [] end;
fun tabs l = String.fields (fn c => c = #"\t") l;

(* ---------- S-expressions ---------- *)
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
  in #1 (item 0) end;

(* ---------- pool ---------- *)
val pool : (string, string) Redblackmap.dict ref = ref (Redblackmap.mkDict String.compare);
val memo : (string, term) Redblackmap.dict ref = ref (Redblackmap.mkDict String.compare);
fun pool_lookup k = case Redblackmap.peek (!pool, k) of SOME v => v | NONE => raise Fail ("no pool entry " ^ k);
(* textual expansion of @refs (used on Lean's expected result, which Lean prints with pool references) *)
fun expand (s : string) : string =
  if not (CharVector.exists (fn c => c = #"@") s) then s else
  let val n = size s
      fun go i acc inq =
        if i >= n then String.concat (rev acc)
        else let val c = String.sub (s, i) in
          if c = #"\"" then go (i + 1) (str c :: acc) (not inq)
          else if inq andalso c = #"\\" then go (i + 2) (String.substring (s, i, 2) :: acc) inq
          else if c = #"@" andalso not inq then
            let fun e j = if j < n andalso not (Char.isSpace (String.sub (s, j))) andalso String.sub (s, j) <> #")" andalso String.sub (s, j) <> #"]" then e (j + 1) else j
                val j = e i
            in go j (expand (pool_lookup (String.substring (s, i, j - i))) :: acc) inq end
          else go (i + 1) (str c :: acc) inq end
  in go 0 [] false end;

(* ---------- decoder: sexp -> HOL term at a given type ---------- *)
fun tyop ty = #Tyop (dest_thy_type ty);
fun is_op nm ty = Type.is_type ty andalso tyop ty = nm;
fun ctors ty = TypeBasePure.constructors_of (valOf (TypeBase.fetch ty));
fun ctor_of ty cn =
  valOf (List.find (fn c => #Name (dest_thy_const c) = tyop ty ^ "_" ^ cn) (ctors ty))
  handle Option => raise Fail ("no constructor " ^ cn ^ " in " ^ type_to_string ty);
val chary = ``:CL_Char``;
fun mk_char n = mk_comb (prim_mk_const {Thy = "CLT_Prelude", Name = "CL_Char_ofNatAux"}, numSyntax.mk_numeral (Arbnum.fromString n));
fun codes_of_string s = map (fn c => Int.toString (Char.ord c)) (String.explode s);
fun strip_fun ty = if is_op "fun" ty then let val (a, b) = dom_rng ty val (xs, r) = strip_fun b in (a :: xs, r) end else ([], ty);
fun hcon thy nm = prim_mk_const {Thy = thy, Name = nm};
val nameTy = ``:CL_Name``;
fun lam1 f = let val v = mk_var ("n", nameTy) in mk_abs (v, f v) end;
fun dec (ty : hol_type) (x : sx) : term =
  case x of
    A r =>
      if String.sub (r, 0) = #"@" then
        (case Redblackmap.peek (!memo, r) of SOME t => t
         | NONE => let val t = dec ty (parse_sx (pool_lookup r)) in memo := Redblackmap.insert (!memo, r, t); t end)
      else dec_atom ty r
  | S s => if ty = ``:CL_Char list`` then listSyntax.mk_list (map mk_char (codes_of_string s), chary) else raise Fail "string at wrong type"
  | B xs => let val ety = hd (snd (dest_type ty)) in listSyntax.mk_list (map (dec ety) xs, ety) end
  | L (A "s" :: cs) => listSyntax.mk_list (map (fn A n => mk_char n | _ => raise Fail "s") cs, chary)
  | L [A "c", A n] => mk_char n
  | L [A "some", y] => optionSyntax.mk_some (dec (hd (snd (dest_type ty))) y)
  | L [A "pair", a, b] => let val [t1, t2] = snd (dest_type ty) in pairSyntax.mk_pair (dec t1 a, dec t2 b) end
  | L (A "rec" :: args) => dec_ctor ty (hd (ctors ty)) args
  | L (A c :: args) => if is_op "fun" ty then dec_fun ty c args else dec_ctor ty (ctor_of ty c) args
  | _ => raise Fail "bad sexp"
and dec_ctor ty c args =
  let val (ats, rt) = strip_fun (type_of c)
      val subst = match_type rt ty
  in list_mk_comb (c, ListPair.mapEq (fn (t, a) => dec (Type.type_subst subst t) a) (ats, args)) end
and dec_atom ty r =
  if ty = numSyntax.num then numSyntax.mk_numeral (Arbnum.fromString r)
  else if ty = ``:int`` then intSyntax.term_of_int (Arbint.fromString r)
  else if ty = bool then (if r = "T" then boolSyntax.T else boolSyntax.F)
  else if ty = ``:word64`` then wordsSyntax.mk_word (Arbnum.fromString r, Arbnum.fromInt 64)
  else if ty = ``:word32`` then wordsSyntax.mk_word (Arbnum.fromString r, Arbnum.fromInt 32)
  else if is_op "list" ty andalso r = "[]" then listSyntax.mk_nil (hd (snd (dest_type ty)))
  else if is_op "fmap" ty andalso r = "emptymap" then (let val c = prim_mk_const {Thy = "finite_map", Name = "FEMPTY"} in inst [{redex = alpha, residue = hd (snd (dest_type ty))}, {redex = beta, residue = hd (tl (snd (dest_type ty)))}] c end)
  else if is_op "option" ty andalso r = "none" then optionSyntax.mk_none (hd (snd (dest_type ty)))
  else dec_ctor ty (ctor_of ty r) []
(* function-typed arguments: built from data, the same data Lean turns into the closure *)
and dec_fun ty c args =
  case (c, args) of
    ("envfind", [e]) => let val e = dec ``:CL_Env`` e in lam1 (fn v => list_mk_comb (hcon "CLT_Kernel_Env" "CL_Env_findQ", [e, v])) end
  | ("envtable", [e]) => let val e = dec ``:CL_Env`` e in lam1 (fn v => list_mk_comb (hcon "CLT_Kernel_Env" "CL_Env_findTableQ", [e, v])) end
  | ("envproj", [e]) => let val e = dec ``:CL_Env`` e
        val i = mk_var ("i", numSyntax.num) in lam1 (fn v => mk_abs (i, list_mk_comb (hcon "CLT_Kernel_Env" "CL_Env_findProjQ", [e, v, i]))) end
  | ("tbl", [kvs, d]) =>   (* Name -> num *)
      let val l = #1 (listSyntax.dest_list (dec ``:(CL_Name # num) list`` kvs)) val d = dec numSyntax.num d
      in lam1 (fn v => List.foldr (fn (kv, rest) => let val (k, x) = pairSyntax.dest_pair kv in boolSyntax.mk_cond (mk_eq (v, k), x, rest) end) d l) end
  | ("pwtbl", [kvs, d]) =>   (* Name -> PropWhen *)
      let val l = #1 (listSyntax.dest_list (dec ``:(CL_Name # CL_PropWhen) list`` kvs)) val d = dec ``:CL_PropWhen`` d
      in lam1 (fn v => List.foldr (fn (kv, rest) => let val (k, x) = pairSyntax.dest_pair kv in boolSyntax.mk_cond (mk_eq (v, k), x, rest) end) d l) end
  | ("pinfn", []) =>   (* Name -> (Name -> num) -> Term :  n f |-> const nat [f n] *)
      let val f = mk_var ("f", ``:CL_Name -> num``)
      in lam1 (fn v => mk_abs (f, ``CL_Term_Term_const CL_Term_BConst_nat [^f ^v]``)) end
  | ("addfn", [k]) => let val k = dec numSyntax.num k val n = mk_var ("n", numSyntax.num) in mk_abs (n, numSyntax.mk_plus (n, k)) end
  | _ => raise Fail ("function argument " ^ c);

(* ---------- printer: term (normal form) -> S-expression string ---------- *)
fun ev1 t = rhs (concl (QCONV EVAL t)) handle _ => t;
fun esc s = String.translate (fn #"\"" => "\\\"" | #"\\" => "\\\\" | c => str c) s;
fun char_code t = (case dest_thy_const (rator t) of {Name = "CL_Char_ofNatAux", ...} => Arbnum.toString (numSyntax.dest_numeral (rand t)) | _ => raise Fail "char")
  handle _ => raise Fail "char";
fun ev1 t = rhs (concl (QCONV EVAL t)) handle _ => t;
fun mem_const (c : term) cs = List.exists (fn d => #Name (dest_thy_const d) = #Name (dest_thy_const c) andalso #Thy (dest_thy_const d) = #Thy (dest_thy_const c)) cs;
fun pr (t : term) : string =
  let val ty = type_of t in
  if numSyntax.is_numeral t then Arbnum.toString (numSyntax.dest_numeral t)
  else if aconv t boolSyntax.T then "T"
  else if aconv t boolSyntax.F then "F"
  else if wordsSyntax.is_word_literal t then Arbnum.toString (Arbnum.mod (wordsSyntax.dest_word_literal t, Arbnum.pow (Arbnum.two, Arbnum.fromInt (if ty = ``:word32`` then 32 else 64))))
  else if intSyntax.is_int_literal t then Arbint.toString (intSyntax.int_of_term t)
  else if is_op "fmap" ty then
    let fun is_fup t = (case strip_comb t of (h, [_, _]) => is_const h andalso #Name (dest_thy_const h) = "FUPDATE" | _ => false)
        fun collect t seen = if is_fup t then
                                let val (m, (k, v)) = (fn (_, [m, kv]) => (m, pairSyntax.dest_pair kv) | _ => raise Fail "fup") (strip_comb t)
                                    val rest = collect m (k :: seen)
                                in if List.exists (fn k' => aconv k k') seen then rest else (k, v) :: rest end
                             else []
        val kvs = collect t []
        val strs = map (fn (k, v) => (pr k, pr (ev1 v))) kvs
        val sorted = Listsort.sort (fn ((a, _), (b, _)) => String.compare (a, b)) strs
    in "(map [" ^ String.concatWith " " (map (fn (k, v) => "(pair " ^ k ^ " " ^ v ^ ")") sorted) ^ "])" end
  else if ty = chary then "(c " ^ char_code t ^ ")"
  else if ty = ``:CL_Char list`` then
    let val cs = map char_code (#1 (listSyntax.dest_list t))
        val ok = List.all (fn c => let val n = valOf (Int.fromString c) in n >= 32 andalso n < 127 end) cs
    in if ok then "\"" ^ esc (String.implode (map (fn c => Char.chr (valOf (Int.fromString c))) cs)) ^ "\""
       else "(s " ^ String.concatWith " " cs ^ ")" end
  else if listSyntax.is_list t then "[" ^ String.concatWith " " (map pr (#1 (listSyntax.dest_list t))) ^ "]"
  else if pairSyntax.is_pair t then let val (a, b) = pairSyntax.dest_pair t in "(pair " ^ pr a ^ " " ^ pr b ^ ")" end
  else if optionSyntax.is_none t then "none"
  else if optionSyntax.is_some t then "(some " ^ pr (optionSyntax.dest_some t) ^ ")"
  else case TypeBase.fetch ty of
      SOME ti =>
        let val flds = TypeBasePure.fields_of ti in
          if not (null flds) then "(rec " ^ String.concatWith " " (map (fn (_, fi) => pr (ev1 (mk_comb (#accessor fi, t)))) flds) ^ ")"
          else let val (h, args) = strip_comb t in
            if is_const h andalso mem_const h (TypeBasePure.constructors_of ti) then
              let val nm = #Name (dest_thy_const h) val p = tyop ty ^ "_"
                  val nm' = if String.isPrefix p nm then String.extract (nm, size p, NONE) else nm in
                if null args then nm' else "(" ^ String.concatWith " " (nm' :: map pr args) ^ ")" end
            else "?<" ^ term_to_string t ^ ">" end
        end
    | NONE => "?<" ^ term_to_string t ^ ">"
  end;

(* ---------- driver ---------- *)
fun const_of nm = case Parse.Term [QUOTE nm] of t =>
  if is_const t then (let val tvs = type_vars_in_term t in inst (map (fn v => v |-> numSyntax.num) tvs) t end) else raise Fail ("unknown constant " ^ nm);
fun runCase (fields : string list) : bool * string * string =
  let val nm :: rest = fields
      val args = List.take (rest, length rest - 1)
      val expected = expand (List.last rest)
  in if nm = "PROBE" then
       let val tm = Parse.Term [QUOTE (hd args)]
           val got = pr (rhs (concl (with_timeout 60 (QCONV EVAL) tm)))
       in (got = expected, got, expected) end
     else
  let val c = const_of nm
      val (ats, _) = strip_fun (type_of c)
      val _ = if length ats < length args then raise Fail "too many args" else ()
      val tm = list_mk_comb (c, ListPair.mapEq (fn (t, a) => dec t (parse_sx a)) (List.take (ats, length args), args))
      val got = pr (rhs (concl (with_timeout 60 (QCONV EVAL) tm)))
  in (got = expected, got, expected) end end
  handle TIMEOUT => (false, "TIMEOUT 60s", "") | Fail s => (false, "ERROR " ^ s, "") | e => (false, "EXN " ^ General.exnMessage e, "");

val _ = pool := (List.foldl (fn (l, d) => case tabs l of [k, v] => Redblackmap.insert (d, k, v) | _ => d) (!pool) (readLines (golden ^ "/pool.tsv")));
val files = List.filter (fn f => f <> "pool.tsv" andalso String.isSuffix ".tsv" f)
  (let val d = OS.FileSys.openDir golden fun go a = case OS.FileSys.readDir d of NONE => rev a | SOME f => go (f :: a) in go [] end);
val files = Listsort.sort String.compare files;
val out = TextIO.openOut outfile;
val _ = List.app (fn f =>
  let val fn_ = String.substring (f, 0, size f - 4) in
  if not (null only) andalso not (List.exists (fn o' => o' = fn_) only) then () else
  let val lines = List.take (readLines (golden ^ "/" ^ f), maxcases) handle _ => readLines (golden ^ "/" ^ f)
      val t0 = Time.now ()
      val res = map (fn l => runCase (tabs l)) lines
      val bad = List.filter (fn (ok, _, _) => not ok) res
      val badl = ListPair.zip (lines, res)
      val _ = List.app (fn (l, (ok, g, e)) => if ok then () else TextIO.output (out, "MISMATCH " ^ fn_ ^ "\n  call: " ^ (if size l > 600 then String.substring (l, 0, 600) ^ "..." else l) ^ "\n  hol:  " ^ (if size g > 400 then String.substring (g, 0, 400) ^ "..." else g) ^ "\n  lean: " ^ (if size e > 400 then String.substring (e, 0, 400) ^ "..." else e) ^ "\n")) badl
      val _ = TextIO.flushOut out
      val _ = (!reset_hook) ()
      val _ = memo := Redblackmap.mkDict String.compare   (* drop the decoded pool terms (environments are large) *)
      val _ = PolyML.fullGC ()
  in print ("\nROW\t" ^ fn_ ^ "\t" ^ Int.toString (length lines) ^ "\t" ^ Int.toString (length bad) ^ "\t" ^
            Real.fmt (StringCvt.FIX (SOME 1)) (Time.toReal (Time.- (Time.now (), t0))) ^ "s\n") end end) files;
val _ = TextIO.closeOut out;
