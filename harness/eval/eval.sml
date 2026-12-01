(* HOL4 side of the evaluation harness.  Run from trusted/ by run.sh:
     GOLDEN=<dir> OUT=<file> hol < ../harness/eval/eval.sml
   For every golden/<fn>.tsv line `call<TAB>expected-sexp`: parse the call (`@name@` = pooled term of pool.tsv), evaluate it
   with EVAL, print the normal form in the S-expression grammar of Head.lean, compare strings. *)
val _ = List.app load ["stringSyntax", "indexedListsTheory", "Frag_PreludeTheory", "FragT_LevelTheory", "FragT_ModularTheory", "FragT_IsModelTheory", "FragT_LibTheory"];
val _ = computeLib.add_funs [listTheory.ZIP_def];
fun env v d = case OS.Process.getEnv v of SOME x => x | NONE => d;
val golden = env "GOLDEN" "../harness/eval/golden";
val outfile = env "OUT" "/tmp/eval_out.txt";
val only = case OS.Process.getEnv "ONLY" of SOME s => String.tokens (fn c => c = #",") s | NONE => [];

fun readLines f = let val ins = TextIO.openIn f
  fun go acc = case TextIO.inputLine ins of NONE => (TextIO.closeIn ins; rev acc)
    | SOME l => go ((if String.size l > 0 andalso String.sub (l, String.size l - 1) = #"\n" then String.substring (l, 0, String.size l - 1) else l) :: acc)
  in go [] end;
fun tabs l = String.fields (fn c => c = #"\t") l;

(* ---------- S-expression printer ---------- *)
fun strip s = case CharVector.findi (fn (_, c) => c = #"_") s of SOME (i, _) => String.extract (s, i + 1, NONE) | NONE => s;
fun mem_const (c : term) (cs : term list) = List.exists (fn d => #Name (dest_thy_const d) = #Name (dest_thy_const c) andalso #Thy (dest_thy_const d) = #Thy (dest_thy_const c)) cs;
fun ev1 t = rhs (concl (QCONV EVAL t)) handle e => t;
fun sx t : string =
  if numSyntax.is_numeral t then Arbnum.toString (numSyntax.dest_numeral t)
  else if aconv t boolSyntax.T then "T"
  else if aconv t boolSyntax.F then "F"
  else if stringSyntax.is_string_literal t then "\"" ^ stringSyntax.fromHOLstring t ^ "\""
  else if listSyntax.is_nil t then "[]"
  else if listSyntax.is_cons t then "[" ^ String.concatWith " " (map sx (#1 (listSyntax.dest_list t))) ^ "]"
  else if pairSyntax.is_pair t then let val (a, b) = pairSyntax.dest_pair t in "(pair " ^ sx a ^ " " ^ sx b ^ ")" end
  else if optionSyntax.is_none t then "none"
  else if optionSyntax.is_some t then "(some " ^ sx (optionSyntax.dest_some t) ^ ")"
  else
    let val ty = type_of t
        val ti = TypeBase.fetch ty
    in case ti of
         SOME ti' =>
           let val flds = TypeBasePure.fields_of ti'
           in if not (null flds) then
                "(rec " ^ String.concatWith " " (map (fn (_, fi) => sx (ev1 (mk_comb (#accessor fi, t)))) flds) ^ ")"
              else
                let val (h, args) = strip_comb t
                in if is_const h andalso mem_const h (TypeBasePure.constructors_of ti') then
                     (if null args then strip (#Name (dest_thy_const h))
                      else "(" ^ String.concatWith " " (strip (#Name (dest_thy_const h)) :: map sx args) ^ ")")
                   else "?<" ^ term_to_string t ^ ">"
                end
           end
       | NONE => "?<" ^ term_to_string t ^ ">"
    end;

(* ---------- evaluation ---------- *)
open bossLib;
(* bounded quantifiers over lists/oEL are not computable by EVAL alone: rewrite them to EVERY/EXISTS first *)
val bq1 = prove (``(!x. MEM x l ==> P x) <=> EVERY P l``, SIMP_TAC bool_ss [listTheory.EVERY_MEM]);
val bq2 = prove (``(?x. MEM x l /\ P x) <=> EXISTS P l``, SIMP_TAC bool_ss [listTheory.EXISTS_MEM, CONJ_ASSOC]);
val bq3 = prove (``(!i f. oEL i l = SOME f ==> P i f) <=> EVERY I (MAPi P l)``,
  rw[listTheory.oEL_EQ_EL, listTheory.EVERY_EL, indexedListsTheory.EL_MAPi, indexedListsTheory.LENGTH_MAPi] >> metis_tac[]);
val bq4 = prove (``(?l. o' = SOME (Expr_sort l)) <=> (case o' of SOME (Expr_sort _) => T | _ => F)``,
  Cases_on `o'` THEN SIMP_TAC (srw_ss()) [] THEN Cases_on `x` THEN SIMP_TAC (srw_ss()) []);
(* The predicates quantify over list members / indices.  EVAL cannot decide `!i f. oEL i l = SOME f ==> P i f` or `!x. MEM x l ==> P x`.
   Test-side derived equations: each definition theorem is rewritten by the proved lemmas bq1..bq4 (kernel-checked) into EVERY/EXISTS/MAPi/case
   form, and used *instead of* the definition in the compset.  The trusted theories are untouched. *)
val bq5 = prove (``(!n. (o':NestInfo option) = SOME n ==> P n) <=> (case o' of SOME n => P n | NONE => T)``,
  Cases_on `o'` THEN SIMP_TAC (srw_ss()) []);
val bqall = REDEPTH_CONV (HO_REWR_CONV bq5 ORELSEC HO_REWR_CONV bq1 ORELSEC HO_REWR_CONV bq2 ORELSEC HO_REWR_CONV bq3 ORELSEC HO_REWR_CONV bq4);
(* leaf-first: a definition compiled into the compset keeps the callee it saw, so callees are replaced before their callers *)
val derived = [("FragT_Decl", "Expr_Scoped"), ("FragT_Decl", "IndSpec_fieldScoped"), ("FragT_Decl", "IndSpec_fieldNoRecDep"),
               ("FragT_Spec", "NestInfo_Positive"), ("FragT_Decl", "IndSpec_NestScoped"), ("FragT_Decl", "IndSpec_Scoped"),
               ("FragT_Modular", "constantsOf")];
val _ = List.app (fn (thy, c) =>
  let val th = DB.fetch thy (c ^ "_def")
      val th' = CONV_RULE bqall th
      val cst = #1 (strip_comb (lhs (snd (strip_forall (hd (strip_conj (concl th')))))))
  in computeLib.del_consts [cst]; computeLib.add_funs [th'] end) derived;
val predicates : string list = [];
val pevTm = fn tm => rhs (concl (QCONV EVAL tm));

fun splitAt (s : string) : string list = String.fields (fn c => c = #"@") s;
val pooltab : (string, term) Redblackmap.dict ref = ref (Redblackmap.mkDict String.compare);
fun loadPool () =
  List.app (fn l => case tabs l of [n, txt] => pooltab := Redblackmap.insert (!pooltab, n, Parse.Term [QUOTE txt]) | _ => ())
           (readLines (golden ^ "/pool.tsv"));
fun mkQuote s =
  let fun go (i, [], acc) = rev acc
        | go (i, x :: xs, acc) = if i mod 2 = 0 then go (i + 1, xs, QUOTE x :: acc)
                                 else go (i + 1, xs, ANTIQUOTE (Redblackmap.find (!pooltab, x)) :: acc)
  in go (0, splitAt s, []) end;

fun runCase fn_ call expected =
  let val tm = Parse.Term (mkQuote call)
      val tm' = if List.exists (fn p => p = fn_) predicates then pevTm tm else rhs (concl (QCONV EVAL tm))
      val got = sx tm'
  in (got = expected, got) end
  handle e => (false, "EXN " ^ General.exnMessage e);

val _ = loadPool ();
val out = TextIO.openOut outfile;
val files = List.filter (fn f => String.isSuffix ".tsv" f andalso f <> "pool.tsv")
              (let val d = OS.FileSys.openDir golden
                   fun go acc = case OS.FileSys.readDir d of NONE => (OS.FileSys.closeDir d; acc) | SOME f => go (f :: acc)
               in go [] end);
val files = Listsort.sort String.compare files;
val _ = List.app (fn f =>
  let val fn_ = String.substring (f, 0, size f - 4) in
    if not (null only) andalso not (List.exists (fn x => x = fn_) only) then () else
    let val lines = readLines (golden ^ "/" ^ f)
        val t0 = Time.now ()
        val res = map (fn l => case tabs l of [c, e] => (c, e, runCase fn_ c e) | _ => (l, "", (false, "BADLINE"))) lines
        val bad = List.filter (fn (_, _, (ok, _)) => not ok) res
        val _ = List.app (fn (c, e, (_, g)) => TextIO.output (out, "MISMATCH " ^ fn_ ^ "\n  call: " ^ c ^ "\n  lean: " ^ e ^ "\n  hol:  " ^ g ^ "\n")) bad
        val _ = TextIO.output (out, "ROW\t" ^ fn_ ^ "\t" ^ Int.toString (length lines) ^ "\t" ^ Int.toString (length bad) ^ "\n")
        val _ = TextIO.flushOut out
    in print ("\nROW\t" ^ fn_ ^ "\t" ^ Int.toString (length lines) ^ "\t" ^ Int.toString (length bad) ^ "\t" ^
              Real.fmt (StringCvt.FIX (SOME 1)) (Time.toReal (Time.- (Time.now (), t0))) ^ "s\n") end
  end) files;
val _ = TextIO.closeOut out;
