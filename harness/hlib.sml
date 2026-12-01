(* shared by verify_top.sml and trusted_dump.sml. Loaded into a `hol` session started in DIR. *)
val _ = Globals.linewidth := 10000000;
val _ = Globals.show_types := true;
val _ = Globals.show_numeral_types := true;
val _ = Globals.show_assums := true;
val _ = List.app (fn (n,v) => Feedback.set_trace n v)
  [("Unicode",0),("PP.avoid_unicode",1),("types",1),("numeral types",1),("print_tyabbrevs",0),
   ("pp_cases",0),("pp_unambiguous_comprehensions",1),("paranoid string literal printing",1),
   ("PP.qblock_smash_limit",1000)] handle _ => ();
fun oneline s = String.map (fn c => if c = #"\n" orelse c = #"\t" orelse c = #"\r" then #" " else c) s;
fun pp_term t = oneline (Parse.term_to_string t);
(* raw form: qualified constants + types, no notation, no abbreviations (immune to grammar/overload changes) *)
fun raw_ty ty =
  if Type.is_vartype ty then Type.dest_vartype ty
  else let val {Thy,Tyop,Args} = Type.dest_thy_type ty
       in Thy ^ "$" ^ Tyop ^ (if null Args then "" else "<" ^ String.concatWith "," (map raw_ty Args) ^ ">") end;
fun raw_tm t =
  if Term.is_var t then let val (n,ty) = Term.dest_var t in n ^ ":" ^ raw_ty ty end
  else if Term.is_const t then let val {Thy,Name,Ty} = Term.dest_thy_const t in Thy ^ "$" ^ Name ^ ":" ^ raw_ty Ty end
  else if Term.is_comb t then let val (f,x) = Term.dest_comb t in "(" ^ raw_tm f ^ " " ^ raw_tm x ^ ")" end
  else let val (v,b) = Term.dest_abs t in "(\\" ^ raw_tm v ^ ". " ^ raw_tm b ^ ")" end;
val raw = (case OS.Process.getEnv "THYDUMP_RAW" of SOME s => s <> "" andalso s <> "0" | NONE => false);
val show_tm = if raw then raw_tm else pp_term;
fun stmt th =
  let val hs = Thm.hyp th
      val hs = Lib.sort (fn a => fn b => String.<(show_tm a, show_tm b)) hs
  in (if null hs then "" else String.concatWith ", " (map show_tm hs) ^ " ") ^ "|- " ^ show_tm (Thm.concl th) end;
fun tags th =
  let val (os,ax) = Tag.dest_tag (Thm.tag th)
      val os = Lib.sort (fn a => fn b => String.<=(a,b)) os
      val ax = Lib.sort (fn a => fn b => String.<=(a,b)) ax
      val l = os @ map (fn a => "axiom:" ^ a) ax
  in if null l then "-" else String.concatWith "," l end;
fun version_string () =
  let val stamp = (let val is = TextIO.openIn (Globals.HOLDIR ^ "/tools/build-stamp")
                       val s = TextIO.inputAll is before TextIO.closeIn is in String.map (fn #"\n" => #" " | c => c) s end) handle _ => ""
  in "HOL4 [" ^ Globals.release ^ " " ^ Int.toString Globals.version ^ " (" ^ Thm.kernelid ^ ", " ^ stamp ^ ")]; Poly/ML " ^ PolyML.Compiler.compilerVersion end;
fun writefile path lines =
  let val os = TextIO.openOut path in List.app (fn l => TextIO.output (os, l ^ "\n")) lines; TextIO.closeOut os end;
fun sortby l = Lib.sort (fn (a,_) => fn (b,_) => String.<(a,b)) l;
