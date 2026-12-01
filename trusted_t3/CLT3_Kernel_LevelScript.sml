Theory CLT3_Kernel_Level
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT_Kernel_Name
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.Name.nodup  ConLeche/Kernel/Level.lean:227-230 *)
Definition CL_Name_nodup_def:
  ((CL_Name_nodup : CL_Name list -> bool) [] <=> T) /\
  ((CL_Name_nodup : CL_Name list -> bool) (n :: ns) <=> ~MEM n ns /\ CL_Name_nodup ns)
End
