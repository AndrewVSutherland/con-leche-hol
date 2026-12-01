Theory CLT_Kernel_NatHash
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.natBigHash  ConLeche/Kernel/NatHash.lean:48-55 *)
val _ = new_constant("CL_natBigHash", “:num -> word64”);
