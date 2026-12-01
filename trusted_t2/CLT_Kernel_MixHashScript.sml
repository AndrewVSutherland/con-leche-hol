Theory CLT_Kernel_MixHash
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.mixHash32  ConLeche/Kernel/MixHash.lean:40-49 *)
Definition CL_mixHash32_def:
  CL_mixHash32 (h:word32) (k:word32) =
    let k1 = k * 3432918353w in
    let k2 = word_xor k1 (word_lsr k1 15) in
    let k3 = k2 * 461845907w in
    let h1 = word_xor h k3 in let h2 = word_or (word_lsl h1 13) (word_lsr h1 19) in h2 * 5w + 3864292196w
End
