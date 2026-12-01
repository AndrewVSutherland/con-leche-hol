Theory CLT_SetTheory_Derive_Graphs
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_SetTheory_Core CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Sep
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.graph  ConLeche/SetTheory/Derive/Graphs.lean:32-34 *)
Definition CL_SetTheory_graph_def:
  CL_SetTheory_graph L FF A = L.image (\x. CL_SetTheory_kpair L x (FF x)) A
End

(* Lean: ConLeche.SetTheory.sigmaPairs  ConLeche/SetTheory/Derive/Graphs.lean:107-109 *)
Definition CL_SetTheory_sigmaPairs_def:
  CL_SetTheory_sigmaPairs L A B = L.sUnion (L.image (\x. L.image (\y. CL_SetTheory_kpair L x y) (B x)) A)
End

(* Lean: ConLeche.SetTheory.app  ConLeche/SetTheory/Derive/Graphs.lean:73-77 *)
Definition CL_SetTheory_app_def:
  CL_SetTheory_app L f a =
    if f = CL_SetTheory_pt L then
      CL_SetTheory_pt L
    else
      L.sUnion (CL_SetTheory_sep L (L.sUnion (L.sUnion f)) (\y. L.Mem (CL_SetTheory_kpair L a y) f))
End

(* Lean: ConLeche.SetTheory.piSet  ConLeche/SetTheory/Derive/Graphs.lean:137-141 *)
Definition CL_SetTheory_piSet_def:
  CL_SetTheory_piSet L A B =
    CL_SetTheory_sep L (L.power (CL_SetTheory_sigmaPairs L A B))
      (\f.
         !x.
           L.Mem x A ==>
           (?y. L.Mem (CL_SetTheory_kpair L x y) f /\ (!y'. L.Mem (CL_SetTheory_kpair L x y') f ==> y' = y)))
End
