Theory CLT_SetTheory_Derive_Quot
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_SetTheory_Core CLT_SetTheory_Derive_Empty CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Sep
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.QuotRel  ConLeche/SetTheory/Derive/Quot.lean:35-42 *)
Inductive CL_SetTheory_QuotRel:
[CL_SetTheory_QuotRel_base:]
  (!a b.
     L.Mem a A /\ L.Mem b A /\ (?w. L.Mem w (CL_SetTheory_app L (CL_SetTheory_app L R a) b)) ==>
     CL_SetTheory_QuotRel L A R a b)
[CL_SetTheory_QuotRel_refl:]
  (!a. L.Mem a A ==> CL_SetTheory_QuotRel L A R a a)
[CL_SetTheory_QuotRel_symm:]
  (!a b. CL_SetTheory_QuotRel L A R a b ==> CL_SetTheory_QuotRel L A R b a)
[CL_SetTheory_QuotRel_trans:]
  (!a b c.
     CL_SetTheory_QuotRel L A R a b /\ CL_SetTheory_QuotRel L A R b c ==> CL_SetTheory_QuotRel L A R a c)
End

(* Lean: ConLeche.SetTheory.qclass  ConLeche/SetTheory/Derive/Quot.lean:44-45 *)
Definition CL_SetTheory_qclass_def:
  CL_SetTheory_qclass L A R a = CL_SetTheory_sep L A (\b. CL_SetTheory_QuotRel L A R a b)
End

(* Lean: ConLeche.SetTheory.quotSet  ConLeche/SetTheory/Derive/Quot.lean:65-67 *)
Definition CL_SetTheory_quotSet_def:
  CL_SetTheory_quotSet L u A R =
    if u = 0 then
      L.image (\x. CL_SetTheory_pt L) A
    else
      L.image (\a. CL_SetTheory_kpair L (CL_SetTheory_empty L) (CL_SetTheory_qclass L A R a)) A
End

(* Lean: ConLeche.SetTheory.quotClass  ConLeche/SetTheory/Derive/Quot.lean:70-74 *)
Definition CL_SetTheory_quotClass_def:
  CL_SetTheory_quotClass L u A R a =
    if u = 0 then
      CL_SetTheory_pt L
    else
      CL_SetTheory_kpair L (CL_SetTheory_empty L) (CL_SetTheory_qclass L A R a)
End

(* Lean: ConLeche.SetTheory.qrep  ConLeche/SetTheory/Derive/Quot.lean:150-152 *)
Definition CL_SetTheory_qrep_def:
  CL_SetTheory_qrep L u A R q =
    if ?a. L.Mem a A /\ q = CL_SetTheory_quotClass L u A R a then
      @x. L.Mem x A /\ q = CL_SetTheory_quotClass L u A R x
    else
      CL_SetTheory_empty L
End
