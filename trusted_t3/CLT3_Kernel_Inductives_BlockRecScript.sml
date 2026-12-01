Theory CLT3_Kernel_Inductives_BlockRec
Ancestors list option arithmetic words integer finite_map pred_set gcd string rich_list CLT_Prelude CLT3_Prelude CLT3_Kernel_Inductives_BlockShape CLT_Kernel_Level
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.blockLargeElimAllowed  ConLeche/Kernel/Inductives/BlockRec.lean:50-84 *)
Definition CL_blockLargeElimAllowed_def:
  CL_blockLargeElimAllowed (p:CL_BlockShape) nested <=>
    CL_Level_isNeverZero p.resSort \/
    ((p.large /\ CL_BlockShape_k p = 1) /\ ~nested) /\
    (CL_BlockShape_numCtors p = 0 \/ CL_BlockShape_numCtors p = 1)
End
