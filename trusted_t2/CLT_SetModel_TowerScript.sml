Theory CLT_SetModel_Tower
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_SetModel_Ops CLT_SetTheory_Core CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Univ
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetModel.TowerEnds  ConLeche/SetModel/Tower.lean:32-35 *)
Definition CL_SetModel_TowerEnds_def:
  (CL_SetModel_TowerEnds L 0 X n <=> X = CL_SetTheory_univ L n) /\
  (CL_SetModel_TowerEnds L (SUC k) X n <=>
     (?A B. X = CL_SetModel_piV L A B /\ (!a. L.Mem a A ==> CL_SetModel_TowerEnds L k (B a) n)))
End

(* Lean: ConLeche.SetModel.TowerEndsPt  ConLeche/SetModel/Tower.lean:37-41 *)
Definition CL_SetModel_TowerEndsPt_def:
  (CL_SetModel_TowerEndsPt L 0 X n <=> X = CL_SetTheory_pt L \/ X = CL_SetTheory_univ L n) /\
  (CL_SetModel_TowerEndsPt L (SUC k) X n <=>
     X = CL_SetTheory_pt L \/
     (?A B. X = CL_SetModel_piV L A B /\ (!a. L.Mem a A ==> CL_SetModel_TowerEndsPt L k (B a) n)))
End
