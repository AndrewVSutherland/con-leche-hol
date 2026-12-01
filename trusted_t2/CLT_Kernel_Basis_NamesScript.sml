Theory CLT_Kernel_Basis_Names
Ancestors list option arithmetic words integer finite_map gcd string CLT_Prelude CLT_Kernel_Name
Libs intLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.eqName  ConLeche/Kernel/Basis/Names.lean:17-18 *)
Definition CL_eqName_def:
  CL_eqName = CL_Name_str CL_Name_anonymous (CL_Str "Eq")
End

(* Lean: ConLeche.eqReflName  ConLeche/Kernel/Basis/Names.lean:20-21 *)
Definition CL_eqReflName_def:
  CL_eqReflName = CL_Name_str CL_eqName (CL_Str "refl")
End

(* Lean: ConLeche.natName  ConLeche/Kernel/Basis/Names.lean:23-24 *)
Definition CL_natName_def:
  CL_natName = CL_Name_str CL_Name_anonymous (CL_Str "Nat")
End

(* Lean: ConLeche.natZeroName  ConLeche/Kernel/Basis/Names.lean:26-27 *)
Definition CL_natZeroName_def:
  CL_natZeroName = CL_Name_str CL_natName (CL_Str "zero")
End

(* Lean: ConLeche.natSuccName  ConLeche/Kernel/Basis/Names.lean:29-30 *)
Definition CL_natSuccName_def:
  CL_natSuccName = CL_Name_str CL_natName (CL_Str "succ")
End

(* Lean: ConLeche.emptyName  ConLeche/Kernel/Basis/Names.lean:32-32 *)
Definition CL_emptyName_def:
  CL_emptyName = CL_Name_str CL_Name_anonymous (CL_Str "Empty")
End

(* Lean: ConLeche.falseName  ConLeche/Kernel/Basis/Names.lean:34-38 *)
Definition CL_falseName_def:
  CL_falseName = CL_Name_str CL_Name_anonymous (CL_Str "False")
End

(* Lean: ConLeche.quotName  ConLeche/Kernel/Basis/Names.lean:40-41 *)
Definition CL_quotName_def:
  CL_quotName = CL_Name_str CL_Name_anonymous (CL_Str "Quot")
End

(* Lean: ConLeche.quotMkName  ConLeche/Kernel/Basis/Names.lean:43-44 *)
Definition CL_quotMkName_def:
  CL_quotMkName = CL_Name_str CL_quotName (CL_Str "mk")
End

(* Lean: ConLeche.quotLiftName  ConLeche/Kernel/Basis/Names.lean:46-47 *)
Definition CL_quotLiftName_def:
  CL_quotLiftName = CL_Name_str CL_quotName (CL_Str "lift")
End

(* Lean: ConLeche.quotIndName  ConLeche/Kernel/Basis/Names.lean:49-50 *)
Definition CL_quotIndName_def:
  CL_quotIndName = CL_Name_str CL_quotName (CL_Str "ind")
End

(* Lean: ConLeche.quotSoundName  ConLeche/Kernel/Basis/Names.lean:52-53 *)
Definition CL_quotSoundName_def:
  CL_quotSoundName = CL_Name_str CL_quotName (CL_Str "sound")
End

(* Lean: ConLeche.stringName  ConLeche/Kernel/Basis/Names.lean:62-63 *)
Definition CL_stringName_def:
  CL_stringName = CL_Name_str CL_Name_anonymous (CL_Str "String")
End

(* Lean: ConLeche.stringOfListName  ConLeche/Kernel/Basis/Names.lean:65-66 *)
Definition CL_stringOfListName_def:
  CL_stringOfListName = CL_Name_str CL_stringName (CL_Str "ofList")
End

(* Lean: ConLeche.listName  ConLeche/Kernel/Basis/Names.lean:68-69 *)
Definition CL_listName_def:
  CL_listName = CL_Name_str CL_Name_anonymous (CL_Str "List")
End

(* Lean: ConLeche.listNilName  ConLeche/Kernel/Basis/Names.lean:71-72 *)
Definition CL_listNilName_def:
  CL_listNilName = CL_Name_str CL_listName (CL_Str "nil")
End

(* Lean: ConLeche.listConsName  ConLeche/Kernel/Basis/Names.lean:74-75 *)
Definition CL_listConsName_def:
  CL_listConsName = CL_Name_str CL_listName (CL_Str "cons")
End

(* Lean: ConLeche.charName  ConLeche/Kernel/Basis/Names.lean:77-78 *)
Definition CL_charName_def:
  CL_charName = CL_Name_str CL_Name_anonymous (CL_Str "Char")
End

(* Lean: ConLeche.andName  ConLeche/Kernel/Basis/Names.lean:80-90 *)
Definition CL_andName_def:
  CL_andName = CL_Name_str CL_Name_anonymous (CL_Str "And")
End

(* Lean: ConLeche.charOfNatName  ConLeche/Kernel/Basis/Names.lean:92-93 *)
Definition CL_charOfNatName_def:
  CL_charOfNatName = CL_Name_str CL_charName (CL_Str "ofNat")
End

(* Lean: ConLeche.reservedBasisNames  ConLeche/Kernel/Basis/Names.lean:95-102 *)
Definition CL_reservedBasisNames_def:
  CL_reservedBasisNames =
    [CL_eqName;
     CL_eqReflName;
     CL_Name_str CL_eqName (CL_Str "rec");
     CL_natName;
     CL_natZeroName;
     CL_natSuccName;
     CL_Name_str CL_natName (CL_Str "rec");
     CL_emptyName;
     CL_Name_str CL_emptyName (CL_Str "rec");
     CL_falseName;
     CL_Name_str CL_falseName (CL_Str "rec");
     CL_quotName;
     CL_quotMkName;
     CL_quotLiftName;
     CL_quotIndName;
     CL_quotSoundName]
End
