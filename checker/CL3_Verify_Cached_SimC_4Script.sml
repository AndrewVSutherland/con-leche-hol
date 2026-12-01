Theory CL3_Verify_Cached_SimC_4
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT3_Cached_StateC CLT3_Kernel_Core CLT3_Kernel_Env
  CLT3_Kernel_Error CLT_Kernel_Env CLT_Kernel_Expr CLT_Kernel_ExprOps CLT_Kernel_Level CLT_Kernel_Name
  CLT_Verify_Shift CL_T3FEnvOk CL_T3InstancesPairM CL_T3PairM CL_T3TeleS CL_T3Triple CL3_Kernel_Level_1
  CL3_Kernel_TypeChecker_1 CL3_Verify_Cached_SimC_1 CL3_Verify_Cached_SimC_2 CL3_Verify_Cached_SimC_3
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Aux: Lean's List.beq with the BEq instance of alpha given as relation eqb; the list_beq_* lemmas above are its equations *)
Definition CL_Cached_listBeq_def:
  (CL_Cached_listBeq (eqb:'a -> 'a -> bool) ([]:'a list) ([]:'a list) <=> T) /\
  (CL_Cached_listBeq eqb [] (y::ys) <=> F) /\
  (CL_Cached_listBeq eqb (x::xs) [] <=> F) /\
  (CL_Cached_listBeq eqb (x::xs) (y::ys) <=> eqb x y /\ CL_Cached_listBeq eqb xs ys)
End

(* Aux: Hashable (List alpha) of Lean core: foldl (fun r a => mixHash r (hash a)) 7 *)
Definition CL_Cached_hashList_def:
  CL_Cached_hashList (ha:'a -> word64) (l:'a list) : word64 =
    FOLDL (\r x. CL_mixHash r (ha x)) 7w l
End

(* Lean: ConLeche.Cached.instEquivBEqList_conLeche  Verify_Cached_SimC.lean:113 *)
(* Encoding: eqa / ha stand for the BEq and Hashable instances of alpha; (a == b) = true on lists is CL_Cached_listBeq eqa a b. *)
Theorem CL_Cached_instEquivBEqList_conLeche:
  !(eqa:'a -> 'a -> bool).
    ((!(a:'a). eqa a a) /\ (!(a:'a) (b:'a). eqa a b ==> eqa b a) /\
     (!(a:'a) (b:'a) (c:'a). eqa a b /\ eqa b c ==> eqa a c)) ==>
    (!(a:'a list). CL_Cached_listBeq eqa a a) /\
    (!(a:'a list) (b:'a list). CL_Cached_listBeq eqa a b ==> CL_Cached_listBeq eqa b a) /\
    (!(a:'a list) (b:'a list) (c:'a list).
       CL_Cached_listBeq eqa a b /\ CL_Cached_listBeq eqa b c ==> CL_Cached_listBeq eqa a c)
Proof
  gen_tac >> strip_tac >> rpt conj_tac
  >- (Induct >> simp [CL_Cached_listBeq_def])
  >- (Induct >> gen_tac >> Cases_on `b` >>
      simp [CL_Cached_listBeq_def] >> metis_tac [])
  >- (Induct >> gen_tac >> Cases_on `b` >>
      simp [CL_Cached_listBeq_def] >> gen_tac >> Cases_on `c` >>
      simp [CL_Cached_listBeq_def] >> metis_tac [])
QED

(* Lean: ConLeche.Cached.list_hash_fold  Verify_Cached_SimC.lean:156 *)
Theorem CL_Cached_list_hash_fold:
  !(eqa:'a -> 'a -> bool) (ha:'a -> word64).
    (!(x:'a) (y:'a). eqa x y ==> ha x = ha y) ==>
    !(a:'a list) (b:'a list). CL_Cached_listBeq eqa a b ==>
      !(r:word64). FOLDL (\r x. CL_mixHash r (ha x)) r a = FOLDL (\r x. CL_mixHash r (ha x)) r b
Proof
  rpt gen_tac >> strip_tac >> Induct >> gen_tac >> Cases_on `b` >>
  simp [CL_Cached_listBeq_def] >> strip_tac >>
  `ha h = ha h'` by metis_tac [] >> metis_tac []
QED

(* Lean: ConLeche.Cached.instLawfulHashableList_conLeche  Verify_Cached_SimC.lean:178 *)
(* Encoding: eqa / ha stand for the BEq and Hashable instances of alpha. *)
Theorem CL_Cached_instLawfulHashableList_conLeche:
  !(eqa:'a -> 'a -> bool) (ha:'a -> word64).
    (!(x:'a) (y:'a). eqa x y ==> ha x = ha y) ==>
    (!(a:'a list) (b:'a list). CL_Cached_listBeq eqa a b ==>
       CL_Cached_hashList ha a = CL_Cached_hashList ha b)
Proof
  simp [CL_Cached_hashList_def] >> metis_tac [CL_Cached_list_hash_fold]
QED
