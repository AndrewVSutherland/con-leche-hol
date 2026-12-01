Theory CL3_SetModel_Access_2
Ancestors
  list rich_list option arithmetic words integer finite_map gcd string alist sum combin relation pred_set pair
  CLT_Prelude CLT3_Prelude CL_T3Lemmas CL_T3Instances CLT_SetTheory_Core CLT_SetTheory_Derive_Empty
  CLT_SetTheory_Derive_Graphs CLT_SetTheory_Derive_LfpFam CLT_SetTheory_Derive_LfpTuple
  CLT_SetTheory_Derive_Pair CLT_SetTheory_Derive_Pt CLT_SetTheory_Derive_Tg CL3_SetModel_Iter_1
  CL3_SetTheory_Derive_LfpTuple_1 CL3_SetTheory_Derive_LfpTuple_2 CL3_SetModel_Access_1
Libs intLib wordsLib

val _ = (intLib.deprecate_int (); numLib.prefer_num ());

(* Lean: ConLeche.SetTheory.BT  SetModel_Access.lean:93 *)
(* HOL4's Datatype cannot define a type recursing under `V -> _` (same obstacle and encoding as CL_SetTheory_Tower_TeleS in CL_T3TeleS):
   BT V is an instance of the inftree type; leaf = iLf (), node f = iNd () f. *)
Type CL_SetTheory_BT = “:(unit, unit, 'V) inftree”

Overload CL_SetTheory_BT_leaf = “iLf () : (unit, unit, 'V) inftree”
Overload CL_SetTheory_BT_node = “iNd () : ('V -> (unit, unit, 'V) inftree) -> (unit, unit, 'V) inftree”

(* Aux: structural recursion over BT (Definition cannot prove termination of a recursion through `V -> _`) *)
Theorem CL_SetTheory_BT_Axiom:
  !(z:'r) (g:('V -> 'V CL_SetTheory_BT) -> ('V -> 'r) -> 'r).
    ?(h:'V CL_SetTheory_BT -> 'r).
      h CL_SetTheory_BT_leaf = z /\ !(f:'V -> 'V CL_SetTheory_BT). h (CL_SetTheory_BT_node f) = g f (h o f)
Proof
  rpt gen_tac >>
  mp_tac (ISPECL [“\(u:unit). (z:'r)”, “\(b:unit) (f:'V -> 'V CL_SetTheory_BT) (r:'V -> 'r). (g f r):'r”] inftreeTheory.inftree_Axiom) >>
  simp []
QED

(* Aux: the recursor of BT, used to define the functions on BT below *)
Definition CL_SetTheory_BT_rec_def:
  (CL_SetTheory_BT_rec : 'r -> (('V -> 'V CL_SetTheory_BT) -> ('V -> 'r) -> 'r) -> 'V CL_SetTheory_BT -> 'r) (z:'r)
    (g:('V -> 'V CL_SetTheory_BT) -> ('V -> 'r) -> 'r) =
    @(h:'V CL_SetTheory_BT -> 'r).
      h CL_SetTheory_BT_leaf = z /\ !(f:'V -> 'V CL_SetTheory_BT). h (CL_SetTheory_BT_node f) = g f (h o f)
End

Theorem CL_SetTheory_BT_rec_leaf:
  CL_SetTheory_BT_rec (z:'r) (g:('V -> 'V CL_SetTheory_BT) -> ('V -> 'r) -> 'r) CL_SetTheory_BT_leaf = z
Proof
  mp_tac (SELECT_RULE (SPEC_ALL CL_SetTheory_BT_Axiom)) >> simp [CL_SetTheory_BT_rec_def]
QED

Theorem CL_SetTheory_BT_rec_node:
  CL_SetTheory_BT_rec (z:'r) (g:('V -> 'V CL_SetTheory_BT) -> ('V -> 'r) -> 'r) (CL_SetTheory_BT_node f) =
  g f (\(a:'V). CL_SetTheory_BT_rec z g (f a))
Proof
  mp_tac (SELECT_RULE (SPEC_ALL CL_SetTheory_BT_Axiom)) >> simp [CL_SetTheory_BT_rec_def] >> strip_tac >>
  first_x_assum (qspec_then ‘f’ mp_tac) >> simp [combinTheory.o_DEF] >> strip_tac >> simp [ETA_AX]
QED
