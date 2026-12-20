import Holant.ScalarCoverRegisteredNativeRead

/-! Restricting the final local ket table to a live retained pair gives
the same projective row as the stored registered factor. The discarded
pure pairs contribute a single scalar to the whole slice. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed

open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Oracle.Chart.Transfer Channel.Filtration.Link
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {Ω : Type} {f : Input ℂ D I}
  {x : Ω → ∀ v, Occupied W f v} {T : ∀ u, CoverBlock (A:=A) (F:=F) x u}
  {L : Set ℂ} (book : ∀ v, Book F f L v) (p : CoverRetainedPair x T)

abbrev CompletePairWord := Config (W.Row p.1.2 (x p.1.1 p.1.2).val)

def fullRetainedUpdate (y : CompletePairWord p) (a : RetainedPairCarrier p false) (b : RetainedPairCarrier p true) :
    CompletePairWord p := by
  let R := W.compatibleSet f p.1.2 (x p.1.1 p.1.2).val (T p.1).ready
  let base : RetainedPairWord p := fun i => y i.val
  exact fun i => if h : i ∈ retained x p.1 then R.keptUpdate p.2 base a b ⟨i,h⟩ else y i

def fullRetainedSlice (y : CompletePairWord p) :
    Matrix (RetainedPairCarrier p false) (RetainedPairCarrier p true) ℂ :=
  fun a b => (book p.1.2).g (x p.1.1 p.1.2) (fullRetainedUpdate p y a b)

variable {k : Type} [Field k] (ν : Descent.Place k) (rows : IntegralRows ν book x T)

omit [DecidableEq D] in
theorem fullRetainedSlice_factor (y : CompletePairWord p) :
    let base : RetainedPairWord p := fun i => y i.val
    let coeff := pureLocalTerm x T (fun q => (rows.pure q).map ν.A.subtype) p.1 y
    fullRetainedSlice book p y = coeff • (retainedSlice ν rows.reg p base).map ν.A.subtype := by
  rcases p with ⟨u,p⟩
  dsimp only
  ext a b
  let p' : CoverRetainedPair x T := ⟨u,p⟩
  let z := fullRetainedUpdate p' y a b
  let R := W.compatibleSet f u.2 (x u.1 u.2).val (T u).ready
  let base : RetainedPairWord p' := fun i => y i.val
  let stock (q : CoverPair x T) := (rows.pure q).map ν.A.subtype
  have reg : (fun i : retained x u => z i.val) = R.keptUpdate p base a b := by
    funext i
    exact dite_eq_left i.property
  have pure : pureLocalTerm x T stock u z = pureLocalTerm x T stock u y := by
    apply Finset.prod_congr rfl
    intro q _
    have first := q.property
    have last : q.val.val.2 ∉ retained x u := fun keep => q.property ((R.pairs q.val).mpr keep)
    exact congrArg₂ (stock ⟨u,q⟩) (dite_eq_right first) (dite_eq_right last)
  have value := congrArg (ν.A.subtype ∘ rows.reg u) reg
  exact (rows.product u z).trans ((congrArg₂ (· * ·) value pure).trans (mul_comm _ _))

omit [DecidableEq D] in
theorem fullRetainedSlice_source (y : CompletePairWord p)
    (live : ν.reduce (rows.reg p.1 (fun i => y i.val)) ≠ 0) :
    ∃ c : ℂ, fullRetainedSlice book p y = c • physicalRetainedPair p := by
  let base : RetainedPairWord p := fun i => y i.val
  obtain ⟨d,_,hd⟩ := retainedSlice_source ν rows.reg p
    (IntegralRows.retainedSource x T ν rows) base live
  let coeff := pureLocalTerm x T (fun q => (rows.pure q).map ν.A.subtype) p.1 y
  refine ⟨coeff * d,(fullRetainedSlice_factor book p ν rows y).trans ?_⟩
  exact (congrArg (coeff • ·) hd).trans (smul_smul coeff d (physicalRetainedPair p))

omit [DecidableEq D] in
theorem fullRetainedSlice_visit_read (y : CompletePairWord p)
    (live : ν.reduce (rows.reg p.1 (fun i => y i.val)) ≠ 0)
    {M : Matrix (RetainedPairCarrier p false) (RetainedPairCarrier p true) k}
    (computed : Along ν (fullRetainedSlice book p y) M) :
    Channel.Filtration.Link.Reads ν.A.subtype ν.reduce (physicalRetainedPair p) M := by
  obtain ⟨c,hc⟩ := fullRetainedSlice_source book p ν rows y live
  obtain ⟨I,hI,hM⟩ := computed
  exact ⟨I,c,hI.trans hc,hM⟩

variable {pin : (Σ v,I v) ≃ C × Bool} {P : Plan pin A F} (B : P.Viewed)
  (edge : C → Equiv.Perm Ω)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) {m : ℕ} (idx : B.KeptWire edge x ≃ Fin m)
  {A₀ : Type} (spin : ∀ e, B.numberedRetainedCarrier edge x idx e ↪ A₀)

theorem fullRetainedSlice_visit_padded_read (y : CompletePairWord p) (b : Bool) (scale : ℂ)
    (live : ν.reduce (rows.reg p.1 (fun i => y i.val)) ≠ 0) {M : Matrix A₀ A₀ k}
    (computed : Along ν
      (scale • B.paddedRetainedTable edge x h hal T idx spin p b (fullRetainedSlice book p y)) M) :
    Channel.Filtration.Link.Reads ν.A.subtype ν.reduce
      (B.paddedRetainedSource edge x h hal T idx spin p b) M := by
  obtain ⟨c,hc⟩ := fullRetainedSlice_source book p ν rows y live
  obtain ⟨J,hJ,hM⟩ := computed
  refine ⟨J,scale*c,?_,hM⟩
  rw [hJ,hc,B.paddedRetainedTable_smul edge x h hal T idx spin,smul_smul]

end Holant.Pauli.Sites.Selection.Plan.Viewed
