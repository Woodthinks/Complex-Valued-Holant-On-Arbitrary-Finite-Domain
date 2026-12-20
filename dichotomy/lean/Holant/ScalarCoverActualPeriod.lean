import Holant.ScalarCoverRouteSum
import Holant.ScalarCoverPeriodLifts

/-! A nonzero pure contraction of a compatible cover is a unit whenever
the actual original unregistered travels have the specified uniform
projective period. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local Oracle.Tour
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus
open scoped Classical

private theorem matrix_one_retype {Y : Type} {M : Matrix Y Y ℂ} {a b : DecidableEq Y}
    (h : let _ : DecidableEq Y := a; M = 1) :
    let _ : DecidableEq Y := b; M = 1 := by
  cases Subsingleton.elim a b
  exact h

private theorem numbered_route_unit {k : Type} [Field k] (ν : Descent.Place k)
    {d e : ℕ} (he : 0 < e) (avoid : ν.Avoids (Pauli.FiniteForm.cycleTraceMenu d he).values)
    {α : Type} [Fintype α] {n : ℕ} (r : α × Bool ≃ Oracle.Tour.End n)
    (X : Fin n → Type) [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)]
    (M : ∀ p : α, Matrix (X (r (p,false)).1) (X (r (p,true)).1) ℂ)
    (bound : ∀ i, Fintype.card (X i) ≤ d)
    (dim : ∀ p, Fintype.card (X (r (p,false)).1) = Fintype.card (X (r (p,true)).1))
    (det : ∀ p, enumeratedDet (M p) (dim p) = 1)
    (period : let P := Pairing.fromEnds r
      ∀ (sizes : ∀ s : Oracle.Tour.End n, Fintype.card (X s.1) = Fintype.card (X (P.join s).1))
        (i : Fin (count P.cycleMap)), ∃ c : ℂ,
        (List.ofFn (typedWalk P.cycleMap (P.dimension_along sizes)
          (P.orientedMatrix (Pairing.pairEntries (D:=X) r M)) i).matrices).prod ^ e = c • 1) :
    let y := ∑ z : ∀ j, X j, ∏ p, M p (z (r (p,false)).1) (z (r (p,true)).1)
    y ≠ 0 → ν.A.valuation y = 1 ∧ ν.A.valuation (star y) = 1 := by
  let P := Pairing.fromEnds r
  have sizes (s : Oracle.Tour.End n) : Fintype.card (X s.1) = Fintype.card (X (P.join s).1) := by
    obtain ⟨⟨p,b⟩,rfl⟩ := r.surjective s
    rw [show P.join (r (p,b)) = r (p,!b) from Pairing.fromEnds_join r p b]
    cases b
    · exact dim p
    · exact (dim p).symm
  have stepDet := Pairing.pairEntries_det (D:=X) r M sizes (fun p => ⟨dim p,det p⟩)
  have oriented := Pairing.orientedMatrix_det (D:=X) P (Pairing.pairEntries (D:=X) r M) sizes stepDet
  have walkDet := typedWalk_det (D:=X) P.cycleMap (P.dimension_along sizes)
    (P.orientedMatrix (Pairing.pairEntries (D:=X) r M)) oriented
  obtain ⟨_,trace⟩ := Pairing.fromEnds_trace (D:=X) r M dim
  dsimp only
  rw [trace]
  intro live
  refine ClassicalSum.Cycle.Walk.unit_product ν he avoid _ ?_ live
  intro w hw
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
  exact ⟨Fintype.card_pos,bound (seed P.cycleMap i),walkDet i,period sizes i⟩

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection}
  {A : W.Diagonal r} {F : W.Slots} {pin : (Σ v, I v) ≃ C × Bool}
  {P : Plan pin A F} (B : P.Viewed)
  {Ω : Type} [Fintype Ω] [DecidableEq Ω] {f : Input ℂ D I}
  (edge : C → Equiv.Perm Ω) (x : Ω → ∀ v, Occupied W f v)
  (h : ∀ q e, (B.branchNetwork f).label e true
    (x (edge e q) ((B.branchNetwork f).site e true)) =
      (B.branchNetwork f).label e false (x q ((B.branchNetwork f).site e false)))
  (hal : Aligned N.sides pin) (ho : W.Opposite F)
  (T : ∀ u, CoverBlock (A:=A) (F:=F) x u)
  {n : ℕ} (idx : B.PureWire edge x ≃ Fin n)

include ho idx in
theorem pure_cover_unit {k : Type} [Field k] (ν : Descent.Place k)
    {e : ℕ} (he : 0 < e) (hp : W.Period f e)
    (hν : ν.Avoids (Pauli.FiniteForm.cycleTraceMenu (Fintype.card D) he).values)
    (M : ∀ p : CoverPair x T, PairTable x T p)
    (hM : ∀ p, (∃ c : ℂ, c ≠ 0 ∧ M p = c • Book.pureRow (x p.1.1 p.1.2) (T p.1) p.2) ∧
      enumeratedDet (M p) (Book.pair_card (x p.1.1 p.1.2) (T p.1) p.2) = 1) :
    let y := B.pureSum edge x h hal T M
    y ≠ 0 → ν.A.valuation y = 1 ∧ ν.A.valuation (star y) = 1 := by
  let r₀ := B.routeEnds edge x h hal T idx
  let X := B.routeCarrier edge x idx
  let A₀ := B.routeTable edge x h hal T idx M
  let s (j : Oracle.Tour.End n) := B.routePhysicalEnd edge x idx j
  let _ : ∀ j, Nonempty (X j) := fun j => (W.item (headAt pin (idx.symm j).val.1.2)).L.live _ _
  have det (p : CoverPair x T) :=
    B.routeTable_det edge x h hal T idx M (fun p => (hM p).2) p
      (B.routeTable_dims edge x h hal T idx p)
  have equal := B.pure_sum_route edge x h hal T idx M
  intro _ live
  have unit := numbered_route_unit ν he hν r₀ X A₀
    (fun j => (W.item (headAt pin (idx.symm j).val.1.2)).L.slot_le _ _)
    (B.routeTable_dims edge x h hal T idx) det
    (fun sizes => pairedWalk_period (X:=X) (Pairing.fromEnds r₀)
      (fun j => B.axisEndPoint edge x (s j)) (fun j => B.endFrame edge x h (s j))
      (fun j => (B.endFrame edge x h (s j))ᴴ)
      (fun j => matrix_one_retype (B.endFrame_iso edge x h (s j)).1)
      (fun j => (B.endFrame_iso edge x h (s j)).2)
      (Pairing.pairEntries (D:=X) r₀ A₀) sizes hp
      (fun j z => (idx.symm j.1).property ((B.axisRetained_end edge x h hal (s j)).mpr z))
      (B.paired_cast_leap edge x h hal ho T idx M (fun p => (hM p).1)))
    (equal.symm.trans_ne live)
  exact ⟨(congrArg ν.A.valuation equal).trans unit.1,
    (congrArg ν.A.valuation (congrArg star equal)).trans unit.2⟩

end Holant.Pauli.Sites.Selection.Plan.Viewed
