import Holant.ScalarCoverActualPeriod
import Holant.ScalarCoverBookData
import Holant.ScalarCoverBookProduct
import Holant.ScalarBookPurePalette

/-! The normalized pure route period supplies the pure factor's unit
test for the actual phase-free cover. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Gauge Cook.Directed Conditional Slot Change Assembly Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus PhaseFlow.Palette
open scoped Classical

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
  {k : Type} [Field k] (ν : Descent.Place k)
  {e : ℕ} (he : 0 < e) (hp : W.Period f e)

include ho hp in
theorem cover_phaseFree_unit {L : Set ℂ} (book : ∀ v, Book F f L v)
    (hU : ∀ e, B.U (pin.symm (e,true)) = (B.U (pin.symm (e,false)))ᴴᵀ)
    (hL : ν.Avoids (protect L)) (hM : ν.Avoids (protect (detNormalized L (Fintype.card D))))
    (hcycle : ν.Avoids (Pauli.FiniteForm.cycleTraceMenu (Fintype.card D) he).values)
    (registered : ∀ (s : ∀ u : Ω × V, Slice (W.Row u.2 (x u.1 u.2).val) (retained x u) → ℂ),
      (∀ u, ∃ c : ℂ, c ≠ 0 ∧ s u = c • Book.residualRow (x u.1 u.2) (T u)) →
      (∀ u a, s u a ≠ 0 → ν.A.valuation (s u a) = 1 ∧ ν.A.valuation (star (s u a)) = 1) →
      let z := B.keptSum edge x h hal s
      z ≠ 0 → ν.A.valuation z = 1 ∧ ν.A.valuation (star z) = 1) :
    let z := trace (tensor (liftPin pin edge) (fun u => (book u.2).phaseFree (x u.1 u.2)))
    z ≠ 0 → ν.A.valuation z = 1 ∧ ν.A.valuation (star z) = 1 := by
  choose s M hpath _hlist hshape hunit heq using
    fun u : Ω × V => (book u.2).normalized_row (x u.1 u.2) (T u) ν hL hM
  let m (p : CoverPair x T) : PairTable x T p := M p.1 p.2
  have hsep : RowSeparation x T book s m := by
    rintro ⟨q,v⟩ y
    exact heq (q,v) y
  let idx : B.PureWire edge x ≃ Fin (Fintype.card (B.PureWire edge x)) := Fintype.equivFin _
  have hroute := B.pure_cover_unit edge x h hal ho T idx ν he hp hcycle m (by
    rintro ⟨u,p⟩
    exact hpath u p)
  exact B.cover_phaseFree_unit_of_separation edge x h hal T ν book hU s m hsep
    (registered s hshape hunit) hroute

end Holant.Pauli.Sites.Selection.Plan.Viewed
