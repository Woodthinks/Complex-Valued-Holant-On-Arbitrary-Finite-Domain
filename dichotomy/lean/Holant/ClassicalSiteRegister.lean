import Holant.ClassicalHistoryGrid
import Holant.ClassicalSiteReady

/-!
# Conditional projective bases of a selected site

On every nonzero terminal branch we obtain a complete Pauli basis
at every free position of dimension greater than one. Equality of
its lines is available under the same physical label history.
-/

set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Sites.Selection

open Conditional Slot Change Assembly

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  [∀ p, DecidableEq (B p)]
  {N : Sites S I B} (W : N.Selection) (H : Physical S) (v : V) (a : W.LabelsAt v)

def history : History S where
  A := Config (Local I B v)
  J := W.LabelsAt v
  P := arena (N.P v)
  E := family (W.E v)
  code := ⟨family_sectors (fun t => (W.item ⟨v,t⟩).panel.sectors),
    copied_family H (fun t => (W.item ⟨v,t⟩).panel.gate)⟩
  val := a

abbrev localChart := Slot.Array.chart (W.grids v) a

theorem ket_available (c : ℂ) :
    (W.history H v a).Has (arena (N.P v)) (expand (W.localChart v a)
      (vecMulVec (c • W.ket v a) (star (c • W.ket v a)))) := by
  have h0 : (W.history H v a).Has (arena (N.P v))
      (vecMulVec (project (W.E v) (N.ket v) a) (star (project (W.E v) (N.ket v) a))) :=
    ⟨_,conditioned H (fun t => (W.item ⟨v,t⟩).panel.sectors)
      (fun t => (W.item ⟨v,t⟩).panel.gate) (N.available v),rfl⟩
  have he : W.localChart v a *ᵥ W.ket v a = project (W.E v) (N.ket v) a :=
    Slot.Array.restore (W.grids v) _ _
  rw [Channel.expand,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,
    Matrix.mulVec_smul,he]
  have hs {X : Type} (x : X → ℂ) :
      vecMulVec (c • x) (star (c • x)) = (c * star c) • vecMulVec x (star x) := by
    ext i j
    simp only [Matrix.vecMulVec_apply,Pi.star_apply,Pi.smul_apply,Matrix.smul_apply,
      smul_eq_mul,star_mul']
    ring
  rw [hs]
  exact h0.smul _

theorem registered {c : ℂ} (hr : Ready (c • W.ket v a)) (j : W.Positions v)
    (hd : 1 < hr.ranks.dim j) (hn : ∀ i, i ≠ j → hr.ranks.rank {i,j} ≠ 1) :
    (W.history H v a).Registered (arena (N.P v)) (Slot.chart (W.localChart v a) j) :=
  (W.history H v a).unpaired H (Slot.Array.grid (W.grids v)) a
    (family_sectors (fun t => (W.item ⟨v,t⟩).panel.sectors)) (W.history H v a).has
    (Slot.Array.available (W.grids v) H (fun i => (W.item ⟨v,i⟩).gates))
    hr (W.ket_available H v a c) hd hn

end Sites.Selection

end Holant.Pauli

