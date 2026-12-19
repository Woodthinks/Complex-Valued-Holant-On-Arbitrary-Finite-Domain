import Holant.ChannelFlagBooksScalar
import Holant.ChannelFlagGaussUnits

/-! A choice of normalized forms over the occupied sectors. Both the ket
and its dual have integral representatives after finitely many exclusions. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable [DecidableEq D] {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}


open Channel.Filtration.Physical (Input)
open Ready.Retained Slot.Array
variable {M J : FiniteForm.Menu} {K : W.Charts M} {f : Input ℂ D I}

open Change.Torus Holant.Cartan Holant.Cartan.Network
open Channel.Filtration.Physical (kind)
open Channel.Filtration.Local (Directions)
variable {Z : Set ℂ} {n : ℕ} (w t z : ∀ v,Directions (r.localDirections v))
  (v : V) (a : W.LabelsAt v)
  (H : Holant.Pauli.Physical S)

namespace Plan.Viewed
variable {P : Plan pin A F} (B : P.Viewed)
variable (h : Aligned N.sides pin)
  (hf : N.Prepared (fun v => r.expanded (w v)) n Z)
  (hw : ∀ v,r.fitted (w v))
  (hz : ∀ v i x,(Real.exp ((z v i).val (r.a ⟨v,i⟩ x)) : ℂ) ∈ Z)
  (h₁ : Selected K F (r.updated (fun v => r.adjust (w v) (z v)) t) J)
  (h₂ : W.CompleteAt (r.updated (fun v => r.adjust (w v) (z v)) t))


abbrev Occupied (W : N.Selection) (f : Input ℂ D I) (v : V) :=
  {a : W.LabelsAt v // W.ketAt f v a ≠ 0}

structure Book (F : W.Slots) (f : Input ℂ D I) (L : Set ℂ) (v : V) where
  κ : Occupied W f v → ℂ
  g : ∀ a : Occupied W f v,Config (W.Row v a.val) → ℂ
  phase : ∀ a,star (κ a) * κ a = 1
  form : ∀ a x,ket F f v a.val x = κ a * g a x
  listed : ∀ a x,g a x ∈ L

include H B h hf hw hz h₁ h₂ in
theorem books :
    Nonempty (∀ v,Book F (r.updated (fun v => r.adjust (w v) (z v)) t)
      (sectorList M J Z n) v) := by
  let f := r.updated (fun v => r.adjust (w v) (z v)) t
  choose κ g hκ hg hl using fun v (a : Occupied W f v) =>
    B.scalar w t z v a.val H h hf hw hz h₁ h₂ a.property
  exact ⟨fun v => ⟨κ v,g v,hκ v,hg v,hl v⟩⟩

def protect (L : Set ℂ) := L ∪ star '' L

theorem protect_finite {L : Set ℂ} (hL : L.Finite) : (protect L).Finite :=
  hL.union (hL.image _)

omit [DecidableEq D] in
theorem Book.integral {L : Set ℂ} (b : Book F f L v)
    {k : Type} [Field k] {ν : Descent.Place k} (hν : ν.Avoids (protect L))
    (a : Occupied W f v) (x : Config (W.Row v a.val)) :
    b.g a x ∈ ν.A ∧ star (b.g a x) ∈ ν.A := by
  by_cases he : b.g a x = 0
  · simp [he]
  have hl := b.listed a x
  exact ⟨(ν.A.valuation_le_one_iff _).mp (hν _ (.inl hl) he).le,
    (ν.A.valuation_le_one_iff _).mp
      (hν _ (.inr (Set.mem_image_of_mem _ hl)) (star_ne_zero.mpr he)).le⟩

end Plan.Viewed
end Holant.Pauli.Sites.Selection
