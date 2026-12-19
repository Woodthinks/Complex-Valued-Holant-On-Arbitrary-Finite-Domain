import Holant.CartanExtend
import Holant.TorusDiagonal

/-! A simultaneous frame realizes the entire diagonal tangent space.
Each change on one incident edge is canceled by changes on the others. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Gauge Mixing Matrix Finset Bundle Holant.Cartan
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
    {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}

namespace Choice
variable (L : Choice R g)

def Reads (i : I) (U : Rot (K i)) : Prop :=
  ∀ M ∈ L.torus i, ∃ p : K i → ℝ, realRotate U p = M

theorem reads_exists (i : I) : ∃ U, L.Reads i U := by
  obtain ⟨U,p,hp⟩ := joint (fun x : L.torus i => x.val)
    (fun x => (L.within i x.property).2.1)
    (fun x y => L.commute i x.property y.property)
  exact ⟨U,fun M hm => ⟨p ⟨M,hm⟩,hp ⟨M,hm⟩⟩⟩

variable {L} {i : I} {U : Rot (K i)} {Q : ∀ i, Rot (K i)}

theorem Reads.iff (h : L.Reads i U) (p : K i → ℝ) :
    realRotate U p ∈ L.torus i ↔ p ∈ toral (R i) U := by
  refine ⟨fun hm => (L.within i hm).1, fun hp =>
    L.maximal i hp (realRotate_hermitian U p) ?_⟩
  intro N hn
  obtain ⟨q,rfl⟩ := h N hn
  exact diagonal_commute _ _ _

theorem Reads.expand (h : L.Reads i U) {M : Op (K i)} (hm : M ∈ L.torus i) :
    ∃ p ∈ toral (R i) U, realRotate U p = M := by
  obtain ⟨p,rfl⟩ := h M hm
  exact ⟨p,(h.iff p).mp hm,rfl⟩

def Frames (L : Choice R g) (Q : ∀ i, Rot (K i)) : Prop := ∀ i, L.Reads i (Q i)

theorem Frames.extend (H : L.Frames Q) (i : I) (hj : ∃ j, j ≠ i)
    (x : K i → ℝ) (hx : x ∈ toral (R i) (Q i)) :
    ∃ y : ∀ j, K j → ℝ, (∀ j, y j ∈ toral (R j) (Q j)) ∧ y i = x ∧
      (∑ j, slot (one K j) (realRotate (Q j) (y j)) g) = 0 := by
  obtain ⟨Y,hy,hi,he⟩ := L.extend i hj _ (((H i).iff x).mpr hx)
  choose y hmem h using fun j => (H j).expand (hy j)
  exact ⟨y,hmem,read_inj (Q i) ((h i).trans hi),by simp only [h,he]⟩

end Choice
end Holant.Pauli.Change
