import Holant.CartanChoice
import Holant.CartanReconstruct

/-! Extending any one torus direction to a stabilizing tuple at its site. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Matrix Finset Bundle Holant.Cartan
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
    {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}

namespace Choice
variable (L : Choice R g)

theorem partners (i : I) (hj : ∃ j, j ≠ i) (M : Op (K i)) (hm : M ∈ L.torus i) :
    ∃ Y : ∀ j, Op (K j), (∀ j, Y j ∈ L.torus j) ∧ Y i = 0 ∧
      slot (one K i) M g = ∑ j, slot (one K j) (Y j) g := by
  obtain ⟨x,hx,rfl⟩ := hm
  obtain ⟨y,hy,he⟩ := L.site.flow.reconstruct i (L.site.covers i hj) L.T L.push x hx
  let Z j := L.site.pushTo j i y
  have e : (∑ j, L.site.pushTo i j (Z j)) = x := he
  refine ⟨fun j => (Z j).val,fun j => (L.member j _).mpr (L.push j i y hy),?_,?_⟩
  · simp [Z]
  let A := (responseAt (one K i) g).comp (Space R g i).subtype
  change A x = ∑ j, slot (one K j) (Z j) g
  rw [← e,map_sum]
  apply sum_congr rfl
  intro j _
  by_cases hij : j = i
  · subst j
    change A _ = slot _ (L.site.pushTo i i y).val g
    rw [L.site.push_self]
    exact rfl
  exact (L.site.push_slot hij y).symm

theorem extend (i : I) (hj : ∃ j, j ≠ i) (M : Op (K i)) (hm : M ∈ L.torus i) :
    ∃ Y : ∀ j, Op (K j), (∀ j, Y j ∈ L.torus j) ∧ Y i = M ∧
      (∑ j, slot (one K j) (Y j) g) = 0 := by
  obtain ⟨Z,hz,hi,he⟩ := L.partners i hj M hm
  let X : ∀ j, Op (K j) := Pi.single i M
  refine ⟨fun j => X j - Z j,fun j => (L.torus j).sub_mem ?_ (hz j),?_,?_⟩
  · by_cases h : j = i
    · subst j; simpa [X] using hm
    simp [X,h]
  · simp [X,hi]
  simp only [slot_sub,Finset.sum_sub_distrib,← he]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [X]
  intro j _ h
  ext
  simp [X,h,slot,kernel]

end Choice
end Holant.Pauli.Change
