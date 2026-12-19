import Holant.CartanGraph
import Holant.CartanFibres

/-! A family of compatible maximal abelian subspaces on all wires. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cartan.Network
open LinearMap Module Brackets
open scoped Classical
variable {W J : Type} {I : W → Type} {A : ∀ v, I v → Type}
    [∀ v i, AddCommGroup (A v i)] [∀ v i, Module ℝ (A v i)]
    {B : ∀ v i, Brackets (A v i)} {Q : ∀ v i, Form (A v i)}

variable [Fintype W] [Fintype J] [∀ v, Fintype (I v)]
    {s : J ⊕ J ≃ (Σ v,I v)}
    (P : Pairing s B Q) (R : ∀ v, Flow (B v) (Q v))

structure Tori where
  U : ∀ v i, Submodule ℝ (A v i)
  full : ∀ v i, (B v i).centralizer (U v i) = U v i
  push : ∀ v i j, ∀ x ∈ U v j, (R v).F i j x ∈ U v i
  edge : ∀ j x, P.swap j x ∈ U (dst s j).1 (dst s j).2 ↔
      x ∈ U (src s j).1 (src s j).2

theorem choose [∀ v i, FiniteDimensional ℝ (A v i)] : Nonempty (Tori P R) := by
  obtain ⟨L,hl,he,hr⟩ := joint P R
  refine ⟨fibre L,maximal L hl,?_,?_⟩
  · intro v i j x hx
    have hu := hr _ (single L hl v j hx)
    let z : Ports A := Pi.single v (Pi.single j x)
    apply (fibre_iff L v i _).mpr
    refine ⟨_,hu,?_⟩
    change (∑ k, (R v).F i k (z v k)) = _
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [z]
    exact fun k _ hk => by simp [z,hk]
  intro j x
  rw [fibre_iff,fibre_iff]
  constructor
  · rintro ⟨y,hy,h⟩
    refine ⟨P.turn y, he y hy, ?_⟩
    change entry y (dst s j) = _ at h
    change entry (P.switch y) (src s j) = _
    rw [P.at_src,h,LinearEquiv.symm_apply_apply]
  rintro ⟨y,hy,h⟩
  refine ⟨P.turn y,he y hy,?_⟩
  change entry y (src s j) = _ at h
  change entry (P.switch y) (dst s j) = _
  rw [P.at_dst,h]

end Holant.Cartan.Network
