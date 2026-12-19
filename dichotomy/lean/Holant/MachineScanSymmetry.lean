import Holant.MachineScanLabels
import Holant.MachineCutFrobenius

/-! Equivariance of the branch scan under field endomorphisms.
The output labels need only be permuted as a set for their copy
gate to descend to the original field. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.Oracle.Chart.Images
open Matrix Channel Pauli Conditional Descent Transfer
open scoped MatrixOrder ComplexOrder Kronecker Classical

variable {A B I J K : Type} [Fintype A] [Fintype B] [Field K]
  {F : J → Matrix A B K} {P : Matrix A A K} {Q : J → Matrix A A K} {S : I → Matrix A A K}


theorem Range.map (u : K →+* K) {M : Matrix A B K} {Q : Matrix A A K}
    (h : Range M Q) : Range (M.map u) (Q.map u) := by
  obtain ⟨W,w⟩ := h.spans
  exact ⟨by rw [← Matrix.map_mul,h.acts],W.map u,by rw [← Matrix.map_mul,w]⟩

theorem Scan.permuted (h : Scan F P Q) (u : K →+* K) (σ : Equiv.Perm J)
    (l : ∀ j, (F j).map u = F (σ j)) (p : P.map u = P) (i : J) :
    (Q i).map u = Q (σ i) := by
  have r (j : J) : Range (F (σ j)) ((Q j).map u) := by
    rw [← l]
    exact (h.support j).map u
  apply h.unique (σ i)
  refine ⟨?_,(r i).acts,?_⟩
  · calc
      _ = (Q i).map u * P.map u := by rw [p]
      _ = _ := by rw [← Matrix.map_mul,h.inside]
  intro j
  obtain ⟨k,rfl⟩ := σ.surjective j
  rintro ⟨L,l₁,l₂⟩
  apply ((r k).zeros _).mpr
  rcases h.disjoint i k with e|z
  · have a := ((r i).tests L).mp l₁
    rw [e,((r k).zeros L).mp l₂] at a
    rw [e,← a,Matrix.zero_mul]
  rw [← Matrix.map_mul,z,Matrix.map_zero _ (map_zero _)]

theorem Enumerates.permutes [Fintype I] (h : Enumerates Q S) (u : K →+* K)
    (σ : Equiv.Perm J) (l : ∀ j, (Q j).map u = Q (σ j)) :
    ∃ τ : Equiv.Perm I, ∀ i, (S i).map u = S (τ i) := by
  have m (i : I) : ∃ k, (S i).map u = S k := by
    obtain ⟨j,r⟩ := h.all i
    have a := (Cut.mapped u h.cut).live i
    change (S i).map u ≠ 0 at a
    rw [r,l] at a ⊢
    exact (h.every (σ j)).resolve_left a
  choose f hf using m
  have inj : Function.Injective f := by
    intro i k e
    apply h.cut.injective
    exact Matrix.ext fun a b => u.injective (congrArg
      (fun M : Matrix A A K => M a b) ((hf i).trans ((congrArg S e).trans (hf k).symm)))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),hf⟩

theorem Enumerates.copy_fixed [Fintype I] (h : Enumerates Q S) (u : K →+* K)
    (σ : Equiv.Perm J) (l : ∀ j, (Q j).map u = Q (σ j)) :
    (Cut.copy S).map u = Cut.copy S := by
  obtain ⟨τ,r⟩ := h.permutes u σ l
  simp only [Cut.copy]
  have e : (Cut.copy S).map u = Cut.copy (fun i => (S i).map u) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [Cut.copy,Matrix.sum_apply]
  rw [show (∑ i, S i ⊗ₖ S i) = Cut.copy S from rfl,e]
  simp only [Cut.copy,r]
  exact Equiv.sum_comp τ (fun i => S i ⊗ₖ S i)

end Holant.Oracle.Chart.Images
