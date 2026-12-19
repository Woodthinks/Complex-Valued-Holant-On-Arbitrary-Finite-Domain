import Holant.ClassicalMassAxis

/-!
# Spectral effect of the two isometries and the identity padding

Both physical marginal spectra are obtained from the original spectra
by repetition and multiplication by bounded dimensional factors.
-/

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Mass

open Conditional Change Filtration.Spectra Slot

variable {X Y A B C D : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype C] [Fintype D] [DecidableEq X] [DecidableEq Y] [DecidableEq A]
  [DecidableEq B] [DecidableEq C] [DecidableEq D] {Z K : Set ℂ}

theorem repeat_in {M : Op A} (hp : M.PosSemidef) (h : In Z M) :
    In Z (M ⊗ₖ (1 : Op B)) := by
  obtain ⟨F,w,rfl⟩ := HasFrame hp
  let R := F.diagonal w ⊗ₖ (1 : Op B)
  let V := fun i => (w i • F.unit i i) ⊗ₖ (1 : Op B)
  have hu : ∑ i, V i = R := by
    ext ⟨x,y⟩ ⟨u,v⟩
    simp only [R,V,Frame.diagonal,Matrix.kronecker_apply,Matrix.sum_apply,Finset.sum_mul]
  have hv (i : A) : R * V i = w i • V i := by
    unfold R V
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_smul,F.diagonal_mul]
    ext ⟨x,y⟩ ⟨u,v⟩
    simp only [Matrix.kronecker_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]
  intro z hz hn
  obtain ⟨i,rfl⟩ := spectrum_sum R V w hu hv hz hn
  exact h _ (Filtration.ReplayOp.frame_spectrum F _ i) hn

omit [Fintype B] [Fintype D] [DecidableEq A] [DecidableEq B] in
theorem padded_right (T : Op (A × B)) :
    right (padded C D T) = (Fintype.card C : ℂ) • (right T ⊗ₖ (1 : Op D)) := by
  ext ⟨a,c⟩ ⟨b,e⟩
  simp only [right,Matrix.of_apply,Fintype.sum_prod_type,padded_apply,Matrix.one_apply_eq,
    one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Matrix.smul_apply,Matrix.kronecker_apply,
    smul_eq_mul,← Finset.mul_sum,← Finset.sum_mul]

theorem both_in {T : Op (A × C)} {U : Matrix X (A × B) ℂ} {R : Op (X × Y)}
    (g : Presentation U T R) (hu : Uᴴ * U = 1) (hp : T.PosSemidef)
    (hl : In Z (left T)) (hr : In Z (right T))
    (hc : g.c * (Fintype.card g.D : ℂ) ∈ K) (hd : g.c * (Fintype.card B : ℂ) ∈ K) :
    In (Set.image2 (· * ·) K (insert 0 Z)) (left R) ∧
      In (Set.image2 (· * ·) K (insert 0 Z)) (right R) := by
  rw [g.result,left_smul,right_smul,left_expand U g.iso,Inside.right_expand hu,
    padded_left,padded_right,expand_scalar,expand_scalar,smul_smul,smul_smul]
  have hl' := (left_pos hp).kronecker (Matrix.PosSemidef.one : (1 : Op B).PosSemidef)
  have hr' := (right_pos hp).kronecker (Matrix.PosSemidef.one : (1 : Op g.D).PosSemidef)
  exact ⟨((embedding hu hl').mpr (repeat_in (left_pos hp) hl)).scaled (expand_pos _ hl') hc,
    ((embedding g.iso hr').mpr (repeat_in (right_pos hp) hr)).scaled (expand_pos _ hr') hd⟩

end Mass

end Holant.Pauli

