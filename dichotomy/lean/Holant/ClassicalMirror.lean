import Holant.ClassicalStable

/-!
# Transporting maximal registers along dual edges

Partial transposition on the physical edge reverses products and
preserves orthogonal resolutions. Its inverse transports every further
refinement back to the starting incidence, preserving maximality.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Conditional

variable {C D X Y I : Type}

def mirror (e : X ≃ Y) (K : Op X) : Op Y := Kᵀ.submatrix e.symm e.symm

theorem mirror_back (e : X ≃ Y) (K : Op X) : mirror e.symm (mirror e K) = K := by
  ext x y
  simp [mirror]

theorem double_dual (P : Placement C D X) : P.dual.dual = P := by
  unfold Placement.dual
  congr 1
  funext c i
  simp [Placement.exit]

theorem dual_order {Q : Placement C D Y} {P : Placement C D X} {e : X ≃ Y}
    (h : Placement.Order P Q e) : Placement.Order P.dual Q.dual e := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p,fun x y => ?_⟩
  have hx {T : Type} (V : Placement C D T) (a b : State V.bundle D) :
      V.dual.view a b = V.view b a := congrArg V.basis (V.exit_flip a b)
  exact (hx Q (Bundle.pull p x) (Bundle.pull p y)).trans
    ((hp y x).trans (congrArg e (hx P x y).symm))

variable [Fintype I] {E : I → Op X} {K : Op X} {e : X ≃ Y}

theorem mirror_sum (e : X ≃ Y) (E : I → Op X) :
    ∑ i, mirror e (E i) = mirror e (∑ i, E i) := by
  ext x y
  simp only [mirror,Matrix.sum_apply,Matrix.transpose_apply,Matrix.submatrix_apply]

theorem mirror_control (e : X ≃ Y) (E : I → Op X) :
    Register.control (fun i => mirror e (E i)) (fun i => mirror e (E i)) =
    (Register.control E E)ᵀ.submatrix (e.symm.prodCongr e.symm) (e.symm.prodCongr e.symm) := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [Register.control,Matrix.sum_apply,Matrix.kronecker_apply,mirror,Matrix.transpose_apply,
    Matrix.submatrix_apply,Equiv.prodCongr_apply,Prod.map_apply]

variable [Fintype X] [Fintype Y]

omit [Fintype I] in
theorem Sectors.turn (h : Sectors E) (e : X ≃ Y) :
    Sectors (fun i => mirror e (E i)) where
  adj i := by
    unfold mirror
    rw [Matrix.conjTranspose_submatrix]
    exact congrArg (fun M : Op X => M.submatrix e.symm e.symm) (h.dual.adj i)
  idem i := by
    unfold mirror
    rw [Matrix.submatrix_mul_equiv,← Matrix.transpose_mul,h.idem]
  orth i j hij := by
    unfold mirror
    rw [Matrix.submatrix_mul_equiv,← Matrix.transpose_mul,h.orth _ _ hij.symm,
      Matrix.transpose_zero,Matrix.submatrix_zero]
    rfl
  live i he := h.live i (by rw [← mirror_back e (E i),he]; rfl)

variable [Fintype C] [DecidableEq C] [Fintype D] {G : Bundle C} {S : Set (Gate G D)}
  {Q : Placement C D Y} {P : Placement C D X}

theorem Panel.turn (h : Panel S P K E) (he : Placement.Order P.dual Q e) :
    Panel S Q (mirror e K) (fun i => mirror e (E i)) where
  sectors := h.sectors.turn e
  total := by rw [mirror_sum,h.total]
  gate := by
    have hg := allows_dual h.gate
    rw [Physical.dual_pair] at hg
    rw [mirror_control]
    exact (he.inverse.parallel he.inverse).move hg

theorem Finest.turn (h : Finest S P K E) (he : Placement.Order P.dual Q e) :
    Finest S Q (mirror e K) (fun i => mirror e (E i)) := by
  refine ⟨h.1.turn he,?_⟩
  intro J _ F hf
  have hs := dual_order he.inverse
  rw [double_dual] at hs
  have ht := hf.turn hs
  rw [mirror_back] at ht
  exact h.2 ht

end Conditional

end Holant.Pauli

