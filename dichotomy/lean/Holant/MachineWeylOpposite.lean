import Holant.MachineWeylTest

/-!
# One coordinate table for both ends of an edge

The dual frame is the transpose of the inverse. On the matrix
positions the opposite line register exchanges row and column.
A character factor appears when transposing a translated line,
and cancels out of the projector equation.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic
variable {D I G B k : Type} [Field k]
  [AddCommGroup G] [AddCommGroup B] [DecidableEq G]

def opposite (Q : I → Matrix (D × D) (D × D) k) (i : I) :=
  (Q i).submatrix Prod.swap Prod.swap

theorem reverse_line (P : Characters G B k) (a : G) (b : B) :
    (P.action (-a) b)ᵀ = P.val b a • P.action a b := by
  ext i j
  change (if j = i + -a then P.val b i else 0) =
    P.val b a * (if i = j+a then P.val b j else 0)
  simp only [← sub_eq_add_neg,eq_sub_iff_add_eq,(show j+a = i ↔ i = j+a from eq_comm)]
  split
  next e => rw [e,P.add,mul_comm]
  exact (mul_zero _).symm

variable [Fintype D] {Q : I → Matrix (D × D) (D × D) k}

theorem reversed (i : I) (M : Matrix D D k) (h : Q i *ᵥ flat M = flat M) :
    opposite Q i *ᵥ flat Mᵀ = flat Mᵀ := by
  funext z
  refine Eq.trans ?_ (congrFun h z.swap)
  exact Fintype.sum_equiv (Equiv.prodComm D D) _ _ (fun _ => rfl)

theorem rescale {P : Matrix (D × D) (D × D) k} {M : Matrix D D k} {c : k} (hc : c ≠ 0)
    (h : P *ᵥ flat (c • M) = flat (c • M)) :
    P *ᵥ flat M = flat M := by
  change P *ᵥ (c • flat M) = c • flat M at h
  rw [Matrix.mulVec_smul] at h
  exact smul_right_injective _ hc h

variable [Fintype G] [DecidableEq D]
  {P : Characters G B k} {U : Matrix D G k} {V : Matrix G D k}

theorem Coordinates.opposite (h : Coordinates Q U V P) :
    Coordinates (Weyl.opposite Q) Vᵀ Uᵀ P := by
  constructor
  · rw [← Matrix.transpose_mul,h.forward,Matrix.transpose_one]
  · rw [← Matrix.transpose_mul,h.inverse,Matrix.transpose_one]
  intro a b
  obtain ⟨i,hi⟩ := h.line (-a) b
  have z := reversed i _ hi
  rw [Matrix.transpose_mul,Matrix.transpose_mul,reverse_line,Matrix.smul_mul,
    Matrix.mul_smul,← Matrix.mul_assoc] at z
  exact ⟨i,rescale (P.nz b a) z⟩

end Holant.Oracle.Chart.Weyl
