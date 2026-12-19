import Holant.ClassicalFiniteRead
import Holant.ClassicalFinitePauli

/-!
# Orthogonal periodic bases in the chosen frames

Conjugation by the selected frame and determinant normalization preserve
orthogonality. A single factorial exponent works for every slot.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace Projective

open Matrix Channel Gauge FiniteForm
open scoped Classical

variable {X G : Type} [Fintype X] [DecidableEq X] [Fintype G] [AddCommGroup G]
    (T : Projective X G) (V : Rot X) (c : G → ℂ)

def operator (i : G) : Op X := V.val * (c i • T.U i) * V.valᴴ

variable {T V c} {M : Menu}

theorem Located.unit (h : T.Located M V c) (i : G) :
    (c i • T.U i)ᴴ * (c i • T.U i) = 1 := by
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,T.unit,smul_smul,
    (h i).2.1,one_smul]

theorem Located.orthogonal (h : T.Located M V c) :
    Orthogonal (T.operator V c) := by
  have u : V.valᴴ * V.val = 1 := Matrix.mem_unitaryGroup_iff'.mp V.property
  intro i j
  simp only [operator,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]
  rw [← Matrix.mul_assoc V.valᴴ V.val,u,one_mul,
    ← Matrix.mul_assoc (c i • T.U i)ᴴ,← Matrix.mul_assoc,Matrix.trace_mul_cycle,u,one_mul]
  split
  next e => rw [e,h.unit,Matrix.trace_one]
  next e =>
    rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.trace_smul,Matrix.trace_smul,T.orthogonal e,smul_zero,smul_zero]

theorem Located.exponent [Nonempty X] (h : T.Located M V c) (i : G)
    {d : ℕ} (hd : Fintype.card X ≤ d) :
    (T.operator V c i) ^ (d^2 * d).factorial = 1 := by
  have u : V.valᴴ * V.val = 1 := Matrix.mem_unitaryGroup_iff'.mp V.property
  have v : V.val * V.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp V.property
  have w (n : ℕ) : (T.operator V c i)^n = V.val * (c i • T.U i)^n * V.valᴴ := by
    induction n with
    | zero => rw [pow_zero,pow_zero,mul_one,v]
    | succ n ih =>
      rw [pow_succ,ih,pow_succ,operator]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc V.valᴴ V.val,u,one_mul]
  let A : Rot X := ⟨c i • T.U i, Matrix.mem_unitaryGroup_iff'.mpr (h.unit i)⟩
  have g : A ∈ T.system.lifts :=
    ⟨(h i).2.2.1,_,Set.mem_insert_of_mem _ ⟨i,rfl⟩,_,rfl⟩
  have hg : Fintype.card G ≤ d^2 := T.cardinality.le.trans (Nat.pow_le_pow_left hd _)
  have p : 0 < Fintype.card G * Fintype.card X := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  obtain ⟨n,hn⟩ := Nat.dvd_factorial p (Nat.mul_le_mul hg hd)
  have e : (c i • T.U i) ^ (Fintype.card G * Fintype.card X) = 1 := T.system.power g
  rw [w,hn,pow_mul,e,one_pow,mul_one,v]

end Projective

end Holant.Pauli

