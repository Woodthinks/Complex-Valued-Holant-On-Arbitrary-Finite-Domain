import Holant.ClassicalPresentCover

/-!
# The normalized embedding of a matrix position

An operator on the selected position acts identically on its
spectator. Dividing by the square root of the spectator dimension
gives an isometric injection of the corresponding matrix wires.
-/

set_option autoImplicit false
set_option maxHeartbeats 1050000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Hilbert

variable {X Y A B C D : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {U : Matrix X (A × B) ℂ} {V : Matrix Y (C × D) ℂ}

def factor (B : Type) [Fintype B] : ℂ := (Real.sqrt (Fintype.card B) : ℂ)⁻¹

def raw (U : Matrix X (A × B) ℂ) : Matrix (X × X) (A × A) ℂ :=
  LinearMap.toMatrix' ((pack.toLinearMap.comp (Slot.action U)).comp pack.symm.toLinearMap)

def lift (U : Matrix X (A × B) ℂ) := factor B • raw U

omit [DecidableEq B] in
theorem real : star (factor B) = factor B := by
  simp [factor]

omit [DecidableEq B] in
theorem pos [Nonempty B] : 0 < factor B :=
  inv_pos.mpr (Complex.zero_lt_real.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)))

omit [DecidableEq B] in
theorem unit [Nonempty B] : factor B * factor B * (Fintype.card B : ℂ) = 1 := by
  have hn : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [factor,← mul_inv,← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (by positivity),
    Complex.ofReal_natCast,inv_mul_cancel₀ hn]

omit [Fintype X] in
theorem applied (U : Matrix X (A × B) ℂ) (M : Op A) :
    raw U *ᵥ pack M = pack (Slot.action U M) := by
  rw [raw,LinearMap.toMatrix'_mulVec]
  simp

omit [Fintype X] in
theorem column (U : Matrix X (A × B) ℂ) (p : A × A) :
    (raw U).col p = pack (Slot.action U (Splitting.unit p)) := by
  have he : pack (Splitting.unit p) = Pi.single p 1 := by
    ext ⟨x,y⟩
    change Matrix.single p.1 p.2 (1 : ℂ) x y = _
    obtain ⟨a,b⟩ := p
    simp [Matrix.single_apply,Pi.single_apply,ite_and,eq_comm]
  rw [← applied,he,Matrix.mulVec_single_one]

theorem preserves (hu : Uᴴ * U = 1) (M : Op A) :
    trace (Slot.action U M) = trace M * Fintype.card B := by
  rw [action_apply,expand_trace hu,Matrix.trace_kronecker,Matrix.trace_one]

theorem gram (hu : Uᴴ * U = 1) : (raw U)ᴴ * raw U = (Fintype.card B : ℂ) • 1 := by
  ext p q
  change star ((raw U).col p) ⬝ᵥ (raw U).col q = _
  rw [column,column,pack_trace,action_star,action_mul hu,preserves hu,← pack_trace]
  have he (s : A × A) : pack (Splitting.unit s) = Pi.single s 1 := by
    ext ⟨x,y⟩
    change Matrix.single s.1 s.2 (1 : ℂ) x y = _
    obtain ⟨a,b⟩ := s
    simp [Matrix.single_apply,Pi.single_apply,ite_and,eq_comm]
  rw [he,he,dotProduct_single]
  by_cases h : p = q <;> simp [h,Ne.symm]

theorem iso [Nonempty B] (hu : Uᴴ * U = 1) : (lift U)ᴴ * lift U = 1 := by
  rw [lift,Matrix.conjTranspose_smul,real,Matrix.smul_mul,Matrix.mul_smul,gram hu,smul_smul,
    smul_smul,unit,one_smul]

theorem pair_iso [Nonempty B] [Nonempty D] (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    (lift U ⊗ₖ lift V)ᴴ * (lift U ⊗ₖ lift V) = 1 := by
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,iso hu,iso hv,
    Matrix.one_kronecker_one]

end Slot.Hilbert

end Holant.Pauli

