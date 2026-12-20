import Holant.ResidueIntrinsicSystem

/-! Full proper cuts separate products of word orbits. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Intrinsic
open Matrix Quadratic
open scoped Classical

variable {I k : Type} [Field k] [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  {J : I → Type} [∀ i,Fintype (J i)]
  {s : Finset I} {j : I}

variable {free : I → Prop} {L : Letters D J k free}
  {x y : (∀ i,D i) → k} (T : TraceLaws L x y)

namespace TraceLaws

include T in
theorem trace_at (A : Matrix (∀ i,D i) (∀ i,D i) k) (R : Matrix (∀ i,D i) (∀ i,D i) k)
    (inv : R * A = 1) (B : Matrix (∀ i,D i) (∀ i,D i) k)
    (e : Related (k := k) (B *ᵥ x) (A *ᵥ x)) :
    y ⬝ᵥ ((R * B) *ᵥ x) ≠ 0 := by
  obtain ⟨c,nz,h⟩ := e
  rw [← Matrix.mulVec_mulVec,h,Matrix.mulVec_smul,Matrix.mulVec_mulVec,inv,
    Matrix.one_mulVec,dotProduct_smul,T.mass,smul_eq_mul,mul_one]
  exact nz

theorem rigid_at (full : T.Rigid s) {A R B : ∀ i,EndAt D k i}
    (vr : L.Valid R) (vb : L.Valid B) (inv : ∀ i,R i * A i = 1)
    (away : ∀ i,i ∉ s → R i * B i = 1)
    (e : Related (k := k) (Weyl.kron B *ᵥ x) (Weyl.kron A *ᵥ x)) :
    ∀ i,Scalar (R i * B i) := by
  have inverse : Weyl.kron R * Weyl.kron A = 1 := by
    rw [Weyl.kron_mul,show (fun i => R i * A i) = (fun i => (1 : EndAt D k i)) from funext inv,
      Weyl.kron_one]
  have read := T.trace_at _ _ inverse _ e
  rw [Weyl.kron_mul] at read
  exact full _ (L.valid_mul vr vb) away read

theorem letter_orthogonal (full : T.Rigid {j}) (hj : free j) (a b : J j) :
    readback y (letter j (L.V j a)) (act x j (L.U j b)) =
      if a = b then 1 else 0 := by
  change y ⬝ᵥ (Weyl.kron (single j (L.V j a)) *ᵥ
    (Weyl.kron (single j (L.U j b)) *ᵥ x)) = _
  rw [Matrix.mulVec_mulVec,Weyl.kron_mul]
  let A := fun i => single j (L.V j a) i * single j (L.U j b) i
  have away : ∀ i,i ∉ ({j} : Finset I) → A i = 1 := by
    intro i off
    have ne : i ≠ j := by simpa using off
    simp only [A,single_else _ ne,Matrix.one_mul]
  by_cases e : a = b
  · subst b
    have one : A = fun i => (1 : EndAt D k i) := by
      funext i
      by_cases h : i = j
      · subst i; simp only [A,single_here,L.inverse]
      exact away i (by simpa using h)
    rw [ite_eq_left rfl]
    change y ⬝ᵥ (Weyl.kron A *ᵥ x) = 1
    rw [one,Weyl.kron_one,Matrix.one_mulVec,T.mass]
  rw [ite_eq_right e]
  by_contra nz
  have z := full A (L.valid_mul (L.inverse_valid hj a) (L.atom_valid hj b)) away nz j
  simp only [A,single_here] at z
  exact e (L.distinct j hj a b z)

end TraceLaws

end Holant.Oracle.Chart.Intrinsic
