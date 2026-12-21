import Framework.Torsion
import Holant.BinaryRows
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Projective finiteness

The action on matrix entries replaces scalar classes by actual matrices
over the same field. Thus the uniform torsion bound can be applied without
adjoining any roots to normalize determinants.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Framework.Projective
open Matrix Structure
open scoped Kronecker

variable {D : Type} [Fintype D] [DecidableEq D]

def action : Matrix D D ℂ →* Matrix (D × D) (D × D) ℂ where
  toFun A := A ⊗ₖ (A⁻¹)ᵀ
  map_one' := by simp
  map_mul' A B := by
    rw [Matrix.mul_inv_rev, Matrix.transpose_mul, Matrix.mul_kronecker_mul]

theorem action_scalar (c : ℂ) (hc : c ≠ 0) :
    action (c • (1 : Matrix D D ℂ)) = 1 := by
  have e : (c • (1 : Matrix D D ℂ))⁻¹ = c⁻¹ • (1 : Matrix D D ℂ) := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  change (c • (1 : Matrix D D ℂ)) ⊗ₖ _ = 1
  rw [e, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_kronecker,
    Matrix.kronecker_smul, Matrix.one_kronecker_one, smul_smul, mul_inv_cancel₀ hc, one_smul]

theorem action_scale (A : Matrix D D ℂ) {c : ℂ} (hc : c ≠ 0) :
    action (c • A) = action A := by
  have e := map_mul action (c • 1) A
  rwa [Matrix.smul_mul, one_mul, action_scalar _ hc, one_mul] at e

theorem action_defined (K : Type*) [Field K] [Algebra K ℂ] {A : Matrix D D ℂ}
    (h : Torsion.Defined K A) (ha : IsUnit A) :
    Torsion.Defined K (action A) := by
  obtain ⟨B, rfl⟩ := h
  let f := algebraMap K ℂ
  have u : IsUnit B.det := by
    have ne : f B.det ≠ 0 := by
      rw [RingHom.map_det]
      exact (Matrix.isUnit_iff_isUnit_det _ |>.mp ha).ne_zero
    exact isUnit_iff_ne_zero.mpr fun hz => ne (hz ▸ map_zero f)
  have inv : (B.map f)⁻¹ = (B⁻¹).map f := by
    apply Matrix.inv_eq_right_inv
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv B u]
    exact Matrix.map_one _ (map_zero f) (map_one f)
  refine ⟨B ⊗ₖ (B⁻¹)ᵀ, ?_⟩
  change (B ⊗ₖ (B⁻¹)ᵀ).map f = B.map f ⊗ₖ ((B.map f)⁻¹)ᵀ
  rw [inv]
  ext ⟨i,k⟩ ⟨j,l⟩
  exact map_mul f (B i j) (B⁻¹ l k)

variable [Nonempty D]

theorem action_eq_one_iff (A : Matrix D D ℂ) :
    action A = 1 ↔ ∃ c : ℂ, c ≠ 0 ∧ A = c • (1 : Matrix D D ℂ) := by
  constructor
  · intro h
    obtain ⟨i⟩ := ‹Nonempty D›
    let t := A⁻¹ i i
    have eq (j k : D) : t * A j k = (1 : Matrix D D ℂ) j k := by
      rw [mul_comm]
      have e := congrArg (fun B : Matrix (D × D) (D × D) ℂ => B (j,i) (k,i)) h
      change A j k * t = (1 : Matrix (D × D) (D × D) ℂ) (j,i) (k,i) at e
      simpa [Matrix.one_apply] using e
    have ne : t ≠ 0 := by
      intro hz
      simpa [hz] using eq i i
    refine ⟨t⁻¹, inv_ne_zero ne, ?_⟩
    ext j k
    rw [Matrix.smul_apply, smul_eq_mul, ← eq, inv_mul_cancel_left₀ ne]
  · rintro ⟨c, hc, rfl⟩
    exact action_scalar c hc

theorem action_eq_iff {A B : Matrix D D ℂ} (ha : IsUnit A) :
    action A = action B ↔ scalarOrbit A = scalarOrbit B := by
  rw [scalarOrbit_eq_iff]
  constructor
  · intro e
    have id : action (A⁻¹ * B) = 1 := by
      rw [map_mul, ← e, ← map_mul, Matrix.nonsing_inv_mul A
        ((Matrix.isUnit_iff_isUnit_det _).mp ha), map_one]
    obtain ⟨c, hc, eq⟩ := (action_eq_one_iff _).mp id
    refine ⟨c, hc, ?_⟩
    have eq' := congrArg (A * ·) eq
    rw [← mul_assoc, Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det _).mp ha),
      one_mul, Matrix.mul_smul, mul_one] at eq'
    exact eq'.symm
  · rintro ⟨c, hc, rfl⟩
    exact (action_scale A hc).symm

def FiniteOrder (A : Matrix D D ℂ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ c : ℂ, c ≠ 0 ∧ A^k = c • (1 : Matrix D D ℂ)

theorem finiteOrder_iff (A : Matrix D D ℂ) :
    FiniteOrder A ↔ Torsion.Period (action A) := by
  simp only [FiniteOrder, Torsion.Period, ← map_pow, action_eq_one_iff]


private theorem finite_image_transfer {X Y Z : Type*} (S : Set X) (f : X → Y) (g : X → Z)
    (eq : ∀ a ∈ S, ∀ b ∈ S, f a = f b → g a = g b)
    (fin : (f '' S).Finite) : (g '' S).Finite := by
  classical
  let T := f '' S
  have pre (t : T) : ∃ a ∈ S, f a = t.val := t.property
  choose rep hr he using pre
  let _ : Finite T := fin.to_subtype
  apply (Set.finite_range (fun t : T => g (rep t))).subset
  rintro _ ⟨x, hx, rfl⟩
  let t : T := ⟨f x, x, hx, rfl⟩
  exact ⟨t, eq _ (hr t) _ hx (he t)⟩

theorem finite_classes_iff_action (S : Set (Matrix D D ℂ)) (u : ∀ X ∈ S, IsUnit X) :
    (scalarOrbit '' S).Finite ↔ (action '' S).Finite :=
  ⟨finite_image_transfer S _ _ (fun _ h _ _ => (action_eq_iff (u _ h)).mpr),
    finite_image_transfer S _ _ (fun _ h _ _ => (action_eq_iff (u _ h)).mp)⟩

theorem order_of_finite (S : Submonoid (Matrix D D ℂ)) (u : ∀ X ∈ S, IsUnit X)
    (fin : (scalarOrbit '' (S : Set (Matrix D D ℂ))).Finite)
    {A : Matrix D D ℂ} (ha : A ∈ S) : FiniteOrder A := by
  have ft := (finite_classes_iff_action _ u).mp fin
  let _ : Finite (action '' (S : Set (Matrix D D ℂ))) := ft.to_subtype
  let f : ℕ → action '' (S : Set (Matrix D D ℂ)) :=
    fun n => ⟨(action A)^n, A^n, S.pow_mem ha n, map_pow action A n⟩
  obtain ⟨a, b, ne, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  rw [finiteOrder_iff]
  have aux (i j : ℕ) (lt : i < j) (eq : f i = f j) : Torsion.Period (action A) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le lt.le
    have hw : action A ^ i = action A ^ (i+k) := congrArg Subtype.val eq
    rw [pow_add] at hw
    refine ⟨k, by omega, ?_⟩
    apply (IsUnit.pow i ((u A ha).map action)).mul_right_inj.mp
    rw [_root_.mul_one, ← hw]
  exact (lt_or_gt_of_ne ne).elim (fun h => aux a b h he) (fun h => aux b a h he.symm)

variable (K : Type*) [Field K] [CharZero K] [Algebra K ℂ] [FiniteDimensional ℚ K]

theorem finite_iff (S : Submonoid (Matrix D D ℂ)) (u : ∀ X ∈ S, IsUnit X)
    (coeff : ∀ A ∈ S, Torsion.Defined K A) :
    (scalarOrbit '' (S : Set (Matrix D D ℂ))).Finite ↔ ∀ A ∈ S, FiniteOrder A := by
  constructor
  · exact fun h _ ha => order_of_finite S u h ha
  · intro h
    rw [finite_classes_iff_action _ u, ← Submonoid.coe_map]
    apply Torsion.finite K
    · rintro _ ⟨A, ha, rfl⟩
      exact action_defined K (coeff _ ha) (u _ ha)
    · rintro _ ⟨A, ha, rfl⟩
      exact (finiteOrder_iff A).mp (h _ ha)

theorem uniform (S : Submonoid (Matrix D D ℂ)) (u : ∀ X ∈ S, IsUnit X)
    (coeff : ∀ A ∈ S, Torsion.Defined K A) :
    (scalarOrbit '' (S : Set (Matrix D D ℂ))).Finite ↔
    ∀ A ∈ S, ∃ c : ℂ, c ≠ 0 ∧
      A ^ Torsion.limit K (Fintype.card (D × D)) = c • (1 : Matrix D D ℂ) := by
  rw [finite_iff K S u coeff]
  constructor
  · intro h A ha
    rw [← action_eq_one_iff, map_pow]
    have ht := (finiteOrder_iff A).mp (h _ ha)
    obtain ⟨M, he⟩ := action_defined K (coeff _ ha) (u _ ha)
    rw [← he] at ht ⊢
    exact Torsion.uniform_period K ht
  · exact fun h A ha => ⟨_, Nat.factorial_pos _, h A ha⟩

end Holant.Framework.Projective
