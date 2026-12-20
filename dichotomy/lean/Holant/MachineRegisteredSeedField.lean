import Holant.MachineFibreSeedDetector

/-! Invariance of the intrinsic transport test under automorphisms fixing
the tensor. The support test and its minimality are transported together. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Seed
open Matrix
open scoped Classical

variable {I k : Type} [Fintype I] [DecidableEq I] [Field k]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  (σ : k ≃+* k) (f : (∀ i,D i) → k) (j : I) (fixed : ∀ z,σ (f z) = f z)

include fixed

omit [∀ i,DecidableEq (D i)] in
private theorem product_map (B : ∀ i,Matrix (D i) (D i) k) (z : ∀ i,D i) :
    σ ((Weyl.kron B *ᵥ f) z) = (Weyl.kron (fun i => (B i).map σ) *ᵥ f) z := by
  simp only [Matrix.mulVec,dotProduct,Weyl.kron,Matrix.of_apply,Matrix.map_apply,
    map_sum,map_mul,map_prod,fixed]

omit fixed in
private theorem nonzero_map {Y : Type} {A : Matrix Y Y k} (h : A ≠ 0) : A.map σ ≠ 0 := by
  intro zero
  apply h
  exact Matrix.ext fun x y => σ.injective (by
    rw [Matrix.zero_apply,map_zero]
    exact congrArg (fun Z : Matrix Y Y k => Z x y) zero)

theorem transported_map {s : Finset I} {A : Matrix (D j) (D j) k}
    (h : Transported f j s A) : Transported f j s (A.map σ) := by
  obtain ⟨nz,B,away,row⟩ := h
  refine ⟨?_,fun i => (B i).map σ,?_,?_⟩
  · exact nonzero_map σ nz
  · intro i hi
    change (B i).map σ = 1
    rw [away i hi]
    exact map_one (σ.toRingHom.mapMatrix (m := D i))
  · let C := fun i => (1 : Matrix (D i) (D i) k)
    have point : (fun i => (Function.update C j A i).map σ) =
        Function.update C j (A.map σ) := by
      funext i
      by_cases eq : i = j
      · subst i
        simp only [Function.update_self]
      · simp only [Function.update_of_ne eq]
        exact map_one (σ.toRingHom.mapMatrix (m := D i))
    funext z
    have image := congrArg σ (congrFun row z)
    rw [product_map σ f fixed,product_map σ f fixed,point] at image
    exact image

theorem detected_map {free : I → Prop} {A : Matrix (D j) (D j) k}
    (h : Detected f j free A) : Detected f j free (A.map σ) := by
  obtain ⟨nz,seen⟩ := h
  refine ⟨?_,?_⟩
  · exact nonzero_map σ nz
  · rcases seen with one|⟨s,small,move⟩
    · exact .inl one
    · exact .inr ⟨s,small,transported_map σ f j fixed move⟩

theorem projected_map {free : I → Prop} {P : Matrix (D j × D j) (D j × D j) k}
    (h : Projected f j free P) : Projected f j free (P.map σ) := by
  obtain ⟨A,R,seen,inverse,rfl⟩ := h
  refine ⟨A.map σ,R.map σ,detected_map σ f j fixed seen,?_,?_⟩
  · change σ.toRingHom.mapMatrix R * σ.toRingHom.mapMatrix A = 1
    rw [← map_mul,inverse,map_one]
  · ext a b
    simp only [projector,Matrix.map_apply,Matrix.of_apply,map_mul,map_inv₀,map_natCast]

end Holant.Oracle.Chart.Seed
