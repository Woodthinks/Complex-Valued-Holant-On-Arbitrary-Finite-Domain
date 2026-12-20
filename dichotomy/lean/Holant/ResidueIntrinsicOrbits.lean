import Holant.ResidueIntrinsicMatching

/-! The matching property follows from the product expectation test
and separation of the three proper subproducts. The dual is used for
the proof of uniqueness only. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Intrinsic
open Matrix Quadratic
open scoped Classical

variable {I J L k Y : Type} [Field k] [Fintype Y] [DecidableEq Y]
  {x y : Y → k}
  {P : I → Matrix Y Y k} {Q Q' : J → Matrix Y Y k} {R R' : L → Matrix Y Y k}


def readback (y : Y → k) (T : Matrix Y Y k) : (Y → k) →ₗ[k] k where
  toFun z := y ⬝ᵥ (T *ᵥ z)
  map_add' z w := by rw [Matrix.mulVec_add,dotProduct_add]
  map_smul' c z := by rw [Matrix.mulVec_smul,dotProduct_smul]; rfl

def Separated (x : Y → k) (A : I → Matrix Y Y k) (B : J → Matrix Y Y k) : Prop :=
  ∀ i j i' j', Related (k := k) ((A i * B j) *ᵥ x) ((A i' * B j') *ᵥ x) → i = i' ∧ j = j'

theorem matched_component {A B C : Matrix Y Y k}
    (bc : B * C = 1) (eigen : Follows x y (C * A))
    (nz : readback y C (A *ᵥ x) ≠ 0) :
    Related (k := k) (A *ᵥ x) (B *ᵥ x) := by
  change y ⬝ᵥ (C *ᵥ (A *ᵥ x)) ≠ 0 at nz
  rw [Matrix.mulVec_mulVec] at nz
  refine ⟨_,nz,?_⟩
  have eq := congrArg (fun z => B *ᵥ z) (eigen nz)
  simpa only [Matrix.mulVec_mulVec,← Matrix.mul_assoc,bc,Matrix.one_mul,Matrix.mulVec_smul] using eq

theorem separated_coordinate (h : Separated x Q' P) (left : ∀ j,Q' j * Q j = 1)
    (i i' : I) (j j' : J) (l : L)
    (a : Related (k := k) (P i *ᵥ x) ((Q j * R l) *ᵥ x))
    (b : Related (k := k) (P i' *ᵥ x) ((Q j' * R l) *ᵥ x)) : j = j' := by
  obtain ⟨c,hc,a⟩ := a
  obtain ⟨e,he,b⟩ := b
  refine (h j i j' i' ⟨c/e,div_ne_zero hc he,?_⟩).1
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,a,b,Matrix.mulVec_smul,
    Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,left,left,Matrix.one_mul,smul_smul,div_mul_cancel₀ _ he]

theorem of_separation
    (norm : y ⬝ᵥ x = 1)
    (invQ : ∀ j,Q' j * Q j = 1) (invR : ∀ l,R' l * R l = 1)
    (comm : ∀ j l,Q j * R l = R l * Q j)
    (first : Separated x Q' P) (second : Separated x R' P) (both : Separated x Q R)
    (cross : ∀ i j l,Follows x y ((R' l * Q' j) * P i))
    (inner : ∀ j l j' l',Follows x y ((R' l * Q' j) * (Q j' * R l'))) :
    Matching (fun i => P i *ᵥ x) (fun j l => (Q j * R l) *ᵥ x)
      (fun j l => readback y (R' l * Q' j)) := by
  have inv (j : J) (l : L) : (R' l * Q' j) * (Q j * R l) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (Q' j),invQ,Matrix.one_mul,invR]
  have back j l := mul_eq_one_comm.mp (inv j l)
  refine ⟨?_,fun i j l => matched_component (back j l) (cross i j l),
    separated_coordinate first invQ,?_⟩
  · intro j l j' l'
    by_cases eq : j = j' ∧ l = l'
    · rw [ite_eq_left eq]
      obtain ⟨rfl,rfl⟩ := eq
      change y ⬝ᵥ ((R' l * Q' j) *ᵥ ((Q j * R l) *ᵥ x)) = 1
      rw [Matrix.mulVec_mulVec,inv,Matrix.one_mulVec,norm]
    rw [ite_eq_right eq]
    by_contra nz
    have h := both j' l' j l (matched_component (back j l) (inner j l j' l') nz)
    exact eq ⟨h.1.symm,h.2.symm⟩
  · intro i i' j l l' a b
    rw [comm] at a b
    exact separated_coordinate second invR i i' l l' j a b

end Holant.Oracle.Chart.Intrinsic
