import Holant.ClassicalOpposite

/-!
# Independent coordinate maps on an arbitrary array

The matrix for a product of incidence maps is defined on its original
dependent index set. Selecting independent coordinates by a finite set
requires no choice of enumeration.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Change

open Bundle

variable {I : Type} [Fintype I] [DecidableEq I] {X Y Z : I → Type}

def kron (U : ∀ i, Matrix (X i) (Y i) ℂ) : Matrix (Config X) (Config Y) ℂ :=
  Matrix.of fun a b => ∏ i, U i (a i) (b i)

omit [DecidableEq I] in
theorem kron_star (U : ∀ i, Matrix (X i) (Y i) ℂ) :
    (kron U)ᴴ = kron (fun i => (U i)ᴴ) := by
  ext x y
  simp only [Matrix.conjTranspose_apply,kron,Matrix.of_apply,star_prod]

theorem kron_mul [∀ i, Fintype (Y i)]
    (U : ∀ i, Matrix (X i) (Y i) ℂ) (V : ∀ i, Matrix (Y i) (Z i) ℂ) :
    kron U * kron V = kron (fun i => U i * V i) := by
  ext x y
  simp only [kron,Matrix.of_apply,Matrix.mul_apply,Fintype.prod_sum,Finset.prod_mul_distrib]

omit [DecidableEq I] in
theorem kron_one [∀ i, DecidableEq (X i)] : kron (fun i => (1 : Op (X i))) = 1 := by
  ext x y
  rw [kron,Matrix.of_apply,Matrix.one_apply]
  split
  next h =>
    rw [h]
    exact Finset.prod_eq_one (fun i _ => by simp)
  next h =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Matrix.one_apply,ite_eq_right hi])

theorem kron_iso [∀ i, Fintype (X i)] [∀ i, DecidableEq (Y i)]
    (U : ∀ i, Matrix (X i) (Y i) ℂ) (hU : ∀ i, (U i)ᴴ * U i = 1) :
    (kron U)ᴴ * kron U = 1 := by
  rw [kron_star,kron_mul]
  simp only [hU,kron_one]

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] [∀ i, Nonempty (X i)]
  (P : ∀ i, Op (X i))

def select (s : Finset I) (i : I) : Op (X i) :=
  if i ∈ s then P i else 1

omit [∀ i, Nonempty (X i)] in
theorem adjoin {s : Finset I} {i : I} (hi : i ∉ s) :
    kron (select P (insert i s)) = kron (select P {i}) * kron (select P s) := by
  rw [kron_mul]
  apply congrArg kron
  funext j
  by_cases h : j = i
  · subst j
    simp [select,hi]
  simp [select,h]

omit [∀ i, Fintype (X i)] in
theorem select_one (i : I) (x y : Config X) :
    let B := view X ({i}ᶜ)
    kron (select P {i}) x y = if B.read x = B.read y then P i (x i) (y i) else 0 := by
  let B := view X ({i}ᶜ)
  dsimp only
  rw [kron,Matrix.of_apply]
  split
  next h =>
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [select]
    intro j _ hj
    have he := (B.eq x y).mp h j (by simp [hj])
    rw [select,ite_eq_right (by simpa using hj),he,Matrix.one_apply,ite_eq_left rfl]
  next h =>
    have hh : ¬ ∀ j ∈ ({i}ᶜ : Finset I), x j = y j := mt ((B.eq _ _).mpr) h
    push Not at hh
    obtain ⟨j,hj,he⟩ := hh
    have hn : j ≠ i := by simpa using hj
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [select,hn,he]

variable (f : Config X → ℂ)

theorem one_fixed (i : I)
    (hp : P i * reduced f (one X i) = reduced f (one X i)) :
    kron (select P {i}) *ᵥ f = f := by
  let A := one X i
  let B := view X ({i}ᶜ)
  let e := A.split B rfl
  have hm : P i * unfoldAt f A B rfl = unfoldAt f A B rfl :=
    Assembly.fixes_columns _ _ hp
  funext x
  let u : Config X → ℂ := fun y => kron (select P {i}) x y * f y
  change ∑ y, u y = _
  rw [← e.symm.sum_comp u,Fintype.sum_prod_type]
  have he := congrArg (fun M => M (x i) (B.read x)) hm
  change (P i * unfoldAt f A B rfl) (x i) (B.read x) = f (e.symm (e x)) at he
  rw [Matrix.mul_apply,Equiv.symm_apply_apply] at he
  rw [← he]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (B.read x)]
  · obtain ⟨ha,hb⟩ := A.read_split B rfl a (B.read x)
    change e.symm (a,B.read x) i = a at ha
    change B.read (e.symm (a,B.read x)) = _ at hb
    unfold u
    rw [select_one,show (view X ({i}ᶜ)).read (e.symm (a,B.read x)) = _ from hb,ha,
      ite_eq_left rfl]
    rfl
  · intro b _ hb
    have hh := (A.read_split B rfl a b).2
    change B.read (e.symm (a,b)) = b at hh
    unfold u
    rw [select_one,show (view X ({i}ᶜ)).read (e.symm (a,b)) = b from hh,
      ite_eq_right (Ne.symm hb),zero_mul]
  exact fun h => (h (Finset.mem_univ _)).elim

theorem fixed (hp : ∀ i, P i * reduced f (one X i) = reduced f (one X i)) :
    kron P *ᵥ f = f := by
  have he (s : Finset I) : kron (select P s) *ᵥ f = f := by
    induction s using Finset.induction_on with
    | empty =>
      have hz : select P ∅ = (fun i => (1 : Op (X i))) := by funext i; simp [select]
      rw [hz,kron_one,Matrix.one_mulVec]
    | @insert i s hi ih =>
      rw [adjoin P hi,← Matrix.mulVec_mulVec,ih,one_fixed P f i (hp i)]
  have ha : select P Finset.univ = P := by funext i; simp [select]
  exact ha ▸ he Finset.univ

theorem restore [∀ i, Fintype (Y i)]
    (U : ∀ i, Matrix (X i) (Y i) ℂ)
    (hu : ∀ i, U i * (U i)ᴴ * reduced f (one X i) = reduced f (one X i)) :
    kron U *ᵥ ((kron U)ᴴ *ᵥ f) = f := by
  rw [Matrix.mulVec_mulVec,kron_star,kron_mul]
  exact fixed _ _ hu

end Change

end Holant.Pauli

