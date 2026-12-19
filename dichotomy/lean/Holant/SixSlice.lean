import Holant.SixExtract

/-! The Kraus columns have an explicit left inverse. A single
Schmidt coordinate per label suffices. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Blocks
open Matrix Finset Six
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] (M : Blocks X Y)


theorem inhabited_index {I : Type} [Fintype I] (u : Amplitudes I) : Nonempty I := by
  by_contra! h
  simpa using u.norm

def slice : Matrix (X × Y) M.BC ℂ := Matrix.of fun x i => M.kraus i x.1 x.2

theorem slice_gram : M.slice * M.sliceᴴ = M.rho := rfl

def point (i : Fin M.n) : M.A i := Classical.choice (inhabited_index (M.eta i))

def rate (i : Fin M.n) (b : M.B i) (c : M.C i) (a : M.A i) :=
  M.p.coeff i * (M.beta i).coeff b * (M.theta i).coeff c * (M.eta i).coeff a

theorem rate_ne (i : Fin M.n) (b : M.B i) (c : M.C i) (a : M.A i) :
    M.rate i b c a ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (M.p.coeff_ne_zero i)
    ((M.beta i).coeff_ne_zero b)) ((M.theta i).coeff_ne_zero c))
      ((M.eta i).coeff_ne_zero a)

def sample : Matrix M.BC (X × Y) ℂ :=
  Matrix.of fun i p => (M.rate i.1 i.2.1 i.2.2 (M.point i.1))⁻¹ *
    star (M.L.vec ⟨i.1,M.point i.1,i.2.1⟩ p.1) * star (M.R.vec ⟨i.1,M.point i.1,i.2.2⟩ p.2)

theorem sample_entry (i j : Fin M.n) (b : M.B i) (c : M.C i) (e : M.B j) (f : M.C j) :
    (M.sample * M.slice) ⟨i,b,c⟩ ⟨j,e,f⟩ =
      ∑ a : M.A j, (M.rate i b c (M.point i))⁻¹ * M.rate j e f a *
        (star (M.L.vec ⟨i,M.point i,b⟩) ⬝ᵥ M.L.vec ⟨j,a,e⟩) *
        (star (M.R.vec ⟨i,M.point i,c⟩) ⬝ᵥ M.R.vec ⟨j,a,f⟩) := by
  simp only [Matrix.mul_apply,sample,slice,kraus,Matrix.of_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp only [dotProduct,Pi.star_apply,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul,rate]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem sample_slice : M.sample * M.slice = 1 := by
  ext ⟨i,b,c⟩ ⟨j,e,f⟩
  rw [sample_entry,Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp [Frame.orth,ite_and,mul_ite]
    split_ifs <;> simp_all [M.rate_ne]
  have he {A : Fin M.n → Type} (u : A i) (v : A j) :
      (⟨i,u⟩ : Sigma A) ≠ ⟨j,v⟩ := fun k => h (congrArg Sigma.fst k)
  simp [Frame.orth,he]

end Holant.Channel.Blocks
