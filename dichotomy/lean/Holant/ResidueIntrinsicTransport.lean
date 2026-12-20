import Holant.ResidueIntrinsicWitness
import Holant.ResidueIntrinsicMatching

/-! Convert a nonzero coefficient on a minimal dependence into an
operator identity on the same tensor. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change.Observation
open Matrix Channel Bundle
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {s : Finset I} {j : I}
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] [∀ i,DecidableEq (D i)]
  (f : Config D → ℂ) (P : ∀ i, Op (D i))

open Oracle.Chart.Intrinsic

variable {G : s → Type} [∀ t,Fintype (G t)] [∀ t,AddCommGroup (G t)]
  (T : ∀ t : s,Projective (D t) (G t)) (M N : Op (D j))

def isolated (r : I) : Op (D r) :=
  Function.update (fun i => (1 : Op (D i))) j M r

omit [∀ (i : I), Nonempty (D i)] in
theorem tagged_cancel (cancel : M * N = 1) (out : j ∉ s) (b : Config G) :
    kron (isolated M) * kron (tagged T N b) = kron (placed T b) := by
  rw [kron_mul]
  apply congrArg kron
  funext r
  by_cases e : r = j
  · subst r
    simp only [isolated,Function.update_self,tagged_at,cancel,placed,dite_eq_right out]
  · simp only [isolated,tagged,Function.update_of_ne e,Matrix.one_mul]

omit [∀ (i : I), Nonempty (D i)] in
theorem isolated_mul (M N : Op (D j)) :
    kron (isolated M) * kron (isolated N) = kron (isolated (M * N)) := by
  rw [kron_mul]
  apply congrArg kron
  funext r
  by_cases e : r = j
  · subst r
    simp only [isolated,Function.update_self]
  · simp only [isolated,Function.update_of_ne e,Matrix.one_mul]

omit [(i : I) → Fintype (D i)] [∀ (i : I), Nonempty (D i)] in
theorem isolated_one :
    kron (isolated (1 : Op (D j))) = 1 := by
  have eq : isolated (1 : Op (D j)) = (fun i => (1 : Op (D i))) := by
    funext r
    by_cases e : r = j
    · subst r
      simp only [isolated,Function.update_self]
    · simp only [isolated,Function.update_of_ne e]
  rw [eq,kron_one]

variable {f} {h : Ready f}

theorem transport (c : h.Circuit j s) (cancel : M * N = 1)
    (testWord : ∀ b,star f ⬝ᵥ (kron (tagged T N b) *ᵥ f) ≠ 0 →
      ∃ r : ℂ,r ≠ 0 ∧ kron (tagged T N b) *ᵥ f = r • f) :
    ∃ b,Related (k := ℂ) (kron (isolated M) *ᵥ f) (kron (placed T b) *ᵥ f) := by
  have nz : N ≠ 0 := fun e => zero_ne_one (α := Op (D j)) (by rw [← cancel,e,Matrix.mul_zero])
  obtain ⟨b,live⟩ := partner T N c nz
  obtain ⟨r,hr,eq⟩ := testWord b live
  refine ⟨b,r⁻¹,inv_ne_zero hr,?_⟩
  rw [← tagged_cancel T M N cancel c.outside b,← Matrix.mulVec_mulVec,eq,
    Matrix.mulVec_smul,inv_smul_smul₀ hr]

end Holant.Pauli.Change.Observation
