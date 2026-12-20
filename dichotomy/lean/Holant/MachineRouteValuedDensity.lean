import Holant.MachineRouteBondLine
import Holant.MachineTerminalJointSpecialize
import Holant.MachineTerminalRankTransport

/-! Transfer a physical non-bond product density through the same
place used by the numerical terminal primal. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Transfer
open Matrix Chart Chart.Transfer Chart.JointFrame Holant.Descent ClassicalSum.Cycle.Transition
open scoped Classical Kronecker

variable {D C Ω : Type} [Fintype D] [DecidableEq D] [Fintype C] [Field Ω]
  {ν : Place Ω} {p : ℕ} [CharP Ω p]
  {F : Matrix (D × D) C ℂ} {G : Matrix C (D × D) ℂ}
  {P Q : Matrix D D ℂ} {f : Matrix (D × D) C Ω} {g : Matrix C (D × D) Ω}
  {A B : Matrix D D Ω} {c : ℂ} {s : Ω}

omit [Fintype D] [DecidableEq D] in
theorem valued_product_density
    (hf : Along ν F f) (hg : Along ν G g) (hp : Along ν P A) (hq : Along ν Q B)
    (scalar : Scalar ν c s) (eq : F * G = c • (P ⊗ₖ Qᵀ)) :
    f * g = s • (A ⊗ₖ Bᵀ) := by
  have pair := Along.stack hp hq
  have lhs := hf.mul hg
  have rhs := pair.smul scalar
  change Along ν (c • (P ⊗ₖ Qᵀ)) (s • (A ⊗ₖ Bᵀ)) at rhs
  exact Images.same_value (eq ▸ lhs) rhs

/-- A nontrivial physical endpoint remains rank greater than one,
so the specialized primal cannot be a one-line matrix. -/
theorem not_oneLine_of_valued_product
    (hf : Along ν F f) (hg : Along ν G g) (hp : Along ν P A) (hq : Along ν Q B)
    (scalar : Scalar ν c s) (sLive : s ≠ 0)
    (eq : F * G = c • (P ⊗ₖ Qᵀ))
    (idempotent : P * P = P) (dimension : 1 < P.rank)
    (large : Fintype.card D < p) (support : Support B) : ¬OneLine f := by
  have rank : 1 < A.rank := by rw [hp.rank_eq idempotent large]; exact dimension
  exact product_not_line sLive support rank (valued_product_density hf hg hp hq scalar eq)

theorem support_of_valued_idempotent (hq : Along ν Q B)
    (idem : Q * Q = Q) (positive : 0 < Q.rank) (large : Fintype.card D < p) : Support B := by
  have square : B * B = B := Images.same_value (idem ▸ hq.mul hq) hq
  have rank : 0 < B.rank := by rw [hq.rank_eq idem large]; exact positive
  have bound : B.rank < p := (Matrix.rank_le_card_width B).trans_lt large
  refine ⟨square,?_⟩
  rw [idempotent_trace B square]
  intro z
  have div : p ∣ B.rank := (CharP.cast_eq_zero_iff Ω p B.rank).mp z
  exact bound.not_ge (Nat.le_of_dvd rank div)

theorem not_oneLine_of_physical_product
    (hf : Along ν F f) (hg : Along ν G g) (hp : Along ν P A) (hq : Along ν Q B)
    (scalar : Scalar ν c s) (sLive : s ≠ 0)
    (eq : F * G = c • (P ⊗ₖ Qᵀ))
    (idemP : P * P = P) (idemQ : Q * Q = Q)
    (dimension : 1 < P.rank) (positive : 0 < Q.rank) (large : Fintype.card D < p) :
    ¬OneLine f :=
  not_oneLine_of_valued_product hf hg hp hq scalar sLive eq idemP dimension large
    (support_of_valued_idempotent hq idemQ positive large)

end Holant.Oracle.Transfer
