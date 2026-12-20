import Holant.ResidueBookedMachine
import Holant.ScalarBookedData

/-! All cardinality bounds for the terminal calculation use the original arity and route thresholds. -/
set_option quotPrecheck false
set_option autoImplicit false
set_option maxHeartbeats 4800000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Oracle.Book UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F}
  {K Ω : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  {p : X → ℕ}
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
variable [∀ x,CharP (Ω x) (p x)]

include model in
theorem actual_arity (x : X) (v : (S x).W) :
    Fintype.card ((S x).I v) ≤ b :=
  (model x).model.scan.arity v

include model in
theorem actual_square (x : X) : d ^ 2 < p x := by
  have positive : 0 < d := Fintype.card_pos
  exact lt_of_le_of_lt (Nat.pow_le_pow_right positive (show 2 ≤ 10 by decide))
    (EvaluationModel.route_large (model := model) (p x) x)

include model in
theorem actual_large (x : X) : d < p x := by
  have size : d ≤ d ^ 2 := by
    simpa using Nat.pow_le_pow_right (Fintype.card_pos (α := D)) (show 1 ≤ 2 by decide)
  exact size.trans_lt (actual_square (model := model) (p := p) x)

omit [DecidableEq D] in
theorem actual_width :
    d ≤ d ^ 10 ∧ max 1 (d * d ^ 2) ≤ d ^ 10 ∧
      d * d * (Fintype.card (D × D))^4 ≤ d ^ 10 := by
  have positive : 0 < d := Fintype.card_pos
  refine ⟨?_,max_le (Nat.pow_pos positive) ?_,?_⟩
  · simpa using Nat.pow_le_pow_right positive (show 1 ≤ 10 by decide)
  · simpa only [pow_succ,Nat.mul_comm] using
      Nat.pow_le_pow_right positive (show 3 ≤ 10 by decide)
  · rw [Fintype.card_prod,← pow_two,← pow_mul,← pow_add]

end Holant.Oracle.Modular.TerminalProjectors
