import Holant.BinarySquare

/-! One input or two disjoint copies of it give an arity bound
for the first non-pairing output, even with odd input arities. -/
set_option autoImplicit false
noncomputable section

namespace Holant.BinaryFactors
open Structure

variable {D : Type} [Fintype D] [DecidableEq D] (F : Alphabet D)

def evenSize (k : ℕ) := if Even k then k else k + k

theorem witness_from_label (i : Fin F.count) (h : ¬Factored (F.entry i)) :
    ∃ b, LeastWitness F b ∧ b ≤ evenSize (F.arity i) := by
  have hn : F.entry i ≠ 0 := by
    intro e
    exact h (e.symm ▸ factored_zero)
  unfold evenSize
  split
  · rename_i he
    exact least_le_input F i he hn (mt factored_of_pairing h)
  · exact least_le_product F (fun _ : Bool => i) (squareOrder (F.arity i))
      ⟨F.arity i,rfl⟩ (square (F.entry i)) (fun _ => rfl)
      (square_nonzero hn) (mt factored_of_square h)

theorem labels_of_P (hp : InColumn F .P) (i : Fin F.count) : Factored (F.entry i) := by
  by_contra bad
  obtain ⟨b,hb,_⟩ := witness_from_label F i bad
  exact hp b hb.1

end Holant.BinaryFactors
