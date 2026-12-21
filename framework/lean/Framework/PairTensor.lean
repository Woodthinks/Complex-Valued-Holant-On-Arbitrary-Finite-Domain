import Framework.MixedPairs
import Framework.BinarySlide

/-! A localized binary tensor is the rectangular contraction XᵀBY. Its support therefore obeys the two-sided propagation rule. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Framework.Reached
open Matrix Sliding PortSpan Incidence Structure
variable {D : Type} [Fintype D] [DecidableEq D]

theorem transformed (g : Tensor D 2) (U : Fin 2 → Matrix D D ℂ) :
    table (localize g U)=(U 0)ᵀ*table g*U 1 := by
  have k : localize g U=act (act g 0 (U 0)) 1 (U 1) := by
    unfold act
    rw [composite]
    congr 1
    funext j
    fin_cases j <;> simp [atSite]
  have l : table (act g 0 (U 0))=(U 0)ᵀ*table g := by
    ext i j
    exact (two g (U 0) i j).1
  rw [k,← l]
  ext i j
  exact (two _ _ i j).2

omit [Fintype D] [DecidableEq D] in
theorem nonzero {g : Tensor D 2} (h : g≠0) : table g≠0 := by
  intro z
  apply h
  funext x
  have e : x=![x 0,x 1] := by funext i;fin_cases i <;> rfl
  rw [e]
  exact congrArg (fun B => B (x 0) (x 1)) z

def charge : Tag → ℤ
  | .radial => -1
  | .free => 1
  | _ => 0

def Viable {k : ℕ} (t : Fin k → Tag) :=
  0 ≤ ∑ i, charge (t i) ∧
  ((∑ i, charge (t i))=0 → (3 ≤ k ∨ ∃ i, t i=.main) → ∀ i, t i=.main)

theorem valid_pair (x y : Tag)
    (u : (x=.radial → y=.free) ∧ (x=.main → y≠.dark))
    (v : (y=.radial → x=.free) ∧ (y=.main → x≠.dark)) :
    0 ≤ charge x+charge y ∧
    (charge x+charge y=0 → (x=.main ∨ y=.main) → x=.main ∧ y=.main) := by
  cases x <;> cases y <;> simp_all [charge]

end Holant.Framework.Reached
