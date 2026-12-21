import Framework.MatrixList
import Framework.Hidden
import Framework.ProductPass
import Framework.PathFour

/-! Place arbitrary binary generators in the first slot. In the second slot put the two single-label languages with only scalar binary outputs. -/
set_option autoImplicit false
set_option maxHeartbeats 945000
noncomputable section
namespace Holant.Framework.Paths.Menu
open Structure

variable {D : Type} [DecidableEq D] (G : Menu D) (L : Type) [DecidableEq L]

def degree : Fin (G.n+1) → ℕ := Fin.cases 4 (fun _ => 2)

def equal (x : Fin 2 → D) : ℂ := if x 0=x 1 then 1 else 0

def pair (x : Fin 4 → D) : ℂ := if x 0=x 1 ∧ x 2=x 3 then 1 else 0

def xdata : (i : Fin (G.n+1)) → (Fin (G.degree i) → D) → ℂ :=
  Fin.cases pair (fun j x => G.M j (x (0:Fin 2)) (x (1:Fin 2)))

def ydata (b : Bool) : (i : Fin (G.n+1)) → (Fin (G.degree i) → L) → ℂ :=
  Fin.cases ((Signs.exampleAt L b).entry (0:Fin 1)) (fun _ => equal)

theorem xalg (i) (x : Fin (G.degree i) → D) : IsAlgebraic ℚ (G.xdata i x) := by
  cases i using Fin.cases with
  | zero =>
    change IsAlgebraic ℚ (pair x)
    unfold pair
    split
    · exact isAlgebraic_one
    exact isAlgebraic_zero
  | succ i => exact G.algebraic i (x (0:Fin 2)) (x (1:Fin 2))

omit [DecidableEq D] in
theorem yalg (b : Bool) (i) (x : Fin (G.degree i) → L) :
    IsAlgebraic ℚ (G.ydata L b i x) := by
  cases i using Fin.cases with
  | zero => exact (Signs.exampleAt L b).algebraic (0:Fin 1) x
  | succ i =>
    change IsAlgebraic ℚ (equal x)
    unfold equal
    split
    · exact isAlgebraic_one
    exact isAlgebraic_zero

def extension (b : Bool) : Alphabet (D × L) where
  count := G.n+1
  arity := G.degree
  entry := Twin.labels G.xdata (G.ydata L b)
  algebraic i x := (G.xalg i (Prod.fst ∘ x)).mul (G.yalg L b i (Prod.snd ∘ x))

variable {L}
def X (b : Bool) : (i : (G.extension L b).Label) → (Fin ((G.extension L b).degree i) → D) → ℂ
  | none => equal
  | some i => G.xdata i

def Y (b : Bool) : (i : (G.extension L b).Label) → (Fin ((G.extension L b).degree i) → L) → ℂ
  | none => equal
  | some i => G.ydata L b i

theorem data (b : Bool) : (G.extension L b).table=Twin.labels (G.X b) (G.Y b) := by
  funext i x
  rcases i with _|i
  · change Fin 2 → D × L at x
    change (if x 0=x 1 then (1:ℂ) else 0)=
      (if (x 0).1=(x 1).1 then 1 else 0)*(if (x 0).2=(x 1).2 then 1 else 0)
    simp only [Prod.ext_iff]
    split_ifs <;> simp_all
  rfl

theorem signs (b : Bool) (i) : Signs.Fixed (G.Y (L := L) b i) := by
  rcases i with _|i
  · exact Signs.equality
  change Fin (G.n+1) at i
  cases i using Fin.cases
  · exact Signs.fixed L b (0:Fin 1)
  exact Signs.equality

theorem flat [AddGroup L] (i) : Translate.Flat (G.Y (L := L) false i) := by
  rcases i with _|i
  · exact Translate.wire_flat
  change Fin (G.n+1) at i
  cases i using Fin.cases
  · exact Signs.flat L (0:Fin 1)
  exact Translate.wire_flat

end Holant.Framework.Paths.Menu
