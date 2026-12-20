import Holant.Structure
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases

/-! Ordinary one-wire transfers from two-port diagrams. The false port
is the row index and the true port is the column index. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Structure
open Matrix

variable {D : Type} {F : Alphabet D}

private def wireOrder : (Σ _ : Unit, Fin 2) ≃ Bool where
  toFun a := decide (a.2 = 1)
  invFun c := ⟨(), if c then 1 else 0⟩
  left_inv := by rintro ⟨⟨⟩, i⟩; fin_cases i <;> rfl
  right_inv := by intro c; cases c <;> rfl

private def bare (F : Alphabet D) : Wiring F.degree Unit Empty Bool where
  label _ := none
  pin := wireOrder.trans (Equiv.emptySum (Empty × Bool) Bool).symm

/-- Exchange the two external positions, leaving all internal edges untouched. -/
def reversePorts (G : Diagram F Bool) : Diagram F Bool where
  vertices := G.vertices
  edges := G.edges
  graph := {
    label := G.graph.label
    pin := G.graph.pin.trans (Equiv.sumCongr (Equiv.refl _)
      ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩)
  }

variable [Fintype D] [DecidableEq D]

def bend (G : Diagram F Bool) : Matrix D D ℂ :=
  Matrix.of fun i j => G.eval fun c => if c then j else i

/-- The actual matrices, with the original scalar of each diagram. -/
def ordinary (F : Alphabet D) : Set (Matrix D D ℂ) :=
  Set.range (bend (F := F))

def invertibleOrdinary (F : Alphabet D) : Set (Matrix D D ℂ) :=
  {M | M ∈ ordinary F ∧ M.det ≠ 0}

theorem mem_invertibleOrdinary_iff {M : Matrix D D ℂ} :
    M ∈ invertibleOrdinary F ↔ M ∈ ordinary F ∧ IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rfl

theorem one_mem_ordinary (F : Alphabet D) : (1 : Matrix D D ℂ) ∈ ordinary F := by
  refine ⟨Diagram.ofWiring (bare F), ?_⟩
  ext i j
  rw [bend, Matrix.of_apply, Diagram.eval_ofWiring, Wiring.eval, Fintype.sum_unique,
    Wiring.term, Fintype.prod_unique, Matrix.one_apply]
  rfl

theorem one_mem_invertibleOrdinary (F : Alphabet D) :
    (1 : Matrix D D ℂ) ∈ invertibleOrdinary F :=
  ⟨one_mem_ordinary F, by rw [Matrix.det_one]; exact one_ne_zero⟩

theorem bend_reversePorts (G : Diagram F Bool) :
    bend (reversePorts G) = (bend G)ᵀ := by
  ext i j
  simp only [bend, Matrix.of_apply, Matrix.transpose_apply, Diagram.eval, Wiring.eval, Wiring.term]
  refine Finset.sum_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => ?_
  apply congrArg (F.table (G.graph.label v))
  funext t
  dsimp only [reversePorts, Wiring.port, Equiv.trans_apply, Equiv.sumCongr_apply]
  rcases G.graph.pin ⟨v,t⟩ with _ | (_ | _) <;> rfl

theorem ordinary_transpose {M : Matrix D D ℂ} (h : M ∈ ordinary F) :
    Mᵀ ∈ ordinary F := by
  obtain ⟨G, rfl⟩ := h
  exact ⟨reversePorts G, bend_reversePorts G⟩

theorem invertibleOrdinary_transpose {M : Matrix D D ℂ} (h : M ∈ invertibleOrdinary F) :
    Mᵀ ∈ invertibleOrdinary F :=
  ⟨ordinary_transpose h.1, by rw [Matrix.det_transpose]; exact h.2⟩

end Holant.Structure
