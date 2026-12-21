import Framework.TwinLanguage
import Framework.UniformDiagrams

/-! Synchronized powers of an alphabet with the free equality label. Every number of copies, including zero, uses the same underlying wiring. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Copies
open Interpolation

variable {D B I V E : Type} {r : I → ℕ} (n : ℕ)

def swap (B D : Type) (n : ℕ) : (B → Fin n → D) ≃ (Fin n → B → D) where
  toFun x i b := x b i
  invFun y b i := y i b
  left_inv _ := rfl
  right_inv _ := rfl

def product (f : (i : I) → (Fin (r i) → D) → ℂ) (i : I)
    (x : Fin (r i) → Fin n → D) := ∏ j, f i (fun a => x a j)

theorem synchronized [Fintype D] [Fintype V] [Fintype E] [DecidableEq E]
    (G : Wiring r V E B) (f : (i : I) → (Fin (r i) → D) → ℂ) (x : B → Fin n → D) :
    G.eval (product n f) x=power n (G.eval f) (swap B D n x) := by
  unfold power Wiring.eval
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (swap E D n)
  intro a
  unfold Wiring.term product
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro v _
  apply congrArg
  funext i
  unfold Wiring.port
  cases G.pin ⟨v,i⟩ <;> rfl

variable (F : Alphabet D)

def alphabet : Alphabet (Fin n → D) where
  count := F.count
  arity := F.arity
  entry := product n F.entry
  algebraic i x := (IsIntegral.prod _ (fun j _ =>
    (F.algebraic i (fun k => x k j)).isIntegral)).isAlgebraic

theorem degree : F.degree=(alphabet n F).degree := by funext i;cases i <;> rfl

def copy (G : Diagram F B) : Diagram (alphabet n F) B :=
  ⟨G.vertices,G.edges,Twin.regrade (degree n F) G.graph⟩

theorem onto : Function.Surjective (copy n F (B := B)) := by
  intro G
  refine ⟨⟨G.vertices,G.edges,(Twin.regrade (degree n F)).symm G.graph⟩,?_⟩
  exact congrArg (Diagram.mk G.vertices G.edges)
    ((Twin.regrade (degree n F)).apply_symm_apply G.graph)

variable [DecidableEq D]

theorem label : (alphabet n F).table=Twin.relabel (degree n F) (product n F.table) := by
  funext i x
  cases i
  · change Fin 2 → Fin n → D at x
    change (if x 0=x 1 then (1:ℂ) else 0)=
      ∏ i, (if x 0 i=x 1 i then (1:ℂ) else 0)
    by_cases h : x 0=x 1
    · simp [h]
    obtain ⟨i,k⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h,Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right k)]
  rfl

variable [Fintype D]

theorem evaluate (G : Diagram F B) (x : B → Fin n → D) :
    (copy n F G).eval x=power n G.eval (swap B D n x) := by
  unfold Diagram.eval
  rw [label]
  change ((Twin.regrade (degree n F)) G.graph).eval _ x=_
  exact (congrFun (Twin.regrade_eval (degree n F) G.graph (product n F.table)) x).trans
    (synchronized n G.graph F.table x)

end Holant.Framework.Copies
