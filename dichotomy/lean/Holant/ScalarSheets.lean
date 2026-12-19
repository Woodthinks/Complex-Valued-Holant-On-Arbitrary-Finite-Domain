import Holant.ScalarLists
import Mathlib.Data.Fintype.BigOperators

/-! Reading integer multiplicities as sheets. Equal label counts
give a bijection of the two fibres on each edge. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.PhaseFlow
open Finset
open scoped Classical
variable {X Y A : Type} [Fintype X] [Fintype Y] [AddCommGroup A]

variable {B R : Type} [Fintype B] [AddCommMonoid R]

def Reads (n : X → ℕ) (f : B → X) : Prop :=
  ∀ x, Fintype.card {b // f b = x} = n x

theorem read_list (n : X → ℕ) {d : ℕ} (h : ∑ x, n x = d) :
    ∃ f : Fin d → X, Reads n f := by
  let e : Fin d ≃ (Σ x, Fin (n x)) := Fintype.equivOfCardEq (by
    simp [Fintype.card_sigma,h])
  refine ⟨fun b => (e b).1,?_⟩
  intro x
  rw [Fintype.card_subtype,← Nat.cast_id (#{b | (e b).1 = x}),
    ← sum_boole]
  have eq := Equiv.sum_comp e (fun c => if c.1 = x then 1 else (0 : ℕ))
  rw [eq,Fintype.sum_sigma]
  rw [sum_eq_single_of_mem x (mem_univ _)]
  · simp
  intro y _ hne
  simp [hne]

omit [Fintype X] in
theorem match_sheets (f g : B → X)
    (h : ∀ x, Fintype.card {b // f b = x} = Fintype.card {b // g b = x}) :
    ∃ σ : Equiv.Perm B, ∀ b, g (σ b) = f b := by
  let a (x : X) := Fintype.equivOfCardEq (h x)
  refine ⟨(Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight a).trans (Equiv.sigmaFiberEquiv g)),fun b => ?_⟩
  exact (a (f b) ⟨b,rfl⟩).property

theorem Reads.sum {n : X → ℕ} {f : B → X} (h : Reads n f) (y : X → R) :
    ∑ b, y (f b) = ∑ x, n x • y x := by
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv f) (fun b => y (f b)),Fintype.sum_sigma]
  refine sum_congr rfl fun x _ => ?_
  change (∑ b : {b // f b = x}, y (f b.val)) = _
  calc
    _ = ∑ _b : {b // f b = x}, y x := sum_congr rfl fun b _ => congrArg y b.property
    _ = _ := by rw [sum_const,card_univ,h x]

omit [Fintype Y] in
theorem Reads.count {n : X → ℕ} {f : B → X} (h : Reads n f) (g : X → Y) (j : Y) :
    Fintype.card {b // g (f b) = j} = ∑ x, if g x = j then n x else 0 := by
  have e := h.sum (fun x => if g x = j then (1:ℕ) else 0)
  simp only [sum_boole,Nat.cast_id,nsmul_eq_mul,mul_ite,mul_one,mul_zero] at e
  rw [Fintype.card_subtype]
  exact e

end Holant.PhaseFlow
