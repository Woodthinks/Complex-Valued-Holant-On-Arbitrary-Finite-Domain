import Holant.QuadraticMixed

/-!
# Typed quadratic factors

Each local weight pulls back through a homomorphism from the product of
wire groups. Quadratic summation computes the contraction. In the same
coordinates the doubled contraction detects its support, since the dual
cannot vanish by itself.
-/

set_option autoImplicit false

namespace Holant.Quadratic

namespace Mixed

open Resolution

attribute [local instance] portFinite

variable {v n d b : ℕ} {r : Fin v → ℕ} (p : Wiring r n)
  {D L : Fin n → Type} {K : Type} [Field K]
  [∀ e, AddCommGroup (D e)]

local instance portGroup (a : Fin v) (j : Fin (r a)) : AddCommGroup (Port p D a j) :=
  inferInstanceAs (AddCommGroup (D (p ⟨a,j⟩).1))

def linear (a : Fin v) : (∀ e, D e) →+ State p D a :=
  AddMonoidHom.mk' (fun x => read p x a) (fun _ _ => rfl)

def factors (w : ∀ a, Weight (State p D a) K b) : List (Weight (∀ e, D e) K b) :=
  (List.finRange v).map fun a => (w a).pull (linear p a)

variable [∀ e, Fintype (D e)] (ket dual : ∀ a, State p D a → K)

section Detection

variable [∀ e, Fintype (L e)] [∀ e, DecidableEq (D e)]
  (P : ∀ e, Resolution (D e) (L e) K)

omit [∀ e, DecidableEq (D e)] in
theorem dual_live (hD : ∀ e, (Fintype.card (D e) : K) ≠ 0)
    (hc : ∀ a, ∃ y, Chart (ket a) y) (hp : ∀ a, Paired (ket a) (dual a))
    (h : eval p ket ≠ 0) : eval p dual ≠ 0 := by
  have hn : (Fintype.card (∀ e, D e) : K) ≠ 0 := by
    rw [Fintype.card_pi,Nat.cast_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hD i
  exact paired_product_live (A := State p D) (linear p (D := D)) ket dual hn hc hp h

theorem detects (hD : ∀ e, (Fintype.card (D e) : K) ≠ 0) (hs : ∀ e, (P e).scale ≠ 0)
    (hc : ∀ a, ∃ y, Chart (ket a) y) (hp : ∀ a, Paired (ket a) (dual a)) :
    (∑ s, ∏ a, observable p ket dual P s a) ≠ 0 ↔ eval p ket ≠ 0 := by
  rw [line_sum]
  have hn : (∏ e, (P e).scale) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun e _ => hs e)
  exact ⟨fun h => (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h).1).2,
    fun h => mul_ne_zero (mul_ne_zero (dual_live p ket dual hD hc hp h) h) hn⟩

end Detection

variable [DecidableEq K] (letters : ∀ e, List (D e)) (full : ∀ e z, z ∈ letters e)
  (hd : ∀ e, Fintype.card (D e) ≤ d)

def evaluate (w : ∀ a, Weight (State p D a) K b) : K :=
  Product.evaluate letters full hd (factors p w)

theorem evaluate_correct (w : ∀ a, Weight (State p D a) K b)
    (h : ∀ a x, (w a).val x = ket a x) : evaluate p letters full hd w = eval p ket := by
  rw [evaluate,Product.evaluate_correct,eval]
  apply Finset.sum_congr rfl
  intro x _
  rw [Weight.product,factors,List.map_map,← List.prod_toFinset _ (List.nodup_finRange v),
    List.toFinset_finRange,term]
  exact Finset.prod_congr rfl (fun a _ => h _ _)

variable (views : ∀ a, List (State p D a)) (cover : ∀ a z, z ∈ views a)
  (hb : ∀ a, Fintype.card (State p D a) ≤ b)
  (hc : ∀ a, ∃ y, Chart (ket a) y)

def value : K :=
  evaluate p letters full hd (fun a => Chart.compile (ket a) (views a) (cover a) (hc a) (hb a))

theorem value_correct : value p ket letters full hd views cover hb hc = eval p ket :=
  evaluate_correct p ket letters full hd _ (fun a =>
    Chart.compile_correct (ket a) (views a) (cover a) (hc a) (hb a))

end Mixed

end Holant.Quadratic

