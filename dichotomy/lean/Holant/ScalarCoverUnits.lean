import Holant.ScalarSeparatedUnits

/-! A nonzero contraction of a separated cover is a unit once the
registered factors have their quadratic coordinate charts and the
actual normalized walks have uniformly bounded projective order. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.ClassicalSum.Cycle.Walk
open Pauli.FiniteForm Matrix Finset
open scoped Classical

variable {k : Type} [Field k] (ν : Descent.Place k)

theorem unit_product {d e : ℕ} (he : 0 < e) (hu : ν.Avoids (cycleTraceMenu d he).values)
    (l : List (Walk ℂ))
    (hperiod : ∀ W ∈ l, 0 < W.dim ∧ W.dim ≤ d ∧
      let T := (List.ofFn W.matrices).prod
      T.det = 1 ∧ ∃ c : ℂ, T^e = c • (1 : Matrix (Fin W.dim) (Fin W.dim) ℂ))
    (hl : product l ≠ 0) :
    ν.A.valuation (product l) = 1 ∧ ν.A.valuation (star (product l)) = 1 := by
  have hlocal (w : Walk ℂ) (hw : w ∈ l) :
      ν.A.valuation w.contraction = 1 ∧ ν.A.valuation (star w.contraction) = 1 := by
    obtain ⟨hpos,hd,hdet,hpow⟩ := hperiod w hw
    let : Nonempty (Fin w.dim) := ⟨⟨0,hpos⟩⟩
    have hn := (product_live l).mp hl w hw
    have hdim : Fintype.card (Fin w.dim) ≤ d := by simpa only [Fintype.card_fin] using hd
    rw [← w.value_correct]
    exact ⟨hu _ (trace_mem_cycle_menu he hdim hdet hpow) hn,
      hu _ (trace_star_mem_cycle_menu he hdim hdet hpow) (star_ne_zero.mpr hn)⟩
  rw [product_correct]
  induction l with
  | nil => simp
  | cons w l ih =>
    have hw := hlocal w List.mem_cons_self
    have hl' : product l ≠ 0 := (product_live l).mpr fun x hx =>
      (product_live _).mp hl x (List.mem_cons_of_mem _ hx)
    obtain ⟨hu₀,hu₁⟩ := ih (fun x hx => hperiod x (List.mem_cons_of_mem _ hx)) hl'
      (fun x hx => hlocal x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.prod_cons,star_mul',map_mul,hw.1,hw.2,hu₀,hu₁,one_mul,and_self]

end Holant.ClassicalSum.Cycle.Walk

namespace Holant.ClassicalSum.Block
open Quadratic Matrix Finset
open scoped Classical

variable {k G I : Type} [Field k] [AddCommGroup G] [Fintype G] [Fintype I]
  {A : I → Type} [∀ i, AddCommGroup (A i)]
  (ν : Descent.Place k) {d e : ℕ} (he : 0 < e)

theorem separated_cover_unit
    (exclusion : ν.Avoids (Pauli.FiniteForm.cycleTraceMenu d he).values)
    (p : ∀ i, G →+ A i) (v : ∀ i, A i → ℂ)
    (hG : (Fintype.card G : k) ≠ 0)
    (hc : ∀ i, ∃ a, Chart (v i) a)
    (hu : ∀ i a, v i a ≠ 0 → ν.A.valuation (v i a) = 1 ∧ ν.A.valuation (star (v i a)) = 1)
    (l : List (Cycle.Walk ℂ))
    (hperiod : ∀ W ∈ l, 0 < W.dim ∧ W.dim ≤ d ∧
      let T := (List.ofFn W.matrices).prod
      T.det = 1 ∧ ∃ c : ℂ, T^e = c • (1 : Matrix (Fin W.dim) (Fin W.dim) ℂ))
    {a : ℂ} (h : a = (∑ y, ∏ i, v i (p i y)) * Cycle.Walk.product l) (ha : a ≠ 0) :
    ν.A.valuation a = 1 ∧ ν.A.valuation (star a) = 1 := by
  have ha' := h ▸ ha
  obtain ⟨h₀,h₁⟩ := product_chart_units p v ν hG hc hu (left_ne_zero_of_mul ha')
  obtain ⟨h₂,h₃⟩ := Cycle.Walk.unit_product ν he exclusion l hperiod (right_ne_zero_of_mul ha')
  simp only [h,star_mul',map_mul,h₀,h₁,h₂,h₃,one_mul,and_self]

end Holant.ClassicalSum.Block
