import Holant.ClassicalBlocksValue
import Holant.ClassicalRouteCycleTrace
import Holant.QuadraticRegisteredUnits

/-! A separated complex block is a valuation unit wherever its nonzero
registered contraction and determinant-one cycle traces are units. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Holant.ClassicalSum.Block

open Matrix Quadratic.Mixed Holant.ClassicalSum.Cycle
open Holant.Pauli.FiniteForm
open scoped Classical
attribute [local instance] portFinite

variable {L k : Type} [Field k] {d b : ℕ}
  (B : Block L ℂ d b) (ν : Descent.Place k)

theorem contraction_units {e : ℕ} (he : 0 < e)
    (hν : ν.Avoids (cycleTraceMenu d he).values)
    (hD : ∀ i, (Fintype.card (B.registered.D i) : k) ≠ 0)
    (hbase : ν.A.valuation B.reference = 1 ∧ ν.A.valuation (star B.reference) = 1)
    (hket : ∀ a x, B.registered.ket a x ≠ 0 →
      ν.A.valuation (B.registered.ket a x) = 1 ∧
        ν.A.valuation (star (B.registered.ket a x)) = 1)
    (hperiod : ∀ W ∈ B.cycles, 0 < W.dim ∧ W.dim ≤ d ∧
      let M := (List.ofFn W.matrices).prod
      M.det = 1 ∧ ∃ c : ℂ, M ^ e = c • (1 : Matrix (Fin W.dim) (Fin W.dim) ℂ))
    (h : contraction (some B) ≠ 0) :
    ν.A.valuation (contraction (some B)) = 1 ∧
      ν.A.valuation (star (contraction (some B))) = 1 := by
  change B.reference * B.registered.contraction * (B.cycles.map Walk.contraction).prod ≠ 0 at h
  have hreg := right_ne_zero_of_mul (left_ne_zero_of_mul h)
  have hu : ν.A.valuation B.registered.contraction = 1 ∧
      ν.A.valuation (star B.registered.contraction) = 1 :=
    eval_units B.registered.p B.registered.ket ν hD B.registered.chart hket hreg
  have hcycles : ∀ W ∈ B.cycles, W.contraction ≠ 0 := by
    have hprod := right_ne_zero_of_mul h
    rw [← Walk.product_correct] at hprod
    exact fun W hW => W.value_correct ▸ (Walk.product_live B.cycles).mp hprod W hW
  have htrace (W : Walk ℂ) (hW : W ∈ B.cycles) :
      ν.A.valuation W.contraction = 1 ∧ ν.A.valuation (star W.contraction) = 1 := by
    obtain ⟨hpos,hwidth,hdet,hpow⟩ := hperiod W hW
    let : Nonempty (Fin W.dim) := ⟨⟨0,hpos⟩⟩
    have hw : Fintype.card (Fin W.dim) ≤ d := by simpa using hwidth
    have hval : W.value ≠ 0 := W.value_correct.symm ▸ hcycles W hW
    rw [← W.value_correct]
    exact ⟨hν _ (trace_mem_cycle_menu he hw hdet hpow) hval,
      hν _ (trace_star_mem_cycle_menu he hw hdet hpow) (star_ne_zero.mpr hval)⟩
  have hprod : ∀ (l : List (Walk ℂ)), (∀ W ∈ l, W ∈ B.cycles) →
      ν.A.valuation (l.map Walk.contraction).prod = 1 ∧
        ν.A.valuation (star (l.map Walk.contraction).prod) = 1 := by
    intro l
    induction l with
    | nil => simp
    | cons W l ih =>
      intro hsub
      have h₁ := htrace W (hsub W List.mem_cons_self)
      have h₂ := ih fun U hU => hsub U (List.mem_cons_of_mem _ hU)
      simp only [List.map_cons,List.prod_cons,star_mul',map_mul,h₁.1,h₁.2,h₂.1,h₂.2,one_mul,
        and_self]
  obtain ⟨h₁,h₂⟩ := hprod B.cycles (fun _ h => h)
  change ν.A.valuation (B.reference * B.registered.contraction * (B.cycles.map Walk.contraction).prod) = 1 ∧
    ν.A.valuation (star (B.reference * B.registered.contraction * (B.cycles.map Walk.contraction).prod)) = 1
  simp only [star_mul',map_mul,hbase.1,hbase.2,hu.1,hu.2,h₁,h₂,one_mul,and_self]

end Holant.ClassicalSum.Block
