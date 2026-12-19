import Holant.ScalarBlock
import Holant.ScalarPhases

/-! A local controlled table yields a palette of vertex and incidence
phase corrections. The factors have valuation zero separately. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open ClassicalSum
open Matrix Finset Channel Conditional Gauge Corners Mixing Interpolation Change Assembly
attribute [local instance] tupleSort Family.tupleEq
open Cook.Directed
open scoped MatrixOrder ComplexOrder Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (W : N.Selection) (r : N.Toral) [DecidableEq D]

open PhaseFlow
variable {E X : Type} [Fintype E] [Nonempty E] [Fintype X] {s : E → Σ v,I v}
    {Ω B : Type} [Fintype Ω] [Nonempty Ω] [Fintype B] [Nonempty B]
    {a : ∀ e, X → W.J (s e)} {n : Option X → X → ℕ}
    (F : (PhaseFlow.Local.double a).Cover (PhaseFlow.Local.together n) B Ω)
    {k : Type} [Field k] {v : Descent.Place k} {d : ℕ}

theorem local_character (H : Physical S) (h : PhaseFlow.Local.Samples a d n)
    (ha : ∀ e,Function.Surjective (a e)) (f : X → PhaseFlow.Unit v)
    {m : ℕ} (hm : 0 < m) {K : Set ℂ}
    (κ : Option X → B → ℂ) (hκ : ∀ t b, κ t b ∈ K) (hn : ∀ t b, κ t b ≠ 0)
    {Y : Tuple W.J (fun z : Ω × E => s z.2) → ℂ}
    (hY : (W.catalog.family H).has (fun z : Ω × E => s z.2) Y)
    (hc : ∀ t b,Y (F.labels t b) =
      (F.cost (PhaseFlow.Local.signed f) t b).read ^ m * κ t b)
    {i j R : ℕ} (hi : Fintype.card B ≤ i) (hj : Fintype.card Ω * (m*R) ≤ j)
    (hR : Scalar.cost (Fintype.card (Tuple W.J (fun z : Ω × E => s z.2))) ^
      Fintype.card (Ω × E) ≤ R) :
    PhaseFlow.Local.Listed (Palette.residual (Palette.products (Inv.inv '' K) R) i j) a f := by
  let b := Classical.choice ‹Nonempty B›
  let _ : Nonempty (Tuple W.J (fun z : Ω × E => s z.2)) := ⟨F.labels none b⟩
  have live (t b) : Y (F.labels t b) ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (pow_ne_zero _ (PhaseFlow.Unit.nonzero _)) (hn t b)
  have hf : Scalar.Full Y := by
    rintro ⟨q,e⟩ j
    obtain ⟨t,o,ho⟩ := F.full (fun t => (h.schedule t).1) ha q e j
    exact ⟨F.labels t o,ho,live t o⟩
  obtain ⟨r,hr,hb,u,_,_,he⟩ := W.catalog.product H hY hf
  exact PhaseFlow.Local.from_probe F h f hm hr u κ (fun t b => Y (F.labels t b)) hκ hn hc
    (fun t b => he _ (live t b)) hi
    ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_left m (hb.trans hR))).trans hj) (hb.trans hR)

end Holant.Pauli.Sites.Selection
