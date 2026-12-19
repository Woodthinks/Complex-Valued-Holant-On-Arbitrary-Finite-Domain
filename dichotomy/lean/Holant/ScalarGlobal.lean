import Holant.ScalarFlow
import Holant.ScalarBlock

/-! A single controlled table suffices for global phase factorization.
Only its values on the specified lifts and projection onto each
individual label enter the proof. -/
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
variable {E Z : Type} [Fintype E] [Nonempty E] [Fintype Z] {A : Z → Type}
    [∀ v,Fintype (A v)] {s : E → Σ v,I v} {Ω B : Type}
    [Fintype Ω] [Nonempty Ω] [Fintype B] [Nonempty B]
    {P : Network (fun e => W.J (s e)) A}
    {m : Option (Cell A) → Cell A → ℕ}
    (F : P.Cover m B Ω)

theorem global_character (H : Physical S) (χ : Display.Character)
    (hπ : ∀ e, Function.Surjective (P.label e false))
    (hm : ∀ t x, 0 < m t x)
    (hr : ∀ x, Incidence.integral (m (some x)) - Incidence.integral (m none) =
      P.matrix.relation x)
    {f : Cell A → ℝ} {d : ℕ} (hd : 0 < d)
    {Y : Tuple W.J (fun z : Ω × E => s z.2) → ℂ}
    (hY : (W.catalog.family H).has (fun z : Ω × E => s z.2) Y)
    (hc : ∀ t b,Y (F.labels t b) ≠ 0 ∧ χ (Y (F.labels t b)) = d • F.cost f t b) :
    P.Factor (fun e => W.block r (s e)) f := by
  let b := Classical.choice ‹Nonempty B›
  let _ : Nonempty (Tuple W.J (fun z : Ω × E => s z.2)) := ⟨F.labels none b⟩
  have hf : Scalar.Full Y := by
    rintro ⟨q,e⟩ j
    obtain ⟨t,k,hk⟩ := F.full hm hπ q e j
    exact ⟨F.labels t k,hk,(hc t k).1⟩
  obtain ⟨u,hu,he⟩ := W.full_character r H χ hY hf
  apply Network.from_cover F hr hd u hu
  intro t k
  exact (hc t k).2.symm.trans (he _ (hc t k).1)

end Holant.Pauli.Sites.Selection
