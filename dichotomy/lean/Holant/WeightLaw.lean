import Holant.WeightLocal

/-! Agreement of the two coordinate systems used for costs and for marginals. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight

open Finset
open scoped Classical

variable {W C D : Type} {I A : W → Type}
namespace Pattern
variable (P : Pattern C D I A)
variable [Fintype W] [Fintype C] [Fintype D] [∀ v, Fintype (I v)]
  {K : Type} [Field K] (L : C → Submodule ℚ (D → ℚ))

variable [∀ v, Fintype (A v)] (V : ∀ v, Submodule ℝ (A v → ℝ))
  (p : (Σ v,A v) → ℝ)

def response {X : Type} [Fintype X] (ℓ : X → D) (m u : X → ℝ) (d : D) :=
  Real.log (marginal ℓ (tilt m u) d) - Real.log (marginal ℓ m d)

structure Law : Prop extends P.Allows L V where
  positive : ∀ x, 0 < p x
  total : ∀ v, volume p v = 1
  equal : ∀ i, mass (P.side false i) p = mass (P.side true i) p
  log_mem : ∀ v j u, u ∈ V v →
    response (P.label v j) (localize v p) u ∈ extend (L (P.pin ⟨v,j⟩).1)

variable {P L V p} (h : P.Law L V p)
include h

omit [Fintype C] [Fintype D] [∀ v, Fintype (I v)] in
theorem Law.sides (i) :
    (∃ x, P.side false i x) ↔ ∃ x, P.side true i x := by
  constructor
  · intro h1
    exact mass_some (p := p) (by rw [← h.equal]; exact (mass_pos h.positive h1).ne')
  intro h1
  exact mass_some (p := p) (by rw [h.equal]; exact (mass_pos h.positive h1).ne')

omit [Fintype C] [Fintype D] [∀ v, Fintype (I v)] in
theorem Law.relative {u} (hu : u ∈ variations V) (c : C) (b : Bool) :
    (fun d => Real.log (mass (P.side b (c,d)) (tilt p u)) -
      Real.log (mass (P.side b (c,d)) p)) ∈ extend (L c) := by
  let a := P.pin.symm (c,b)
  have ht := h.log_mem a.1 a.2 _ (hu a.1)
  have he : (P.pin ⟨a.1,a.2⟩).1 = c := by simp [a]
  rw [he] at ht
  simp only [P.side_mass]
  exact ht

theorem Law.compatible : Compatible (P.side false) (P.side true) p
    (extend (P.moves L)) (variations V) := by
  refine ⟨h.sides,h.positive,h.toAllows.incl,fun z hz => ?_⟩
  let w := fun c d => bias (P.side false) (P.side true) (tilt p z) (c,d)
  have he : adjust (P.side false) (P.side true)
      (bias (P.side false) (P.side true) (tilt p z)) = P.delta w := P.adjust_eq w
  rw [he]
  apply P.all_changes L
  intro c
  have hv := (extend (L c)).sub_mem (h.relative hz c false) (h.relative hz c true)
  convert hv using 1
  ext d
  simp only [Pi.sub_apply,w,bias,h.equal]
  ring

theorem Law.optimal [Nonempty (Σ v,A v)] (s : (Σ v,A v) → ℚ) (hs : lift s ∈ variations V) :
    ∃ t k m, Optimal (P.side false) (P.side true) (P.moves L) s t k m :=
  h.compatible.optimal (P.initial_balance L p h.total h.equal) h.toAllows.one s hs

end Pattern
end Holant.Weight
