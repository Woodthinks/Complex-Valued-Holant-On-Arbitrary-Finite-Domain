import Holant.ChannelFlagPinAxis

/-!
# Splitting a physical block into tensor positions

Projection to each position algebra preserves the endomorphism
filtration. The resulting independent frames add their heights up to
one common scalar. Individual labels are respected by these frames.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Controlled
namespace Axes

open Matrix Finset Link
open scoped Classical

variable {K I D : Type} [Field K] [Fintype I] [DecidableEq I]
    {X : I → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [Fintype D] [DecidableEq D]

variable (e : Word X ↪ D) (g : (Matrix D D K)ˣ) (w : D → ℝ)

def height (v : ∀ i, X i → ℝ) (c : ℝ) (x : Word X) := (∑ i, v i (x i)) + c

structure Chart (p : ∀ i, X i → D) where
  v : ∀ i, X i → ℝ
  q : Changes K X
  c : ℝ
  labels : ∀ i, InBlocks (p i) (q i)
  forward : Down (height v c) w (g.val * inc K e * (together q).inv)
  backward : Down w (height v c) ((together q).val * (inc K e)ᵀ * g.inv)

def Scanned (p : ∀ i, X i → D) : Prop :=
  Down w w (conj g (extend e 1)) ∧
  ∀ i, (∀ M r, Bound w w r (conj g M) →
    Bound w w r (conj g (extend e (axis i (read e i M))))) ∧
    ∀ t, Down w w (conj g (extend e (axis i (projector K (p i) t))))

theorem chart {p : ∀ i, X i → D} [Nonempty (Word X)]
    (hs : Scanned e g w p) : Nonempty (Chart e g w p) := by
  obtain ⟨t⟩ := ‹Nonempty (Word X)›
  have he (i : I) : (factor e t i K).Indexed w g (p i) := (hs.2 i).2
  choose v q hq hv using fun i => (factor e t i K).frame _ (he i)
  have h₀ (x y : Word X) :
      Bound w w ((∑ i, v i (x i)) - ∑ i, v i (y i))
        (conj g (extend e (conj (together q)⁻¹ (single x y 1)))) := by
    rw [← tensor_conj,← sum_sub_distrib]
    apply lift_bounds e g w hs.1
    intro i
    exact (factor e t i K).unit_bound (hs.2 i).1 (hv i) _ _
  obtain ⟨c,ha,hb⟩ := shifted (v := fun x => ∑ i, v i (x i)) e g (together q) h₀
  exact ⟨⟨v,q,c,hq,ha,hb⟩⟩


end Axes
end Controlled
end Holant.Channel.Filtration