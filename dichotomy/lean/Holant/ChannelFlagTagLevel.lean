import Holant.ChannelFlagTag

/-!
# Centered heights of the position carriers
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Controlled
namespace Tag

open Matrix Finset Link
open scoped Classical

variable {K X D : Type} [Field K] [Fintype X] [DecidableEq X]
    [Fintype D] [DecidableEq D] (p : X → D)

def avg (v : X → ℝ) (t : D) :=
  (∑ i : Space p t, v i.val) / (Fintype.card (Space p t) : ℝ)

def adjusted (v : X → ℝ) (t : D) (i : Space p t) := v i.val - avg p v t

omit [DecidableEq X] [Fintype D] in
theorem total (v : X → ℝ) (t : D) : ∑ i, adjusted p v t i = 0 := by
  by_cases e : Fintype.card (Space p t) = 0
  · let _ : IsEmpty (Space p t) := Fintype.card_eq_zero_iff.mp e
    simp
  have hn : (Fintype.card (Space p t) : ℝ) ≠ 0 := by exact_mod_cast e
  rw [show adjusted p v t = fun i => v i.val - avg p v t from rfl,
    sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,avg,mul_div_cancel₀ _ hn,sub_self]

theorem iso {a : Pieces K p} {v : X → ℝ}
    (h : ∀ t, Triangular.Iso (adjusted p v t) (adjusted p v t) (a t)) :
    Triangular.Iso v v (assemble p a) := by
  have h₀ (t : D) : Triangular.Iso (fun i : Space p t => v i.val)
      (fun i : Space p t => v i.val) (a t) :=
    ⟨fun i j he => (sub_le_sub_iff_right _).mp ((h t).1 i j he),
      fun i j he => (sub_le_sub_iff_right _).mp ((h t).2 i j he)⟩
  exact Sum.iso_sum (Equiv.sigmaFiberEquiv p) (v := fun t i => v i.val) h₀


end Tag
end Controlled
end Holant.Channel.Filtration