import Framework.Synchronous

/-! An active extra one-dimensional state contributes an explicit vertex product. Subtraction works even with zero coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.DirectSum
open Matrix Bond Structure
variable {D : Type} {L : Bool → Type} [Fintype D] [DecidableEq D] 
variable [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
variable (F : Alphabet D) (U : ∀ i, Matrix D (L i) ℂ)
variable (g : (j : Bool) → (i : Fin F.count) → Tensor (L j) (F.arity i))
variable (rpos : ∀ i, 0 < F.arity i) (h : Coordinates U)
variable (sum : ∀ i, F.entry i=∑ j, change (g j) (U j)ᵀ i)
include rpos h sum

theorem extra [Unique (L false)] (a : Fin F.count → ℂ)
    (k : ∀ i x, g false i x=a i)
    {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
    (G : Wiring F.arity V E Empty) (c : Realification.Connected G) :
    G.eval (g true) Empty.elim=G.eval F.entry Empty.elim-∏ v, a (G.label v) := by
  rw [eq_sub_iff_add_eq,whole F U g rpos h sum G c,Fintype.sum_bool]
  congr 1
  rw [Wiring.eval,Fintype.sum_unique,Wiring.term]
  simp only [k]

end Holant.Framework.DirectSum
