import Framework.DirectRecovery
import Framework.OrthogonalPieces

/-! Both directions on connected graphs. The same finite collection of insertion diagrams works for every summand and every connected cyclic input. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.DirectSum
open Matrix Bond Structure
variable {D T : Type} {L : T → Type} [Fintype D] [DecidableEq D] [Fintype T]
variable [∀ i, Fintype (L i)] [∀ i, DecidableEq (L i)]
variable (F : Alphabet D) (U : ∀ i, Matrix D (L i) ℂ)
variable (g : (j : T) → (i : Fin F.count) → Tensor (L j) (F.arity i))
variable (rpos : ∀ i, 0 < F.arity i) (h : Coordinates U)
variable (sum : ∀ i, F.entry i=∑ j, change (g j) (U j)ᵀ i)
include rpos h sum

theorem whole {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
    (G : Wiring F.arity V E Empty) (c : Realification.Connected G) :
    G.eval F.entry Empty.elim=∑ j, G.eval (g j) Empty.elim := by
  have z := components G F.entry (project U) (h.orthogonal U)
    (resolved U F.entry g rpos h sum) c U (fun _ => rfl)
  simpa only [extract U F.entry g rpos h sum] using z

theorem synchronous :
    ∃ n ≤ Fintype.card D ^ 2, ∃ (W : Diagram F Bool)
      (H : Fin n → Diagram F Bool) (c : T → Fin n → ℂ),
      W.eval=Systems.toTable 1 ∧
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
        (G : Wiring F.arity V E Empty) (e : E), Nonbridge G e →
        G.eval F.entry Empty.elim=∑ j, G.eval (g j) Empty.elim ∧ ∀ j,
        G.eval (g j) Empty.elim=∑ i, c j i * (OpenEdge.query G e W (H i)).eval Empty.elim := by
  obtain ⟨n,b,W,H,c,t,k⟩ := recovery F (project U) (h.orthogonal U)
    (resolved U F.entry g rpos h sum)
  refine ⟨n,b,W,H,c,t,?_⟩
  intro V E _ _ _ _ _ G e z
  refine ⟨whole F U g rpos h sum G (fun s a => z s (fun i _ => a i)),?_⟩
  intro j
  rw [← extract U F.entry g rpos h sum j,transfer]
  exact k G e z j

end Holant.Framework.DirectSum
