import Framework.SectorEdges

/-! An arbitrary collection of insertions away from a connected spanning subgraph admits a common summand expansion. Unmarked evaluation and a single nonbridge cut are special cases. -/
set_option autoImplicit false
set_option maxHeartbeats 1150000
noncomputable section
namespace Holant.Framework.DirectSum
open Matrix Bond Structure Realification

variable {I V E D T : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype D] [DecidableEq D] [Fintype T]
variable (f : (i : I) → Tensor D (r i)) (P : T → Matrix D D ℂ)

variable [Nonempty V] (p : Orthogonal P) (h : Resolves f P)
include p h

theorem resolve {used : E → Prop} (t : Together G used)
    {M : E → Matrix D D ℂ} (m : ∀ e, ¬used e → M e=1) :
    value (weight G f) M=∑ i, value (weight G f) (fun e => P i*M e*P i) := by
  rw [edge_sum G f P h]
  symm
  apply Fintype.sum_of_injective (fun i (_ : V) => i)
    (fun _ _ e => congrFun e (Classical.arbitrary V))
  · intro s k
    by_contra z
    obtain ⟨b,q⟩ := monochrome G f P p t m s z
    exact k ⟨b,(funext q).symm⟩
  intro i
  unfold entries
  simp only [p.symm]

theorem connected (t : Connected G) :
    G.eval f Empty.elim=∑ i, value (weight G f) (fun _ => P i) := by
  have z := resolve G f P p h (used := fun _ => False) (M := fun _ => 1)
    (fun s k => t s (fun e => k e id)) (fun _ _ => rfl)
  simpa only [as_bonds,Matrix.mul_one,p.idempotent] using z

theorem components (t : Connected G) {R : T → Type} [∀ i, Fintype (R i)]
    (U : ∀ i, Matrix D (R i) ℂ) (u : ∀ i, U i*(U i)ᵀ=P i) :
    G.eval f Empty.elim=∑ i, G.eval (change f (U i)) Empty.elim := by
  rw [connected G f P p h t]
  exact Finset.sum_congr rfl fun i _ => by rw [transfer,u]

def Nonbridge (e : E) := Together G (·=e)

theorem marked (e : E) (t : Nonbridge G e) (A : Matrix D D ℂ) :
    trace (A*cut (weight G f) (fun _ => 1) e)=
      ∑ i, trace (P i*A*P i*cut (weight G f) (fun _ => P i) e) := by
  rw [← update]
  rw [resolve G f P p h t (fun j z => Function.update_of_ne z _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← update]
  apply congrArg (value (weight G f))
  funext j
  by_cases u : j=e
  · subst j; simp
  simp [Function.update_of_ne u,p.idempotent]

end Holant.Framework.DirectSum
