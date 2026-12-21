import Framework.PortQuotient

/-! Every language has an evaluation-equivalent reduction with full single-port span. The state set may be empty. The sequence of rectangular changes collapses to one matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 1120000
noncomputable section
namespace Holant.Framework.PortSpan
open Matrix Module Bond Structure

variable {D L I : Type} [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]
variable {r : I → ℕ} (f : (i : I) → Tensor D (r i))

omit [DecidableEq D] [DecidableEq L] in
theorem trans {J : Type} [Fintype J] {g : (i : I) → Tensor L (r i)}
    {h : (i : I) → Tensor J (r i)}
    (a : EqualOnGraphs f g) (b : EqualOnGraphs g h) : EqualOnGraphs f h :=
  fun G => (a G).trans (b G)

theorem terminal {D : Type} [Fintype D] [DecidableEq D] (f : (i : I) → Tensor D (r i)) :
    ∃ (L : Type) (_ : Fintype L) (U : Matrix D L ℂ),
      Fintype.card L ≤ Fintype.card D ∧ EqualOnGraphs f (change f U) ∧
      columns (change f U)=⊤ := by
  by_cases a : columns f=⊤
  · have e : change f (1 : Matrix D D ℂ)=f :=
      funext fun i => unchanged (f i)
    exact ⟨D,inferInstance,1,le_rfl,by rw [e];exact fun _ => rfl,by rwa [e]⟩
  obtain ⟨n,l,M,h⟩ := shrink f a
  obtain ⟨R,k,Q,s,c,t⟩ := terminal (change f M)
  refine ⟨R,k,M*Q,s.trans ?_,?_⟩
  · simpa using l.le
  rw [← BundledEdges.twice]
  exact ⟨trans f h c,t⟩
termination_by Fintype.card D
decreasing_by simpa using l

omit [DecidableEq D] in
theorem empty [IsEmpty D] {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    [Nonempty E] (G : Wiring r V E Empty) : G.eval f Empty.elim=0 := by
  simp [Wiring.eval]

end Holant.Framework.PortSpan
