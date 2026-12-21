import Framework.SectorMark
import Framework.OpenQuery

/-! One designated position for any projection in the ordinary span. A linear combination need agree with a projection only on the participating sectors. -/
set_option autoImplicit false
set_option maxHeartbeats 1110000
noncomputable section
namespace Holant.Framework.DirectSum
open Matrix Bond Structure
variable {D T : Type} [Fintype D] [DecidableEq D] [Fintype T] (F : Alphabet D)
variable (P : T → Matrix D D ℂ)
variable (p : Orthogonal P) (h : Resolves F.entry P)
include p h

theorem certified {N : Type} [Fintype N]
    (a : N → Matrix D D ℂ) (u : ∀ i, a i ∈ Structure.ordinary F)
    (b : N → ℂ) (j : T)
    (z : ∀ i, P i * (∑ k, b k • a k)=P i * P j) :
    ∃ (W : Diagram F Bool) (H : N → Diagram F Bool),
      W.eval=Systems.toTable 1 ∧
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
        (G : Wiring F.arity V E Empty) (e : E), Realification.Connected G →
        value (weight G F.entry) (fun _ => P j)=
          ∑ i, b i * (OpenEdge.query G e W (H i)).eval Empty.elim := by
  classical
  obtain ⟨W,w⟩ := Systems.wire F
  choose H k using u
  refine ⟨W,H,w,?_⟩
  intro V E _ _ _ _ _ G e t
  have m (i : T) : P i * (∑ k, b k • a k)=(if i=j then (1:ℂ) else 0) • P i := by
    rw [z]
    split
    · subst i
      rw [one_smul,p.idempotent]
    · rename_i ij
      rw [p.disjoint ij,zero_smul]
  have r := mark G F.entry P p h t e (c := fun i => if i=j then 1 else 0) m
  simp only [Matrix.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,ite_mul,one_mul,
    zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at r
  simpa only [OpenEdge.one_edge G e w,k] using r.symm

theorem span_query (j : T) (z : P j ∈ Submodule.span ℂ (Structure.ordinary F)) :
    ∃ (N : Type) (_ : Fintype N) (b : N → ℂ) (W : Diagram F Bool) (H : N → Diagram F Bool),
      W.eval=Systems.toTable 1 ∧
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
        (G : Wiring F.arity V E Empty) (e : E), Realification.Connected G →
        value (weight G F.entry) (fun _ => P j)=
          ∑ i, b i * (OpenEdge.query G e W (H i)).eval Empty.elim := by
  classical
  obtain ⟨f,t,k,_,r⟩ := Submodule.mem_span_iff_exists_finset_subset.mp z
  refine ⟨↥t,inferInstance,fun i => f i,certified F P p h (fun i : ↥t => i.val)
    (fun i => k i.property) _ j ?_⟩
  intro i
  rw [← Finset.sum_subtype t (fun _ => Iff.rfl) (fun x => f x • x),r]

end Holant.Framework.DirectSum
