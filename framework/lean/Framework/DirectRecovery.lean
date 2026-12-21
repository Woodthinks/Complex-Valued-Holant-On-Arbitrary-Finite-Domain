import Framework.Nonbridge
import Framework.EvenCut
import Framework.OpenQuery
import Framework.CommutingTrace

/-! A fixed list of at most d² ordinary insertions recovers every component on a nonbridge cut. Each selected transfer is used once in the actual closed diagram. The list is chosen before the input graph. -/
set_option autoImplicit false
set_option maxHeartbeats 1120000
noncomputable section
namespace Holant.Framework.DirectSum
open Matrix Bond Structure

variable {D T : Type} [Fintype D] [DecidableEq D] [Fintype T] (F : Alphabet D)
variable (P : T → Matrix D D ℂ)

def preserved : Submonoid (Matrix D D ℂ) where
  carrier := {M | M ∈ Structure.ordinary F ∧ ∀ j, Commute (P j) M}
  one_mem' := ⟨one_mem_ordinary F,fun _ => Commute.one_right _⟩
  mul_mem' a b := ⟨(ordinaryMonoid F).mul_mem a.1 b.1,fun i => (a.2 i).mul_right (b.2 i)⟩

theorem recovery (p : Orthogonal P) (h : Resolves F.entry P) :
    ∃ n ≤ Fintype.card D ^ 2, ∃ (W : Diagram F Bool)
      (H : Fin n → Diagram F Bool) (c : T → Fin n → ℂ),
      W.eval=Systems.toTable 1 ∧
      ∀ {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
        (G : Wiring F.arity V E Empty) (e : E), Nonbridge G e → ∀ j,
        value (weight G F.entry) (fun _ => P j)=
          ∑ i, c j i * (OpenEdge.query G e W (H i)).eval Empty.elim := by
  obtain ⟨W,w⟩ := Systems.wire F
  obtain ⟨n,k,b,g⟩ := Separation.tests (preserved F P)
  have m (i : Fin n) : ∃ A : Diagram F Bool, bend A=(b i).val := (b i).property.1
  choose H a using m
  choose c t using fun j => g (P j) (fun _ r => r.2 j)
  refine ⟨n,k.trans (Separation.limit _),W,H,c,w,?_⟩
  intro V E _ _ _ _ _ G e z j
  have x : cut (weight G F.entry) (fun _ => 1) e ∈ preserved F P :=
    ⟨OpenEdge.ordinary G e,commutes G F.entry P p h e z⟩
  rw [← select G F.entry P p h e z j,t j _ x]
  simp only [OpenEdge.one_edge G e w,a]

end Holant.Framework.DirectSum
