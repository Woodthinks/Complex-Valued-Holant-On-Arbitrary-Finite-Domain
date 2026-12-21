import Framework.SeparateIdentities
import Framework.RemoveSilent

/-! Normalize an arbitrary closed diagram to the original input list, retaining the exact number of free loops. The total number of remaining edges and free loops is bounded by the original edge count. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.FreeLoops
open Plans

variable {D V E : Type} (F : Alphabet D)
variable [Fintype V] [Fintype E] [Fintype D] [DecidableEq D] [DecidableEq E]

theorem omit_wire (G : Wiring F.degree V E Empty) :
    ∃ (v m n : ℕ) (A : Wiring F.arity (Fin v) (Fin m) Empty),
      v ≤ Fintype.card V ∧ m+n ≤ Fintype.card E ∧
        G.eval F.table Empty.elim=(Fintype.card D : ℂ)^n * A.eval F.entry Empty.elim := by
  let l := G.label
  let e : Kept l ⊕ Plans.Dropped l ≃ V := Equiv.sumCompl _
  let w := G.rename e (Equiv.refl E)
  have k : w.label=mixed F (Plans.Dropped l) (named l) := Plans.split
  rw [← Wiring.eval_rename G F.table e (Equiv.refl E)]
  suffices t : ∃ (v m n : ℕ) (A : Wiring F.arity (Fin v) (Fin m) Empty),
      v ≤ Fintype.card (Kept l) ∧ m+n ≤ Fintype.card E ∧
        w.eval F.table Empty.elim=(Fintype.card D : ℂ)^n * A.eval F.entry Empty.elim by
    obtain ⟨v,m,n,A,h,j,r⟩ := t
    exact ⟨v,m,n,A,h.trans (Fintype.card_subtype_le _),j,r⟩
  generalize w = g at k ⊢
  obtain ⟨a,b⟩ := g
  change a=_ at k
  subst a
  rw [← layout (⟨_,b⟩ : Wiring F.degree (Kept l ⊕ Plans.Dropped l) E Empty)]
  exact all_original F _

theorem normalize (G : Instance F) :
    ∃ (v m n : ℕ) (A : Wiring F.arity (Fin v) (Fin m) Empty),
      v ≤ G.vertices ∧ m+n ≤ G.edges ∧
        Holant.partition G=(Fintype.card D : ℂ)^n * A.eval F.entry Empty.elim := by
  simpa only [Fintype.card_fin,Holant.partition,Diagram.eval] using omit_wire F G.graph

end Holant.Framework.FreeLoops
