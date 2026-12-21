import Framework.RectangularExpansion
import Framework.GluingFamily

/-! An ordinary rectangular gadget can be inserted at all edges by one ordinary wiring. A general reconstruction certificate uses the very same diagrams as contexts. -/
set_option autoImplicit false
set_option maxHeartbeats 1020000
noncomputable section
namespace Holant.Framework.Rectangular
open Matrix

variable {D L I V E : Type} {r : I → ℕ} (G : Wiring r V E Empty) {B : Bool → Type}
variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype D] [DecidableEq D] [Fintype L]
variable [∀ b, Fintype (B b)] [∀ b, DecidableEq (B b)] {F : Alphabet D}
variable (H : (v : V) → Diagram F (Box G B v))

def filled (C : Diagram F (E × Sigma B)) (W : Diagram F (Sigma B)) : Diagram F Empty :=
  Glue.install (fun _ : E => W) (Glue.rename C (Equiv.sumEmpty _ Empty).symm)

def ask (C : Diagram F (E × Sigma B)) (M : Mat B D) :=
  ∑ z, C.eval z * ∏ e : E, entry M (fun y => z (e,y))

theorem answer (C : Diagram F (E × Sigma B)) (W : Diagram F (Sigma B)) {M : Mat B D}
    (a : W.eval=entry M) : (filled C W).eval Empty.elim=ask C M := by
  rw [filled,Glue.install_eval]
  unfold ask
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Glue.eval_rename,a]
  rfl

omit [Fintype D] [DecidableEq D] [DecidableEq E] [DecidableEq V] [∀ b, DecidableEq (B b)] in
theorem size (W : Diagram F (Sigma B)) :
    (filled (openEnds G H) W).vertices=(∑ v, (H v).vertices)+Fintype.card E*W.vertices := by
  unfold filled Glue.install
  change (Glue.join _ _).vertices=_
  rw [Glue.vertices]
  change (Substitution.gather H).vertices+(Glue.gather (fun _ : E => W)).vertices=_
  rw [(Substitution.gather_size _).1,(Glue.gather_size _).1]
  simp

theorem ordinary (W : Diagram F (Sigma B)) (U : Ops B D L)
    (a : W.eval=entry (flatten U)) :
    (Incidence.indexed G).eval (contract G H U) Empty.elim=
      (filled (openEnds G H) W).eval Empty.elim := by
  rw [answer _ _ a,evaluation];rfl

structure Supply (F : Alphabet D) (E : Type) [Fintype E] [DecidableEq E]
    (M : Mat B D) (k w : ℕ) : Prop where
  query : ∃ (S : Type) (_ : Fintype S) (W : S → Diagram F (Sigma B)) (c : S → ℂ),
    Fintype.card S ≤ k ∧ (∀ i, (W i).vertices ≤ w) ∧
    ∀ C : Diagram F (E × Sigma B), ask C M =
      ∑ i, c i * (filled C (W i)).eval Empty.elim

end Holant.Framework.Rectangular
