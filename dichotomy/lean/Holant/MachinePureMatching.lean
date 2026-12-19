import Holant.MachinePureBond

/-!
# Orienting the local pure pairs

Each nontrivial pair has a single name, obtained by comparing its two
indices in a fixed numbering. The incidence equivalence splits the
original slot set into the unpaired positions and two ends per pair.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change.Ready
open scoped Classical
variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  {f : Config D → ℂ} (h : Ready f)

abbrev Alone := {i // h.Free i}
abbrev Pairs := {p : I × I // h.Bond p.1 p.2 ∧ Fintype.equivFin I p.1 < Fintype.equivFin I p.2}

def tip (p : h.Pairs) (b : Bool) := if b then p.val.2 else p.val.1

theorem linked (p : h.Pairs) (b : Bool) : h.Bond (h.tip p b) (h.tip p (!b)) := by
  cases b
  · exact p.property.1
  · exact p.property.1.flip

theorem tips {p q : h.Pairs} {a b : Bool} (e : h.tip p a = h.tip q b) :
    p = q ∧ a = b := by
  have v := h.linked p a
  have u := h.linked q b
  rw [e] at v
  have e' := v.unique u
  have y := p.property.2
  have z := q.property.2
  cases a <;> cases b <;> simp only [tip,Bool.not_false,Bool.not_true,↓reduceIte,
    Bool.false_eq_true] at e e'
  · exact ⟨Subtype.ext (Prod.ext e e'),rfl⟩
  · rw [e,e'] at y
    exact (lt_asymm y z).elim
  · rw [e,e'] at y
    exact (lt_asymm y z).elim
  · exact ⟨Subtype.ext (Prod.ext e' e),rfl⟩

def index : h.Alone ⊕ h.Pairs × Bool → I
  | .inl i => i.val
  | .inr (p,b) => h.tip p b

theorem unique : Function.Injective h.index := by
  rintro (i|⟨p,a⟩) (j|⟨q,b⟩) e
  · exact congrArg Sum.inl (Subtype.ext e)
  · have bq := h.linked q b
    change i.val = h.tip q b at e
    rw [← e] at bq
    exact (i.property _ bq).elim
  · have ap := h.linked p a
    change h.tip p a = j.val at e
    rw [e] at ap
    exact (j.property _ ap).elim
  · exact congrArg Sum.inr (Prod.ext (h.tips e).1 (h.tips e).2)

theorem total : Function.Surjective h.index := by
  intro i
  by_cases s : h.Free i
  · exact ⟨.inl ⟨i,s⟩,rfl⟩
  unfold Free at s
  push Not at s
  obtain ⟨j,hj⟩ := s
  rcases lt_or_gt_of_ne ((Fintype.equivFin I).injective.ne hj.2.1) with lt|gt
  · exact ⟨.inr (⟨(j,i),hj.flip,lt⟩,true),rfl⟩
  · exact ⟨.inr (⟨(i,j),hj,gt⟩,false),rfl⟩

def slots : h.Alone ⊕ h.Pairs × Bool ≃ I := Equiv.ofBijective h.index ⟨h.unique,h.total⟩

end Holant.Pauli.Change.Ready
