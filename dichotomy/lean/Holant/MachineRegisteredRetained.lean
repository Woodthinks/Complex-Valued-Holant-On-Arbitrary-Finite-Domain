import Holant.MachinePureRetained

/-! The retained local positions consist of the unpaired positions and
both ends of each retained pure pair. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change.Ready.Retained
open Bundle
open scoped Classical

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  {f : Config D → ℂ} {h : Ready f} {s : Finset I} (r : h.Retained s)

def keptEnd (p : h.Taken s) (b : Bool) : s :=
  ⟨h.tip p.val b,by
    cases b
    · exact p.property
    · exact (r.pairs p.val).mp p.property⟩

def keptIndex : h.Alone ⊕ (h.Taken s × Bool) → s
  | .inl i => ⟨i.val,r.free i.val i.property⟩
  | .inr (p,b) => r.keptEnd p b

def keptName : h.Alone ⊕ (h.Taken s × Bool) → h.Alone ⊕ (h.Pairs × Bool) :=
  Sum.map id (Prod.map Subtype.val id)

theorem keptName_injective : Function.Injective (keptName (h := h) (s := s)) := by
  rintro (a|⟨p,b⟩) (c|⟨q,d⟩) hp
  · exact congrArg Sum.inl (Sum.inl.inj hp)
  · cases hp
  · cases hp
  · have he : (p.val,b) = (q.val,d) := Sum.inr.inj hp
    exact congrArg Sum.inr (Prod.ext (Subtype.ext (congrArg Prod.fst he))
      (congrArg (fun q : h.Pairs × Bool => q.2) he))

theorem keptIndex_val (q : h.Alone ⊕ (h.Taken s × Bool)) :
    (r.keptIndex q).val = h.index (keptName q) := by
  rcases q with i|⟨p,b⟩ <;> rfl

def inside : h.Alone ⊕ (h.Taken s × Bool) ≃ s :=
  Equiv.ofBijective r.keptIndex (by
    constructor
    · intro x y he
      apply keptName_injective
      apply h.unique
      rw [← r.keptIndex_val,← r.keptIndex_val,he]
    · intro i
      obtain ⟨q,hq⟩ := h.slots.surjective i.val
      rcases q with a|⟨p,_|_⟩
      · exact ⟨.inl a,Subtype.ext hq⟩
      · have hp : p.val.1 ∈ s := (show p.val.1 = i.val from hq).symm ▸ i.property
        exact ⟨.inr (⟨p,hp⟩,false),Subtype.ext hq⟩
      · have hp : p.val.2 ∈ s := (show p.val.2 = i.val from hq).symm ▸ i.property
        exact ⟨.inr (⟨p,(r.pairs p).mpr hp⟩,true),Subtype.ext hq⟩)

@[simp] theorem inside_pair (p : h.Taken s) (b : Bool) :
    r.inside (.inr (p,b)) = r.keptEnd p b := rfl

end Holant.Pauli.Change.Ready.Retained
