import Framework.PortLayouts

/-! A compatible layout separates data edges from blank edges without consulting the weights. A proper data edge retains both of its numbered endpoints. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Plans


variable {I V E : Type} {r t : I → ℕ} {l : V → I}

def occupied (p : Layout (r+t) l E) (j : Slots r l) := p (separate r t l (.inl j))

def vacant (p : Layout (r+t) l E) (j : Slots t l) := p (separate r t l (.inr j))

structure Compatible (p : Layout (r+t) l E) (a : E → Bool) : Prop where
  data : ∀ j, a (occupied p j).1=true
  blank : ∀ j, a (vacant p j).1=false

theorem covers (p : Layout (r+t) l E) (u : E × Bool) :
    (∃ j, occupied p j=u) ∨ ∃ j, vacant p j=u := by
  obtain ⟨j,h⟩ := ((separate r t l).trans p).surjective u
  cases j with
  | inl y => exact Or.inl ⟨y,h⟩
  | inr y => exact Or.inr ⟨y,h⟩

variable {p : Layout (r+t) l E} {a : E → Bool} (c : Compatible p a)

abbrev Used (a : E → Bool) := {u : E // a u=true}

def link (c : Compatible p a) (j : Slots r l) : Used a × Bool :=
  (⟨(occupied p j).1,c.data j⟩,(occupied p j).2)

include c in
theorem bijective : Function.Bijective (link c) := by
  constructor
  · intro x y h
    have k := congrArg (fun z : Used a × Bool => (z.1.val,z.2)) h
    exact Sum.inl.inj ((separate r t l).injective (p.injective k))
  rintro ⟨⟨u,h⟩,b⟩
  rcases covers p (u,b) with ⟨i,t⟩|⟨i,t⟩
  · refine ⟨i,Prod.ext (Subtype.ext (congrArg Prod.fst t)) (congrArg (@Prod.snd E Bool) t)⟩
  have k := c.blank i
  rw [t] at k
  exact Bool.noConfusion (h.symm.trans k)

def erase (c : Compatible p a) : Layout r l (Used a) := Equiv.ofBijective (link c) (bijective c)

theorem edges [Fintype E] : Fintype.card (Used a) ≤ Fintype.card E :=
  Fintype.card_subtype_le _

end Holant.Framework.Plans
