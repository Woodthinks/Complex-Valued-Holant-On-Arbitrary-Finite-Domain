import Holant.MachineFibrePhysicalLayout

/-! The physical register port book lists one entry for each retained
tip. The pure pair book lists the smaller of the two formal ends, which
may reverse the order used by the local tensor factor. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Data.PhysicalLayout
open Oracle Oracle.Tour
open scoped Classical

variable {D : Type} {s : Data D} {a : ℕ} (G : PhysicalLayout s a)
  (v : Fin (vertexCount (d:=s))) {X : Type}

structure RegisterPortOrder (tip : X → FormalEnd s a) where
  index : Fin (G.regArity v) ≃ X
  ends : ∀ i,tip (index i) = (G.regTip v i).val

def registerPortOrder (tip : X → FormalEnd s a) (inj : Function.Injective tip)
    (keep : ∀ j,G.retained (tip j).1) (owner : ∀ j,s.formalOwner (tip j) = vertex v)
    (cover : ∀ t : FormalEnd s a,G.retained t.1 → s.formalOwner t = vertex v → ∃ j,tip j = t) :
    G.RegisterPortOrder v tip := by
  let toPort : X → G.RegisterAt (vertex v) := fun j => ⟨tip j,keep j,owner j⟩
  have bijective : Function.Bijective toPort := by
    constructor
    · exact fun _ _ eq => inj (congrArg Subtype.val eq)
    · intro t
      obtain ⟨j,hj⟩ := cover t.val t.property.1 t.property.2
      exact ⟨j,Subtype.ext hj⟩
  let e := Equiv.ofBijective toPort bijective
  exact ⟨(G.registerPorts (vertex v)).order.symm.trans e.symm,
    fun i => congrArg Subtype.val (e.apply_symm_apply (G.regTip v i))⟩

def turn (first b : Bool) := if b then !first else first

theorem turn_twice (first b : Bool) : turn first (turn first b) = b := by
  cases first <;> cases b <;> rfl

def turnEquiv (first : Bool) : Equiv.Perm Bool :=
  ⟨turn first,turn first,turn_twice first,turn_twice first⟩

structure PurePortOrder (tip : X → Bool → FormalEnd s a) where
  index : Fin (G.pureArity v) ≃ X
  first : Fin (G.pureArity v) → Bool
  ends : ∀ i b,tip (index i) (turn (first i) b) = G.pairEnd v i b

def purePortOrder (tip : X → Bool → FormalEnd s a)
    (inj : ∀ i j b c,tip i b = tip j c → i = j)
    (pure : ∀ j b,G.pure (tip j b).1) (owner : ∀ j b,s.formalOwner (tip j b) = vertex v)
    (mate : ∀ j b,G.join (tip j b) = tip j (!b))
    (cover : ∀ t : FormalEnd s a,G.pure t.1 → s.formalOwner t = vertex v → ∃ j b,tip j b = t) :
    G.PurePortOrder v tip := by
  let first (j : X) := if G.Lead (tip j false) then false else true
  have root (j : X) (b : Bool) : G.Lead (tip j b) ↔ b = first j := by
    cases b
    · by_cases h : G.Lead (tip j false) <;> simp [first,h]
    · have other := G.lead_join _ (pure j false)
      rw [mate] at other
      change G.Lead (tip j true) ↔ ¬G.Lead (tip j false) at other
      rw [other]
      by_cases h : G.Lead (tip j false) <;> simp [first,h]
  let toPair : X → G.PairAt (vertex v) :=
    fun j => ⟨tip j (first j),pure j _,(root j _).mpr rfl,owner j _⟩
  have bijective : Function.Bijective toPair := by
    constructor
    · exact fun i j h => inj i j _ _ (congrArg Subtype.val h)
    · intro t
      obtain ⟨j,b,hb⟩ := cover t.val t.property.1 t.property.2.2
      have lead : G.Lead (tip j b) := hb.symm ▸ t.property.2.1
      have eq := (root j b).mp lead
      exact ⟨j,Subtype.ext ((congrArg (tip j) eq.symm).trans hb)⟩
  let e := Equiv.ofBijective toPair bijective
  let index := (G.purePairs (vertex v)).order.symm.trans e.symm
  refine ⟨index,fun i => first (index i),?_⟩
  intro i b
  have leading : tip (index i) (first (index i)) = (G.pairLead v i).val :=
    congrArg Subtype.val (e.apply_symm_apply (G.pairLead v i))
  cases b
  · exact leading
  · exact (mate _ _).symm.trans (congrArg G.join leading)

end Holant.Channel.Filtration.Data.PhysicalLayout
