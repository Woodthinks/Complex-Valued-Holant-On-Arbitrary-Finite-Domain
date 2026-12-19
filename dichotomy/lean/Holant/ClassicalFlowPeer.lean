import Holant.ClassicalFlowMass

/-!
# The involution of occupied slots across physical wires
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace Sites.Selection
open Matrix Channel Cook.Directed Conditional Slot Change Assembly
open scoped Kronecker Classical ComplexOrder MatrixOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {W : N.Selection}


variable {x y z : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}

theorem acrossEdge.first (g : W.acrossEdge x y) : N.source x.1 := by
  obtain ⟨t,u,rfl,rfl⟩ := g
  exact t.property

theorem acrossEdge.second (g : W.acrossEdge x y) : ¬ N.source y.1 := by
  obtain ⟨t,u,rfl,rfl⟩ := g
  exact fun h => (N.opposite _).mp h t.property

theorem acrossEdge.functional (g : W.acrossEdge x y) (h : W.acrossEdge x z) : y = z := by
  obtain ⟨t,u,rfl,rfl⟩ := g
  obtain ⟨s,v,e,rfl⟩ := h
  have he : t = s := Subtype.ext (congrArg Sigma.fst e)
  subst s
  have eq : u = v := eq_of_heq (Sigma.mk.inj e).2
  rw [eq]

theorem acrossEdge.injective (g : W.acrossEdge y x) (h : W.acrossEdge z x) : y = z := by
  obtain ⟨t,u,rfl,rfl⟩ := g
  obtain ⟨s,v,rfl,e⟩ := h
  have he : t = s := Subtype.ext (N.σ.injective (congrArg Sigma.fst e))
  subst s
  have eq : u = v := (Profile.flip t (W.dual t)).injective (eq_of_heq (Sigma.mk.inj e).2)
  rw [eq]

theorem Wire.orient (e : W.Wire x y M) : W.acrossEdge x y ∨ W.acrossEdge y x := by
  cases e with
  | forward t a => exact .inl ⟨t,a,rfl,rfl⟩
  | backward t a => exact .inr ⟨t,a,rfl,rfl⟩

theorem Wire.unique {U : Matrix (SpaceAt x) (SpaceAt z) ℂ}
    (e : W.Wire x y M) (g : W.Wire x z U) : y = z := by
  rcases e.orient with h|h <;> rcases g.orient with k|k
  · exact h.functional k
  · exact (k.second h.first).elim
  · exact (h.second k.first).elim
  exact h.injective k

theorem wire_exists (x : W.Point) : ∃ y M, W.Wire x y M := by
  obtain ⟨p,u⟩ := x
  obtain ⟨t,rfl⟩ := N.sides.surjective p
  cases t with
  | inl t => exact ⟨_,_,.forward t u⟩
  | inr t =>
    change (W.item (N.σ t.val)).Point at u
    obtain ⟨v,rfl⟩ := (Profile.flip t (W.dual t)).surjective u
    exact ⟨_,_,.backward t v⟩

def peer (W : N.Selection) (x : W.Point) : W.Point := (wire_exists x).choose

theorem to_peer (x : W.Point) : ∃ M, W.Wire x (W.peer x) M := (wire_exists x).choose_spec

theorem Wire.end_eq (e : W.Wire x y M) : W.peer x = y :=
  (to_peer x).elim fun _ h => h.unique e

theorem Wire.hit (e : W.Wire x y M) (f : ∀ v, Config (Local I B v) → ℂ) :
    W.hit f x ↔ W.hit f y := by
  rcases e.orient with h|h
  · exact W.hit_edge f h
  exact (W.hit_edge f h).symm

theorem peer_self (x : W.Point) : W.peer (W.peer x) = x :=
  (to_peer x).elim fun _ h => h.reverse.end_eq

def flipPoints (W : N.Selection) : Equiv.Perm W.Point :=
  ⟨W.peer,W.peer,peer_self,peer_self⟩

end Sites.Selection

end Holant.Pauli

