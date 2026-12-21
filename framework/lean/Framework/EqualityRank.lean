import Framework.EqualityClasses

/-! Within a single equality class one color and the differences across the constraints determine every color. Binary colors give the bound on class size by counting injections. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Equalities


variable {E H : Type} (a b : H → E) (c : Class a b)

abbrev Fiber := {x : E // cl a b x=c}
abbrev Rules := {j : H // cl a b (a j)=c}
def first (j : Rules a b c) : Fiber a b c := ⟨a j.val,j.property⟩
def last (j : Rules a b c) : Fiber a b c := ⟨b j.val,(same a b _).symm.trans j.property⟩

theorem determined (z : Fiber a b c → Bool)
    (h : ∀ j, z (first a b c j)=z (last a b c j)) (x y : Fiber a b c) : z x=z y := by
  suffices t : ∀ i j, Relation.EqvGen (related a b) i j →
      ∀ (u : cl a b i=c) (v : cl a b j=c), z ⟨i,u⟩=z ⟨j,v⟩ from
    t x y (Quotient.exact (x.property.trans y.property.symm)) _ _
  intro i j k
  induction k with
  | rel x y e =>
    obtain ⟨j,rfl,rfl⟩ := e
    intro u _
    exact h ⟨j,u⟩
  | refl => intro _ _; rfl
  | symm _ _ _ g => exact fun u v => (g v u).symm
  | trans i j k s _ f g =>
    intro u v
    have m := (show cl a b i=cl a b j from Quotient.sound s).symm.trans u
    exact (f u m).trans (g m v)

def record (x : Fiber a b c) (z : Fiber a b c → Bool) : Bool × (Rules a b c → Bool) :=
  (z x,fun j => z (first a b c j) ^^ z (last a b c j))

theorem unique (x : Fiber a b c) : Function.Injective (record a b c x) := by
  intro y z h
  have i : y x=z x := congrArg Prod.fst h
  have r (j : Rules a b c) : (y (first a b c j) ^^ z (first a b c j)) =
      (y (last a b c j) ^^ z (last a b c j)) := by
    have e : (y (first a b c j) ^^ y (last a b c j)) =
        (z (first a b c j) ^^ z (last a b c j)) := congrFun (congrArg Prod.snd h) j
    revert e
    cases y (first a b c j) <;> cases y (last a b c j) <;>
      cases z (first a b c j) <;> cases z (last a b c j) <;> decide
  funext u
  have k := determined a b c (fun j => y j ^^ z j) r u x
  simpa [i] using k

theorem rank [Fintype (Fiber a b c)] [Fintype (Rules a b c)] :
    Fintype.card (Fiber a b c) ≤ Fintype.card (Rules a b c)+1 := by
  classical
  obtain ⟨i,e⟩ := Quotient.mk_surjective c
  have k := Fintype.card_le_of_injective _ (unique a b c ⟨i,e⟩)
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_prod] at k
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rwa [pow_succ,mul_comm]

end Holant.Framework.Equalities
