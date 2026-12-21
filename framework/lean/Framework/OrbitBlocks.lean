import Framework.EqualityClasses

/-! Coordinates for the cyclic balance model. A right occurrence is a full ordered block of translates, with one occurrence of each offset on its chosen orbit. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Cyclic


variable {S P B : Type} [AddGroup P]
def stamp (P : Type) (x : B → S) (j : B × P) := (x j.1,j.2)

theorem fixed : Function.Injective (stamp P (B := B) (S := S)) := by
  intro x y h
  exact funext fun i => congrArg Prod.fst (congrFun h (i,0))

def table (f : (B → S) → ℂ) : (B × P → S × P) → ℂ := Function.extend (stamp P) f 0

theorem stamped (f : (B → S) → ℂ) (x) : table f (stamp P x)=f x := fixed.extend_apply _ _ _

omit [AddGroup P] in
theorem supported (f : (B → S) → ℂ) (y : B × P → S × P) (k : table f y≠0) :
    y ∈ Set.range (stamp P) :=
  Classical.byContradiction fun t => k (Function.extend_apply' (f := stamp P) f 0 y t)

omit [AddGroup P] in
theorem balanced (f : (B → S) → ℂ) {y : B × P → S × P} (k : table f y≠0)
    (s : S) (t u : P) : Nat.card {j : B × P // y j=(s,t)}=Nat.card {j : B × P // y j=(s,u)} := by
  obtain ⟨x,rfl⟩ := supported f y k
  apply Nat.card_congr
  refine {
    toFun := fun j => ⟨(j.val.1,u),Prod.ext (show x j.val.1=s from congrArg Prod.fst j.property) rfl⟩
    invFun := fun i => ⟨(i.val.1,t),Prod.ext (show x i.val.1=s from congrArg Prod.fst i.property) rfl⟩
    left_inv := ?_
    right_inv := ?_ }
  all_goals
    intro j
    exact Subtype.ext (Prod.ext rfl (congrArg Prod.snd j.property).symm)

def Connector (z : P → S × P) := ∀ i, z i=((z 0).1,(z 0).2+i)

theorem connector (z : P → S × P) : Connector z ↔
    ∃ (s : S) (b : P), ∀ i, z i=(s,b+i) := by
  constructor
  · exact fun h => ⟨_,_,h⟩
  rintro ⟨s,b,h⟩ i
  rw [h i,h 0,add_zero]

end Holant.Framework.Cyclic
