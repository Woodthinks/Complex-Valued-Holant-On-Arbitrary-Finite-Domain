import Holant.MachineFibreBondLayout

/-! A local pure pair belongs to the unregistered fibre only if its
points are outside the propagated registered set. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Channel.Filtration.Data.BondLayout
open Oracle Oracle.Book Oracle.Tour
open scoped Classical

variable {D : Type} {d : Data D} {a : ℕ}

def fromReach (edge : FormalEnd d a → FormalEnd d a → Prop) (hit : FormalEnd d a → Prop)
    (degree : Fin (d.formalSize a) → ℕ)
    (proper : ∀ s t,edge s t → s ≠ t)
    (symm : ∀ s t,edge s t → edge t s)
    (unique : ∀ s t u,edge s t → edge s u → t = u)
    (site : ∀ s t,edge s t → d.formalOwner s = d.formalOwner t)
    (active : ∀ s t,edge s t → 0 < degree s.1)
    (mate : ∀ i side,0 < degree i → ¬hit (i,side) → ∃ t,edge (i,side) t)
    (hitEdge : ∀ s t,edge s t → (hit s ↔ hit t))
    (hitOpposite : ∀ i,hit (i,false) ↔ hit (i,true)) : BondLayout d a where
  bond s t := edge s t ∧ ¬hit s ∧ ¬hit t
  degree := degree
  proper s t h := proper s t h.1
  symm s t h := ⟨symm s t h.1,h.2.2,h.2.1⟩
  unique s t u h g := unique s t u h.1 g.1
  sameSite s t h := site s t h.1
  opposite i := by
    constructor
    · rintro ⟨t,h,source,_⟩
      have other : ¬hit (i,true) := fun h => source ((hitOpposite i).mpr h)
      obtain ⟨u,hu⟩ := mate i true (active _ _ h) other
      exact ⟨u,hu,other,fun h => other ((hitEdge _ _ hu).mpr h)⟩
    · rintro ⟨t,h,source,_⟩
      have other : ¬hit (i,false) := fun h => source ((hitOpposite i).mp h)
      obtain ⟨u,hu⟩ := mate i false (active _ _ h) other
      exact ⟨u,hu,other,fun h => other ((hitEdge _ _ hu).mpr h)⟩

theorem fromReach_bond (edge : FormalEnd d a → FormalEnd d a → Prop) (hit : FormalEnd d a → Prop)
    (degree : Fin (d.formalSize a) → ℕ)
    (proper : ∀ s t,edge s t → s ≠ t)
    (symm : ∀ s t,edge s t → edge t s)
    (unique : ∀ s t u,edge s t → edge s u → t = u)
    (site : ∀ s t,edge s t → d.formalOwner s = d.formalOwner t)
    (active : ∀ s t,edge s t → 0 < degree s.1)
    (mate : ∀ i side,0 < degree i → ¬hit (i,side) → ∃ t,edge (i,side) t)
    (hitEdge : ∀ s t,edge s t → (hit s ↔ hit t))
    (hitOpposite : ∀ i,hit (i,false) ↔ hit (i,true)) (s t : FormalEnd d a) :
    (fromReach edge hit degree proper symm unique site active mate hitEdge hitOpposite).bond s t ↔
      edge s t ∧ ¬hit s ∧ ¬hit t := Iff.rfl

theorem fromReach_retained_iff (edge : FormalEnd d a → FormalEnd d a → Prop) (hit : FormalEnd d a → Prop)
    (degree : Fin (d.formalSize a) → ℕ)
    (proper : ∀ s t,edge s t → s ≠ t)
    (symm : ∀ s t,edge s t → edge t s)
    (unique : ∀ s t u,edge s t → edge s u → t = u)
    (site : ∀ s t,edge s t → d.formalOwner s = d.formalOwner t)
    (active : ∀ s t,edge s t → 0 < degree s.1)
    (mate : ∀ i side,0 < degree i → ¬hit (i,side) → ∃ t,edge (i,side) t)
    (hitEdge : ∀ s t,edge s t → (hit s ↔ hit t))
    (hitOpposite : ∀ i,hit (i,false) ↔ hit (i,true))
    (i : Fin (d.formalSize a)) :
    (fromReach edge hit degree proper symm unique site active mate hitEdge hitOpposite).IsRetained i ↔
      0 < degree i ∧ hit (i,false) := by
  constructor
  · rintro ⟨positive,notPure⟩
    refine ⟨positive,?_⟩
    by_contra absent
    obtain ⟨t,ht⟩ := mate i false positive absent
    apply notPure
    exact ⟨t,ht,absent,fun reached => absent ((hitEdge _ _ ht).mpr reached)⟩
  · rintro ⟨positive,reached⟩
    refine ⟨positive,?_⟩
    rintro ⟨t,_,absent,_⟩
    exact absent reached

theorem fromReach_pure_iff (edge : FormalEnd d a → FormalEnd d a → Prop) (hit : FormalEnd d a → Prop)
    (degree : Fin (d.formalSize a) → ℕ)
    (proper : ∀ s t,edge s t → s ≠ t)
    (symm : ∀ s t,edge s t → edge t s)
    (unique : ∀ s t u,edge s t → edge s u → t = u)
    (site : ∀ s t,edge s t → d.formalOwner s = d.formalOwner t)
    (active : ∀ s t,edge s t → 0 < degree s.1)
    (mate : ∀ i side,0 < degree i → ¬hit (i,side) → ∃ t,edge (i,side) t)
    (hitEdge : ∀ s t,edge s t → (hit s ↔ hit t))
    (hitOpposite : ∀ i,hit (i,false) ↔ hit (i,true)) (i : Fin (d.formalSize a)) :
    (fromReach edge hit degree proper symm unique site active mate hitEdge hitOpposite).IsPure i ↔
      0 < degree i ∧ ¬hit (i,false) := by
  constructor
  · rintro ⟨t,h,absent,_⟩
    exact ⟨active _ _ h,absent⟩
  · rintro ⟨positive,absent⟩
    obtain ⟨t,h⟩ := mate i false positive absent
    exact ⟨t,h,absent,fun reached => absent ((hitEdge _ _ h).mpr reached)⟩

section Reads

variable [Fintype D] {X : Type} {enc : X → Word} {S : X → Data D}
  {F : ∀ x,BondLayout (S x) a}
  (input : InputData enc S)
  (edge : ∀ x,FormalEnd (S x) a → FormalEnd (S x) a → Prop)
  (hit : ∀ x,FormalEnd (S x) a → Prop)
  (shape : ∀ x s t,(F x).bond s t ↔ edge x s t ∧ ¬hit x s ∧ ¬hit x t)
  (edgeRead : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (s t : ∀ y,FormalEnd (S (r y)) a),
    Computes code (fun y => enc (r y)) → Tape code (fun _ => endCode) s →
    Tape code (fun _ => endCode) t → Tests code (fun y => edge (r y) (s y) (t y)))
  (hitRead : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (s : ∀ y,FormalEnd (S (r y)) a),
    Computes code (fun y => enc (r y)) → Tape code (fun _ => endCode) s →
    Tests code (fun y => hit (r y) (s y)))
  (degreeRead : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y,Fin ((S (r y)).formalSize a)),
    Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
    Counts code (fun y => (F (r y)).degree (i y)))

include input shape edgeRead hitRead degreeRead in
theorem readsFromReach : Reads enc F where
  input := input
  bond r s t hr hs ht :=
    ((edgeRead r s t hr hs ht).and ((hitRead r s hr hs).not.and (hitRead r t hr ht).not)).iff
      (fun y => (shape (r y) (s y) (t y)).symm)
  degree := degreeRead

end Reads
end Holant.Channel.Filtration.Data.BondLayout
