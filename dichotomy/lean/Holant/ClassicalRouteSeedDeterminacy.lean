import Holant.ClassicalRouteBondPoint
import Holant.ClassicalRouteLocalDeterminacy
import Holant.ClassicalRouteCut
import Holant.ClassicalRouteSeedPoint

/-! For an actual supported sector, a free occurrence cannot coexist
with a bonded occurrence at the same physical point. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Change
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (W : N.Selection)
  (f : ∀ v,Config (Local I (fun _ => D) v) → ℂ)

theorem starts_no_localBond (H : Pauli.Physical S) (hf : W.Flat f) (u : W.Point)
    (start : W.starts f u) : ¬∃ v,W.localBond f u v := by
  obtain ⟨a,ha,c,ready,free⟩ := (W.starts_at_point f u).mp start
  rintro ⟨v,bond⟩
  obtain ⟨b,hb,z,other,j,paired,_⟩ := (W.localBond_at_point f u v).mp bond
  exact free j (bond_same_sector H hf other ready (hb.trans ha.symm) paired)

/-- The source test is independent of the occupied row chosen at a
fixed sector and slot. -/
theorem starts_iff_no_localBond (H : Pauli.Physical S) (hf : W.Flat f)
    (hs : ∀ p,SupportOf (marginal I (fun _ => D) f p) (N.active p))
    (u : W.Point) : W.starts f u ↔ ¬∃ v,W.localBond f u v := by
  constructor
  · intro start
    obtain ⟨a,ha,c,ready,free⟩ := (W.starts_at_point f u).mp start
    rintro ⟨v,bond⟩
    obtain ⟨b,hb,z,other,j,paired,_⟩ := (W.localBond_at_point f u v).mp bond
    have same : b u.1.2 = a u.1.2 := hb.trans ha.symm
    exact free j (bond_same_sector H hf other ready same paired)
  · intro noBond
    obtain ⟨a,label,occupied⟩ := W.branch_at_label hs u.1.1 u.1.2 u.2.1
    obtain ⟨c,_,ready⟩ := hf.ready u.1.1
    let r := ready a occupied
    apply (W.starts_at_point f u).mpr
    refine ⟨a,label,c a,r,?_⟩
    intro j paired
    apply noBond
    exact ⟨W.point u.1.1 a j,
      (W.localBond_at_point f u (W.point u.1.1 a j)).mpr ⟨a,label,c a,r,j,paired,rfl⟩⟩

end Holant.Pauli.Sites.Selection
