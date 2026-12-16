import Holant.ChannelPins

/-!
# Closing two opposite flags in a doubled diagram

Swapping the exits before taking a trace closes the two flags within
each copy separately. The two resulting edge assignments are independent,
including for mixed variances in the internal bundle.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Pins

open Matrix Cook.Directed Cook.Directed.Bundle
open scoped Kronecker

variable {D I J F X Y : Type}

variable (P : Placement Bool D X) (Q : Placement Bool D Y)

def exchangeLast : Match (P.bundle.join (Q.bundle.join Q.bundle))
    (P.bundle.join (Q.bundle.join Q.bundle)) :=
  fun _ => Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)

def assignments : State (Q.bundle.join Q.bundle) D ≃ Y × Y :=
  ((pull (transfer Q.sign)).trans (separate _ _ _)).trans (Q.basis.prodCongr Q.basis)

theorem assignments_merge (u v : State Q.bundle D) :
    assignments Q (merge u v) = (Q.view u v,Q.view v u) := by
  rw [assignments,Equiv.trans_apply,Equiv.trans_apply,transfer_flip]
  rfl

theorem close_entry (x y : State P.bundle D) (z : State (Q.bundle.join Q.bundle) D)
    (f : X × Y × Y → ℂ) :
    relabel (fun _ => Equiv.refl _) (exchangeLast P Q)
      ((P.pair (Q.pair Q.dual)).encode (gram f)) (merge x z) (merge y z) =
      f (P.view x y,(assignments Q z).1,(assignments Q z).1) *
        star (f (P.view y x,(assignments Q z).2,(assignments Q z).2)) := by
  obtain ⟨⟨u,v⟩,rfl⟩ := (separate Q.bundle Q.bundle D).symm.surjective z
  change f (P.view x y,Q.view u v,Q.basis (flip Q.exit v u)) *
    star (f (P.view y x,Q.view v u,Q.basis (flip Q.exit u v))) = _
  change _ = f (P.view x y,(assignments Q (merge u v)).1,(assignments Q (merge u v)).1) *
    star (f (P.view y x,(assignments Q (merge u v)).2,(assignments Q (merge u v)).2))
  rw [assignments_merge,Q.exit_flip,Q.exit_flip]
  rfl

variable [Fintype D] [Fintype Y]

def tie (f : X × Y × Y → ℂ) (x : X) := ∑ y, f (x,y,y)

theorem encode_tie (f : X × Y × Y → ℂ) :
    P.encode (gram (tie f)) = close (Q.bundle.join Q.bundle)
      (relabel (fun _ => Equiv.refl _) (exchangeLast P Q)
        ((P.pair (Q.pair Q.dual)).encode (gram f))) := by
  ext x y
  change (∑ u, f (P.view x y,u,u)) * star (∑ v, f (P.view y x,v,v)) = _
  rw [star_sum,Finset.sum_mul]
  simp only [Finset.mul_sum,← Fintype.sum_prod_type',close,Matrix.of_apply]
  symm
  exact Fintype.sum_equiv (assignments Q) _ _ fun z => close_entry P Q x y z f

variable {P Q} {S : Set (Gate base D)} {f : X × Y × Y → ℂ}

theorem contract (h : (P.pair (Q.pair Q.dual)).Allows S (gram f)) :
    P.Allows S (gram (tie f)) := by
  rw [Placement.Allows,encode_tie P Q]
  exact (OpenCone.relabel h _ _).close

end Holant.Channel.Pins
