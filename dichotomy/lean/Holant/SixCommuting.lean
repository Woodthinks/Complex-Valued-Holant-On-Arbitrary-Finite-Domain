import Holant.SixChange
import Holant.SixJoint
import Holant.SixMenu
import Holant.TorusFrame

/-! The period can be read in the fixed incident weight frame. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change.Choice
open Channel Gauge Mixing Matrix Finset Bundle Holant.Cartan Six
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I : Type} [Fintype I] [DecidableEq I]
    {K : I → Type} [∀ i, Fintype (K i)] [∀ i, Nonempty (K i)] [∀ i, DecidableEq (K i)]
    {R : ∀ i, Set (Op (K i))} {g : Config K → ℂ}
    {L : Choice R g} {i : I} {U : Rot (K i)}

theorem Reads.period (h : L.Reads i U) (hr : Admits (R i)) {n : ℕ}
    (hb : Bound (K i) n) {M : Op (K i)} (hm : M ∈ R i) (hu : Mᴴ * M = 1)
    (hc : ∀ Y ∈ L.torus i, Commute M Y) :
    ∃ p ∈ toral (R i) U, M^n = angleGate U p := by
  obtain ⟨V,z,hz,he,hv⟩ := unitary_joint (fun Y : L.torus i => Y.val)
    (fun Y => (L.within i Y.property).2.1)
    (fun Y Z => L.commute i Y.property Z.property) M hu (fun Y => hc Y Y.property)
  have ht : L.Reads i V := fun Y hY => hv ⟨Y,hY⟩
  obtain ⟨q,hq,ha⟩ := hr.period hb (hz.symm ▸ hm : Corners.rotateDiagonal V z ∈ R i) he
  obtain ⟨p,hp,hy⟩ := h.expand ((ht.iff q).mpr hq)
  exact ⟨p,hp,by rw [← hz,ha,change_gate hy]⟩

end Holant.Pauli.Change.Choice
