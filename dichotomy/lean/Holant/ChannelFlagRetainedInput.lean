import Holant.ChannelFlagRetainedScales
import Holant.ChannelFlagSliceMap
import Holant.MachineFuseUniform

/-! A normalized sector and its matched pure-pair factors. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Holant.Pauli.Change
open Matrix Finset Channel Gauge Channel.Filtration
open Ready.Retained Slot.Toral
open scoped Classical
variable {I D : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]


def FlatPrior {f : Config X → ℂ} (h : Ready f) (Q : h.Family) (z : Config X) : Prop :=
  Rigid.Uniform (X := fun i : h.unpaired => X i.val)
    (h.survives.registered Q z) (h.survives.mass Q • star (h.survives.registered Q z))

def ConstantPrior {f : Config X → ℂ} (h : Ready f) (u : ∀ i,X i → D) : Prop :=
  ∀ i : h.unpaired,∀ x y,u i.val x = u i.val y

def MatchPrior {f : Config X → ℂ} (h : Ready f) (Q : h.Family)
    (F : ∀ i,Rot (X i)) (u : ∀ i,X i → D) : Prop :=
  ∀ p : h.Pairs, Matches (u p.val.1) (u p.val.2)
    (Ready.Retained.moved (h := h) Q (fun i => (F i).val) p)

def ProportionalPrior {f : Config X → ℂ} (h : Ready f) (Q : h.Family)
    (F : ∀ i,Rot (X i)) : Prop :=
  ∀ p : h.Pairs, Proportional (Ready.Retained.moved (h := h) Q (fun i => (F i).val) p)

set_option maxHeartbeats 2500000 in
structure CutProfile (f : Config X → ℂ) (F : ∀ i,Rot (X i)) (u : ∀ i,X i → D) where
  c : ℂ
  ready : Ready (c • f)
  Q : Ready.Family (f := c • f) ready
  z : Config X
  nz : (c • f) z ≠ 0
  flat : FlatPrior (f := c • f) ready Q z
  constant : ConstantPrior (f := c • f) ready u
  matched : MatchPrior (f := c • f) ready Q F u
  proportional : ProportionalPrior (f := c • f) ready Q F

namespace CutProfile
variable {f : Config X → ℂ} {F : ∀ i,Rot (X i)} {u : ∀ i,X i → D}
  (T : CutProfile f F u)


abbrev U := ↥T.ready.unpaired
abbrev L := T.ready.LeftOut T.ready.unpaired

abbrev X₀ (i : T.U) := X i.val
abbrev first (p : T.L) := p.val.val.1
abbrev last (p : T.L) := p.val.val.2
abbrev data := T.ready.survives.registered T.Q T.z

abbrev productFrame (F : ∀ i,Rot (X i)) := kron (fun i => (F i).val)
abbrev residual := T.c⁻¹ • (sliceFrame T.ready.unpaired (fun i => (F i).val) *ᵥ T.data)
abbrev pair (p : T.L) := Ready.Retained.moved (h := T.ready) T.Q (fun i => (F i).val) p.val

theorem factor (x : Config X) :
    (productFrame F *ᵥ f) x =
      T.residual (fun i => x i.val) * ∏ p : T.L, T.pair p (x (T.first p)) (x (T.last p)) :=
  T.ready.survives.rotated_smul T.Q T.z T.nz (fun i => (F i).val) x

theorem uniform : Rigid.Uniform (X := T.X₀) T.residual (star T.residual) := by
  have hc : T.c⁻¹ ≠ 0 := inv_ne_zero (left_ne_zero_of_mul (show T.c * f T.z ≠ 0 from T.nz))
  have H : Rigid.Uniform (X := T.X₀) T.data (T.ready.survives.mass T.Q • star T.data) := T.flat
  exact Rigid.Uniform.rotary (I := T.U) (X := T.X₀) (fun i => F i.val)
    (f := T.data) (m := T.ready.survives.mass T.Q) H (c := T.c⁻¹) hc

theorem nonzero {x : Config X} (hx : (productFrame F *ᵥ f) x ≠ 0) (p : T.L) :
    T.pair p (x (T.first p)) (x (T.last p)) ≠ 0 := by
  rw [T.factor x] at hx
  exact fun he => right_ne_zero_of_mul hx (prod_eq_zero (mem_univ p) he)

end CutProfile
end Holant.Pauli.Change
