import Holant.MachineRegisterCircles
import Holant.MachineRegisterPrimal
import Holant.MachineRegisterBlock

/-!
# A single classical fibre of the contraction

The registered wiring, the pure wiring and all local arities are
allowed to depend on the classical assignment. The displayed arrays
use the common wire labels. Reordering to those labels precedes the
choice of the anchors.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork
open Oracle Tour ClassicalSum.Cycle Channel.Filtration.Rigid
attribute [local instance] portFinite portDecidable

structure Fibre (K : Type) [Field K] where
  reg : Source K
  n : ℕ
  w : Fin n → ℕ
  m : Fin reg.v → ℕ
  ports : ((Σ v, Fin (m v)) × Bool) ≃ Tour.End n
  data : ∀ v, Pieces.Data K (State reg.p reg.D v)
    (fun j : Fin (m v) => Fin (w (ports (⟨v,j⟩,false)).1))
    (fun j : Fin (m v) => Fin (w (ports (⟨v,j⟩,true)).1))

namespace Fibre
variable {K Ω : Type} [Field K] [Field Ω] (B : Fibre K)

abbrev Order := Σ v, Fin (B.m v)
abbrev left (i : B.Order) := Fin (B.w (B.ports (i,false)).1)
abbrev right (i : B.Order) := Fin (B.w (B.ports (i,true)).1)
abbrev A (v : Fin B.reg.v) (j : Fin (B.m v)) := B.left ⟨v,j⟩
abbrev H (v : Fin B.reg.v) (j : Fin (B.m v)) := B.right ⟨v,j⟩
abbrev Key (v : Fin B.reg.v) := Pieces.Point (State B.reg.p B.reg.D v) (B.A v) (B.H v)
abbrev Marks := ∀ v, B.Key v

def circle : Circle B.w B.left B.right := ⟨B.ports,fun _ => .refl _,fun _ => .refl _⟩

def value := ∑ x : ∀ e, B.reg.D e, ∑ y : ∀ i, Fin (B.w i),
    ∏ v, B.data v (read B.reg.p x v)
      (fun j => B.circle.input y ⟨v,j⟩) (fun j => B.circle.output y ⟨v,j⟩)

def factors (φ : K →+* Ω) :=
  ∀ v, ∃ f P, Pieces.Factor φ (B.data v) f P

def valid (z : B.Marks) := ∀ v, Pieces.head (B.data v) (z v) ≠ 0

def load (z : B.Marks) : Source K :=
  { B.reg with
    f := fun v => Pieces.main (B.data v) (z v)
    scale := fun v => Pieces.head (B.data v) (z v) }

def matrices (z : B.Marks) : Pieces.Matrices K B.left B.right :=
  fun i => Pieces.arc (B.data i.1) (z i.1) i.2

variable {B} {z : B.Marks} {φ : K →+* Ω}

theorem split (h : B.factors φ) (hz : B.valid z) :
    B.value = (B.load z).value * B.circle.value (B.matrices z) := by
  change _ = (∑ x : ∀ e, B.reg.D e, ∏ v,
    Pieces.main (B.data v) (z v) (read B.reg.p x v)) * _
  rw [value,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Circle.value,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Fintype.prod_sigma,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  obtain ⟨f,P,hp⟩ := h v
  exact congrFun (congrFun (congrFun (hp.anchor (hz v)).1 _ ) _) _

theorem walk_result {d : ℕ} (h : B.factors φ) (hz : B.valid z)
    (hw : ∀ i, B.w i ≤ d) :
    B.value = (B.load z).value * Walk.product (B.circle.walks (B.matrices z) d) := by
  rw [split h hz,B.circle.result _ hw]

end Fibre
end Holant.Quadratic.Mixed.WeylNetwork
