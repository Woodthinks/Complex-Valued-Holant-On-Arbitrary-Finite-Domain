import Holant.DescentExtension
import Holant.DescentNear
import Holant.ChannelFlagClosed
import Holant.ChannelFlagSmithCommon

/-! Keeping a specified live closed fibre through successive changes of model. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Descent

open Finset
open scoped Classical
variable {k : Type} [Field k]

open Channel.Filtration Packed
variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {v : Place k} {Z : Tensor k C D}

/-- A fixed closed nonzero representative reached from the reduction of a model. -/
structure Fibre (v : Place k) (X : Tensor v.A C D) (Z : Tensor k C D) : Prop where
  closed : Closed Z
  live : Z ≠ 0
  below : Below (v.reduce ∘ X) Z

variable [IsAlgClosed k] {X Y : Tensor v.A C D}

theorem common (e : Packed.Specializes (v.A.subtype ∘ X) (v.A.subtype ∘ Y)) :
    ∃ z, Step (v.reduce ∘ X) z ∧ Step (v.reduce ∘ Y) z := by
  apply common_reduction v.A.subtype v.reduce X Y _ e.eval_zero
  intro a ha
  have hz : a = 0 := Subtype.ext (RingHom.mem_ker.mp ha)
  rw [hz]
  exact Ideal.zero_mem _

theorem Fibre.transfer (h : Fibre v X Z)
    (e : Packed.Specializes (v.A.subtype ∘ X) (v.A.subtype ∘ Y)) :
    Fibre v Y Z := by
  obtain ⟨z,hx,hy⟩ := common e
  obtain ⟨a,ha,hz⟩ := confluent h.below (.single hx)
  exact ⟨h.closed,h.live,((Relation.ReflTransGen.single hy).trans hz).trans
    (.single (orbit_step (h.closed.below ha).symm))⟩

omit [IsAlgClosed k] in
theorem Fibre.identify (h : Fibre v X Z) (hc : Closed (v.reduce ∘ X)) :
    Orbit Z (v.reduce ∘ X) :=
  (hc.below h.below).symm

omit [IsAlgClosed k] in
theorem Fibre.nonzero (h : Fibre v X Z) : v.reduce ∘ X ≠ 0 := by
  intro e
  have he := h.below
  rw [e] at he
  obtain ⟨g,hg⟩ := Closed.below Packed.closed_zero he
  exact h.live (hg.symm.trans (acts_zero g))

omit [IsAlgClosed k] in
theorem Fibre.change (h : Fibre v X Z) (e : v.reduce ∘ X = v.reduce ∘ Y) :
    Fibre v Y Z := ⟨h.closed,h.live,e ▸ h.below⟩

omit [IsAlgClosed k] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem kill (X : Tensor v.A C D) {a : v.A} (ha : v.reduce a = 0) :
    v.reduce ∘ (a • X) = 0 := by
  funext i
  simp [ha]

theorem not_null (e : Packed.Specializes (v.A.subtype ∘ X) (v.A.subtype ∘ Y))
    (hx : v.reduce ∘ X = 0) (hn : ¬ Step (v.reduce ∘ Y) 0) : False := by
  obtain ⟨z,hz,hy⟩ := common e
  rw [hx] at hz
  obtain ⟨g,hg⟩ := Closed.below Packed.closed_zero (.single hz)
  rw [← hg,acts_zero] at hy
  exact hn hy

end Holant.Descent
