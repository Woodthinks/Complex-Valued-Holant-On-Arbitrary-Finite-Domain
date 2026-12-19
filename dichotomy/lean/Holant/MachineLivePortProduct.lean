import Holant.MachineLive
import Holant.MachinePortProduct

/-! Dispatch residue tables whose local arrays are products over their ports. -/

set_option autoImplicit false
noncomputable section
namespace Holant
open Oracle Integral Channel.Filtration
open scoped Classical

namespace Channel.Filtration.Data

variable {D : Type} [Fintype D] [DecidableEq D] {d : Data D}

theorem PointSupport.portProduct (hs : d.PointSupport) (hl : d.live) : d.PortProduct := by
  intro v
  let a := d.anchor hl v
  refine ⟨d.table v a, fun i u => if u = a i then 1 else 0, ?_⟩
  intro t
  by_cases e : t = a
  · subst t
    simp
  obtain ⟨i, hi⟩ := Function.ne_iff.mp e
  have hz : d.table v t = 0 := by
    by_contra h
    exact e (hs v _ _ h (d.anchor_ne hl v))
  rw [hz, Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), mul_zero]

end Channel.Filtration.Data

namespace Oracle.Modular

variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D} {T : Model F}
  {good : Instance F → ℕ → Prop}

set_option maxHeartbeats 900000 in
theorem OnLiveWhen.onLive_of_nonProduct (h : OnLiveWhen T good (fun d => ¬d.PortProduct)) :
    OnLive T good := by
  intro X enc H p K prime fld ft de char φ e i z hi hp hd hn hg hr hl R hR hP
  let S := fun x => (start T (φ x) (e.slot x) i (H x)).loadState (z x)
  have live : ∀ x, (S x).live := hl
  let U := {x // ¬(S x).PortProduct}
  let r : U → X := Subtype.val
  refine Oracle.Index.Item.cases _ (hd.portProduct live) ?_ ?_
  · let Y := {x // (S x).PortProduct}
    let d := hd.again (Subtype.val : Y → X) (.identity _)
    refine Oracle.Index.Item.cong (d.value_of_portProduct (fun y => live y.val) Subtype.property) ?_
    intro y
    simp only [Data.value, Data.loadState, start, Packed.contract]
    congr 1
    exact congrArg (@Fintype.elems _) (Subsingleton.elim _ _)
  · exact h (fun y => enc (r y)) (H ∘ r) (fun y => p (r y)) (fun y => K (r y)) (fun y => φ (r y))
      (e.pull r) i (fun y => z (r y)) (hi.read r (.identity _)) (hp.read r (.identity _))
      (hd.again r (.identity _)) (fun y => hn (r y)) (fun y => hg (r y)) (fun y => hr (r y))
      (fun y => hl (r y)) Subtype.property (fun y => R (r y)) (fun y => hR (r y)) (fun y => hP (r y))

end Oracle.Modular
end Holant
