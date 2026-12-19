import Holant.MachineFuseComparison
import Holant.ClassicalJoin

/-!
# Independence of the recovered line system from the recorded history

Two observations can always be made on independent copies. The
mixed overlap test on their product history compares the same slot.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.History
open Matrix Channel Mixing Physical Cook.Directed
open scoped Kronecker ComplexOrder
variable {C D X A B I J : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)} (h k : History S) {P : Placement C D X}

def join : History S where
  A := h.A × k.A
  J := h.J × k.J
  P := h.P.pair k.P
  E := Display.prod h.E k.E
  code := h.code.pair k.code
  val := (h.val,k.val)

variable {h k} [DecidableEq D] [Nonempty D] (H : Physical S)
  {M : Op X} [Fintype I] [Fintype J]

include H in
theorem Has.prepend (hm : k.Has P M) (h : History S) : (h.join k).Has P M := by
  obtain ⟨L,hl,rfl⟩ := hm
  exact ⟨fun i => L i.2,Display.keep_right H h.code hl,rfl⟩

include H in
theorem Has.append (hm : h.Has P M) (k : History S) : (h.join k).Has P M := by
  obtain ⟨L,hl,rfl⟩ := hm
  exact ⟨fun i => L i.1,Display.keep_left H k.code hl,rfl⟩

include H in
theorem Copies.prepend {U : I → Op X} (hu : k.Copies P U) (h : History S) :
    (h.join k).Copies P U := Has.prepend H hu h

include H in
theorem Copies.append {U : I → Op X} (hu : h.Copies P U) (k : History S) :
    (h.join k).Copies P U := Has.append H hu k

variable [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [AddCommGroup I] [AddCommGroup J] {U : Matrix X (A × B) ℂ}
  (T : Projective A I) (V : Projective A J)

include H in
theorem compatible (hu : Uᴴ * U = 1)
    (hg : h.Copies P (fun i => Slot.action U (T.U i)))
    (hh : k.Copies P (fun i => Slot.action U (V.U i))) :
    ∃ e : J ≃ I, ∀ t, ∃ c : ℂ, c ≠ 0 ∧ V.U t = c • T.U (e t) :=
  coherent H T V hu (hg.append H k) (hh.prepend H h)

include H in
theorem flat (hu : Uᴴ * U = 1)
    (hg : h.Copies P (fun i => Slot.action U (T.U i)))
    {W : Op X} (hw : k.Has P W) {R : Op A} (hd : R.PosDef) (ht : trace R = 1)
    (seen : ∀ M : Op A, trace (W * Slot.action U M) = trace (R * M)) :
    R = (Fintype.card A : ℂ)⁻¹ • (1 : Op A) :=
  T.flat hd ht (shifted H T hu (hg.append H k) (hw.prepend H h) R seen)

end Holant.Pauli.History
