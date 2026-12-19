import Holant.ChannelFlagScanTest
import Holant.ChannelFlagScanLicense
import Holant.ClassicalLicensedCut

/-!
# Recoverability from a single retained gate
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Spectra

open Matrix Finset Holant.Pauli
open scoped Classical ComplexOrder MatrixOrder Kronecker

variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [DecidableEq X] [DecidableEq Y] [DecidableEq I] [DecidableEq J]
    {L H : Set ℂ} {n : ℕ}

open Conditional Center
variable {B : Type} [Fintype B] [DecidableEq B] {E : I → Channel.Op B}
    {R : I → Channel.Op (X × Y)} {c : ℂ}

open Holant.Cook.Directed Holant.Descent ReplayOp

variable {α D K : Type} [Field K] {v : Place K} {A : Replay.Audience α D}
  {P : Placement α D X}

omit [DecidableEq I] in
theorem Family.recoverable (h : Family n L E R) (hg : Spectra.Good (ReplayOp.Good v) (tests n L))
    (hr : ∀ W ∈ A.ctx P, ∃ (T : Replay.System α D) (Q : Placement α D (B × Y)),
      Replay.Audience.agrees P T W ∧ T.Good = ReplayOp.Good v ∧ Arithmetic T ∧
        T.Has (P.pair Q) (retain E R)) :
    Replay.Recoverable A P (retain E R) := by
  intro M c hn hc W hw
  obtain ⟨T,Q,ha,ht,hm,hh⟩ := hr W hw
  obtain ⟨hq,hk⟩ := h.cut hg hn hc
  refine ⟨T,Q,ha,?_,?_⟩
  · rw [ht]
    exact hk
  rw [hc]
  exact hm.scale (ht.symm ▸ hq) hh

omit [DecidableEq I] in
theorem Family.local_test {J : Type} {U : J → Type} {Q : ∀ j, Placement α D (U j)}
    {u : J} [Fintype (U u)] [DecidableEq (U u)] {usable : Replay.System α D → Prop}
    {R : I → Channel.Op (U u × Y)} (h : Family n L E R) (hg : Spectra.Good (ReplayOp.Good v) (tests n L))
    (hl : A.localAt Q usable)
    (hr : ∀ T, usable T → A.Input Q T → T.Good = ReplayOp.Good v ∧ Arithmetic T ∧
      ∃ V : Placement α D (B × Y), T.Has ((Q u).pair V) (retain E R)) :
    Replay.Recoverable A (Q u) (retain E R) := by
  apply h.recoverable hg
  intro W hw
  obtain ⟨T,ht,ha,hi⟩ := hl.replay u hw
  obtain ⟨he,hn,V,hv⟩ := hr T ht hi
  exact ⟨T,V,ha,he,hn,hv⟩

end Spectra
end Holant.Channel.Filtration