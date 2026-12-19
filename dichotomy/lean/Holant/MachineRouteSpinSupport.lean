import Holant.ClassicalRouteSpinPassage
import Holant.MachineRouteOffDiagonal

/-! Reachable transfer keys are supported on their actual endpoint
blocks. The regrouped partial trace of a mismatched key vanishes by
orthogonality of the full spin block projections. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.ClassicalSum.Cycle.Transition

open Matrix
open scoped Classical

variable {X K L : Type} [Fintype X] [Field K] [Field L]
  {P Q M : Matrix X X K} {T : MapOn X K} {p : Prop}

theorem Step.finish_anchor (h : Step P Q M T p) : T * Y Q = T := by
  by_cases hp : p
  · obtain ⟨N,e,rfl⟩ := h.pure hp
    rw [C_mul_C,e.onQ',e.onQ]
  · rw [h.product hp]
    exact Z_mul_C P Q Q Q Q ⟨h.finish.square,h.finish.square,h.finish.square,h.finish.square⟩ h.finish

theorem Step.cut_support (h : Step P Q M T p) (E F : Matrix X X K)
    (e₁ : E * P = P) (e₂ : P * E = P) (f₁ : F * Q = Q) (f₂ : Q * F = Q) :
    Y E * T * Y F = T := by
  have a : Y E * Y P = Y P := by rw [C_mul_C,e₁,e₂]
  have b : Y Q * Y F = Y Q := by rw [C_mul_C,f₁,f₂]
  calc
    _ = Y E * (Y P * T) * Y F := by rw [h.anchor]
    _ = Y E * (Y P * (T * Y Q)) * Y F := by rw [h.finish_anchor]
    _ = (Y E * Y P) * T * (Y Q * Y F) := by simp only [Matrix.mul_assoc]
    _ = T := by rw [a,b,h.anchor,h.finish_anchor]

omit [Fintype X] in
theorem conjugation_map (j : K →+* L) (A B : Matrix X X K) : (C A B).map j = C (A.map j) (B.map j) := by
  ext i k
  exact map_mul j _ _

theorem reset_map (j : K →+* L) (A B : Matrix X X K) : (Z A B).map j = Z (A.map j) (B.map j) := by
  ext i k
  simp only [Z,Matrix.map_apply,Matrix.of_apply,map_mul,map_inv₀,AddMonoidHom.map_trace]

theorem Step.map_field (h : Step P Q M T p) (j : K →+* L) :
    Step (P.map j) (Q.map j) (M.map j) (T.map j) p := by
  have supports {A : Matrix X X K} (h : Support A) : Support (A.map j) := by
    refine ⟨by rw [← Matrix.map_mul,h.square],?_⟩
    rw [← AddMonoidHom.map_trace j]
    exact fun e => h.unit (j.injective (e.trans (map_zero j).symm))
  refine ⟨supports h.start,supports h.finish,?_,?_⟩
  · intro hp
    obtain ⟨N,e,rfl⟩ := h.pure hp
    refine ⟨N.map j,⟨?_,?_,?_,?_⟩,conjugation_map j M N⟩
    · rw [← Matrix.map_mul,e.right]
    · rw [← Matrix.map_mul,e.left]
    · rw [← Matrix.map_mul,e.onP]
    · rw [← Matrix.map_mul,e.onQ]
  · intro hn
    rw [h.product hn,reset_map]

end Holant.ClassicalSum.Cycle.Transition

namespace Holant.Oracle.Chart.Transfer

open Matrix ClassicalSum.Cycle ClassicalSum.Cycle.Transition

variable {X K : Type} [Fintype X] [Field K]

theorem regrouped_trace_of_orthogonal_blocks {P Q M : Matrix (X × X) (X × X) K}
    {T : MapOn (X × X) K} {p : Prop} (h : Step P Q M T p)
    (E F : Matrix X X K) (orth : F * E = 0)
    (e₁ : Y E * P = P) (e₂ : P * Y E = P) (f₁ : Y F * Q = Q) (f₂ : Q * Y F = Q) :
    partialTrace (regroupMap T) = 0 := by
  have cut := h.cut_support (Y E) (Y F) e₁ e₂ f₁ f₂
  have zero := regroup_partialTrace_off_diagonal E E F F orth T
  change partialTrace (regroupMap (Y (Y E) * T * Y (Y F))) = 0 at zero
  rwa [cut] at zero

end Holant.Oracle.Chart.Transfer

namespace Holant.Pauli.Route.SpinPassage

open Matrix Channel Cook.Directed ClassicalSum.Family ClassicalSum.Cycle ClassicalSum.Cycle.Transition
  Oracle.Transfer Oracle.Chart.Transfer
open scoped Classical

variable {α D X Y Ω O K L : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)} [CommRing O] [Field K] [DecidableEq K] [Field L]
  [Fintype Ω] [DecidableEq Ω] {b d n : ℕ}
  {A : Oracle.Transfer.Visits X b d ℂ n} {B : Oracle.Transfer.Visits Y b d K n}
  (P : SpinPassage S Ω L A B) {e : Fin d ≃ Ω × Ω}
  {φ : O →+* ℂ} {ρ : O →+* L} {j : K →+* L} {hφ : Function.Injective φ}

local notation "Pass" => P.passage e φ ρ j hφ

structure SpinBlocks (e : Fin d ≃ Ω × Ω) (j : K →+* L) where
  spin : Fin b → Matrix Ω Ω L
  left : ∀ i, Transition.Y (spin i) * ((P.model.E 0 i).submatrix e.symm e.symm).map j =
    ((P.model.E 0 i).submatrix e.symm e.symm).map j
  right : ∀ i, ((P.model.E 0 i).submatrix e.symm e.symm).map j * Transition.Y (spin i) =
    ((P.model.E 0 i).submatrix e.symm e.symm).map j
  orth : ∀ i k, i ≠ k → spin i * spin k = 0

theorem terminal_mismatch (H : Physical S) (m : (Pass).Local) (ending : (Pass).Closed) (spin : P.SpinBlocks e j)
    (a : A.schedule.Label (Fin.last _))
    (hne : (Passage.lastLabel m H a).1 ≠ (Passage.lastLabel m H a).2.1) :
    partialTrace (regroupMap ((P.returnTransfer H m a).map j)) = 0 := by
  let r := Passage.lastLabel m H a
  have path : B.schedule.Reaches (Fin.last _) r := (m.forward.linked (m.reverse H) (Fin.last _) a).2.1
  obtain ⟨M,p,h⟩ := P.model.product path
  have equal : P.model.E (Fin.last _) = P.model.E 0 := ending.blocks
  change Step (P.model.E 0 r.1) (P.model.E (Fin.last _) r.2.1) M r.2.2 p at h
  rw [equal] at h
  have step := (Route.step_reindex e.symm h).map_field j
  exact regrouped_trace_of_orthogonal_blocks step (spin.spin r.1) (spin.spin r.2.1)
    (spin.orth _ _ (Ne.symm hne)) (spin.left _) (spin.right _) (spin.left _) (spin.right _)

def TerminalModel.ofSpinBlocks (H : Physical S) (m : (Pass).Local) (ending : (Pass).Closed)
    (spin : P.SpinBlocks e j) (closed : ∀ a : A.schedule.Label (Fin.last _),
      (Passage.lastLabel m H a).1 = (Passage.lastLabel m H a).2.1 →
        ClosedNativeReturn ((P.returnTransfer H m a).map j)) : P.TerminalModel H m where
  closed := closed
  mismatch := P.terminal_mismatch H m ending spin

end Holant.Pauli.Route.SpinPassage
