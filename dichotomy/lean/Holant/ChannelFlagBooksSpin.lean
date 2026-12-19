import Holant.ChannelFlagSurveyKets
import Holant.ChannelFlagSaturatedFormula

/-! The port dictionary realizes all changes of torus parameters, so a
comparison between two weights uses the same column on both sides. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable [DecidableEq D] {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}


open Channel.Filtration.Physical (Input)
open Ready.Retained Slot.Array
variable {M J : FiniteForm.Menu} {K : W.Charts M} {f : Input ℂ D I}

open Change.Torus Holant.Cartan Holant.Cartan.Network
open Channel.Filtration.Physical (kind)
open Channel.Filtration.Local (Directions)
variable {Z : Set ℂ} {n : ℕ} (w t z : ∀ v,Directions (r.localDirections v))
  (v : V) (a : W.LabelsAt v)
  (H : Holant.Pauli.Physical S)


namespace Plan.Viewed
variable {P : Plan pin A F} (B : P.Viewed)

theorem read_all :
    Spin.M B.U v *ᵥ r.updated w t v =
      Many.Local.act pin P.u (N.pad (r.coordinatesAt w t)) v := by
  have hx : kron (fun i => N.rotated r.Q ⟨v,i⟩) *ᵥ r.coordinatesAt w t v =
      r.updated w t v := by
    unfold rotated Toral.coordinatesAt Toral.updated Toral.rotatedInput
    rw [← kron_mul,← Matrix.mulVec_mulVec]
    change _ *ᵥ (kron (fun i => (System.localQ r.Q v i).val) *ᵥ _) = _
    rw [back]
    rfl
  rw [← hx,Spin.M,Matrix.mulVec_mulVec,kron_mul,local_kron,← N.code_pad,
    Matrix.mulVec_mulVec,kron_mul]
  apply congrArg (· *ᵥ r.coordinatesAt w t v)
  exact congrArg kron (funext fun i => B.cols ⟨v,i⟩)

theorem word_all (x : Config (W.Row v a)) :
    Many.Local.act pin P.u (N.pad (r.coordinatesAt w t)) v (B.word v a x) =
      ket F (r.updated w t) v a x := by
  rw [← B.read_all w t v]
  exact B.word_entry v a _ x

theorem ratio (h : Aligned N.sides pin)
    (hz : ∀ v i x,(Real.exp ((z v i).val (r.a ⟨v,i⟩ x)) : ℂ) ∈ Z)
    (x : Config (W.Row v a)) :
    ket F (r.updated w t) v a x =
      r.quarterFactor z Z v (kind pin (r.refined pin) v (B.word v a x)) *
        ket F (r.updated (fun v => r.adjust (w v) (z v)) t) v a x := by
  rw [← B.word_all w t,← B.word_all _ t]
  exact ((r.quarter_chart z w t h hz).act P.preserves) v _

end Plan.Viewed
end Holant.Pauli.Sites.Selection
