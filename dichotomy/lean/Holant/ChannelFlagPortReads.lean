import Holant.ChannelFlagPortIndex
import Holant.EmpiricalSpin

/-!
# Reading an active product coordinate in the physical alphabet

Every displayed column is a coordinate vector at the port. The same
label and slot indices are used at the opposite port.
-/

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
  {p : Σ v, I v}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable [DecidableEq D] {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}

namespace Plan

structure Viewed (P : Plan pin A F) where
  U : (Σ s,I s) → Op D
  iso : ∀ q,(U q)ᴴ * U q = 1
  cols : ∀ q,U q * N.rotated r.Q q = matrixAtPort pin P.u q * N.codeMatrix q
  rename : ∀ q,Profile.PortFrame.Renaming (portAt A F pin U q)
    (portAt A F pin U (headAt pin (pin q).1))

namespace Viewed

variable {P : Plan pin A F} (B : Viewed P)

def loc (q : Σ s,I s) : (W.item q).Index ↪ D :=
  (B.rename q).index.toEmbedding.trans (P.loc (pin q).1)

theorem head (c : C) :
    B.U (headAt pin c) * Profile.basis (F (headAt pin c)) = inc ℂ (P.loc c) := by
  let q := headAt pin c
  have h := P.shows c
  change (matrixAtPort pin P.u q * N.codeMatrix q * (N.rotated r.Q q)ᴴ) *
    Profile.basis (F q) = _ at h
  rw [← B.cols,Matrix.mul_assoc (B.U q),Profile.active_rotated,← Profile.basis_proj (F q),
    Matrix.mul_assoc,Matrix.mul_assoc,Profile.basis_iso,Matrix.mul_one] at h
  exact h

theorem port (q : Σ s,I s) :
    B.U q * Profile.basis (F q) = inc ℂ (B.loc q) := by
  ext d a
  let c := (pin q).1
  let j := (B.rename q).index a
  have e : Profile.readSide (pin (headAt pin c)).2
      ((B.U (headAt pin c) * Profile.basis (F (headAt pin c))) d j) =
      Profile.readSide (pin q).2 ((B.U q * Profile.basis (F q)) d a) :=
    (B.rename q).same d a.1 a.2
  rw [show pin (headAt pin c) = (c,false) from pin.apply_symm_apply _,B.head] at e
  change (B.U q * Profile.basis (F q)) d a = inc ℂ (P.loc c) d j
  cases h : (pin q).2
  · rw [h] at e; exact e.symm
  rw [h] at e
  change inc ℂ (P.loc c) d j = star _ at e
  rw [← star_star ((B.U q * Profile.basis (F q)) d a),← e]
  exact congrFun (congrFun (inc_star (P.loc c)) j) d

end Viewed

theorem view (P : Plan pin A F) (hσ : N.σ = Many.Local.other pin)
    (he : ∀ q,N.e q = Equiv.refl D) (hd : W.Dual r A) (hf : W.Opposite F)
    (w t : ∀ s,Channel.Filtration.Local.Directions (r.localDirections s)) :
    ∃ B : Viewed P, ∀ s, Spin.M B.U s *ᵥ r.updated w t s =
      Many.Local.act pin P.u (N.pad (r.coordinatesAt w t)) s := by
  obtain ⟨U,hi,hu,hc,hx⟩ := r.spin_chart pin w t hσ he P.u P.unitary
  have h : Aligned N.sides pin := by
    intro t
    change pin (N.σ t.val) = _
    rw [hσ,Many.Local.apply_other]
    rfl
  exact ⟨⟨U,hi,hc,fun q => Profile.PortFrame.identify (portAt_head h hd hf he hu q).symm⟩,hx⟩

end Plan
end Holant.Pauli.Sites.Selection
