import Holant.ChannelFlagFramed
import Holant.ChannelFlagFrameMatch
import Holant.ChannelFlagSpinReplay

/-! Reading the physical labels on a product of slot bases. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Profile
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {p : Σ v, I v}

namespace Diagonal
open Channel.Filtration.ReplayOp
variable [DecidableEq D] {W : N.Profile p}
    (A : W.Diagonal r) (H : Holant.Pauli.Physical S)

include H in
theorem slotFlags (j : W.J) (e : Config (W.L.T j) ↪ D) (L : D → D)
    (he : ∀ x,L (e x) = r.a p (A.label j x)) :
    Channel.Filtration.ReplayOp.Additive e L (A.mark j) := by
  obtain ⟨z,hz,hs⟩ := Slot.Toral.separator (toral (N.returnSet p) (r.Q p))
  obtain ⟨q,_,hq⟩ := (r.names.names p).factor hz
  obtain ⟨c,hc⟩ := A.decompose j H hz
  refine ⟨q,fun i => Slot.Toral.axis (A.label j) i z,c,fun x => ?_,?_⟩
  · rw [he,← hq,hc,add_comm]
  intro i x y hxy heq
  apply hxy
  apply (r.names.names p _ _).mpr
  apply hs
  rw [← sub_eq_zero,Slot.Toral.axis_diff] at heq
  exact sub_eq_zero.mp heq

variable (F : W.Frames) (hF : ∀ j,A.Admissible j (F j))

include H hF in
theorem matchAt (L : D → D) (hl : ∀ i,L (N.code p i) = r.a p i) :
    ∃ (g : (Matrix D D ℂ)ˣ) (a : W.Index ↪ D),
      Channel.Filtration.Fiber.Preserves L g ∧ Channel.Filtration.Triangular.dot g = 1 ∧
      Set.range a = Set.range (N.code p) ∧
      (∀ x : W.Index,L (a x) = r.a p (A.label x.1 x.2)) ∧
      (g.val * N.codeMatrix p * (N.rotated r.Q p)ᴴ) * basis F = inc ℂ a := by
  have he : N.codeMatrix p = inc ℂ (N.code p) := by
    ext i j
    simp only [codeMatrix,inc,Matrix.of_apply,eq_comm]
  simp only [Matrix.mul_assoc _ (N.rotated r.Q p)ᴴ,he]
  refine match_basis (N.code p) L (fun x : W.Index => r.a p (A.label x.1 x.2))
    (basisChange F r) (change_iso F r) (change_full F r) ?_
  rintro i ⟨j,a⟩ h
  rw [change_apply] at h
  rw [hl]
  exact (r.names.names p _ _).mpr (A.adapt j H (hF j) i a h)

end Diagonal
end Holant.Pauli.Sites.Profile
