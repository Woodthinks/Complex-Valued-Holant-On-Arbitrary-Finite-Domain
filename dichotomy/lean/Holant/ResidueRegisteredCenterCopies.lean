import Holant.ClassicalUniformCenterScalarCopy
import Holant.ClassicalUniformCenterPacketCopy

/-! A common control may select Pauli packets of different sizes and
singletons. Only the displayed lines are numbered. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel Cook.Directed Conditional Slot.Hilbert
open scoped Classical MatrixOrder ComplexOrder

variable {X A B I T : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B] [Fintype I]

structure Produces (guard : Op (X × X)) (line : I → Op (X × X))
    (M : Op ((X × X) × (X × X))) : Prop where
  trace : ∀ i,Matrix.trace (line i) = 1
  rank : ∀ i,∃ (v : (X × X) → ℂ) (c : ℂ),star c = c ∧ line i = c • Matrix.vecMulVec v (star v)
  comparison : ∃ c : ℂ,c ≠ 0 ∧ Channel.paired guard guard * lineWeave M *
    Channel.paired guard guard = c • ∑ i,Channel.outer (line i)

omit [DecidableEq X] in
theorem Produces.packet [Fintype T] [AddCommGroup T] [DecidableEq T]
    (U : Matrix X (A × B) ℂ) (iso : Uᴴ * U = 1) (τ : Projective A T) (e : I ≃ T) :
    Produces (space U) (packetLine U τ ∘ e) (∑ i,Channel.outer (packetLine U τ i)) := by
  refine ⟨fun i => packetLine_trace U τ iso (e i),fun i => packetLine_rankOne U τ (e i),?_⟩
  refine ⟨_,completeWeaveWeight_ne (A := A) (B := B) (I := T),?_⟩
  rw [guarded_complete_packet U τ iso]
  exact congrArg (_ • ·) (e.sum_comp (fun j => Channel.outer (packetLine U τ j))).symm

theorem Produces.singleton (U : Matrix X (A × B) ℂ) (iso : Uᴴ * U = 1)
    (e : I ≃ Unit) (c : ℂ) (live : c ≠ 0) :
    Produces (space U) (fun _ : I => identityLine U) (c • Channel.outer (space U)) := by
  refine ⟨fun _ => identityLine_trace U iso,fun _ => identityLine_rankOne U iso,?_⟩
  refine ⟨_,identityWeaveWeight_ne (A := A) (B := B) live,?_⟩
  rw [guarded_scalar_identity U iso c]
  simp [Fintype.card_congr e]

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}

theorem Produces.control (H : Physical S) (h : History S) (P : Placement C D X)
    {J : h.J → Type} [∀ i,Fintype (J i)] [∀ i,DecidableEq (J i)]
    (line : ∀ i,J i → Op (X × X)) (guard : h.J → Op (X × X))
    (M : h.J → Op ((X × X) × (X × X)))
    (positive : ∀ i,(M i).PosSemidef)
    (available : h.Controls (Physical.matrices (Physical.matrices P)) M)
    (sector : h.Controls (Physical.matrices P) guard)
    (herm : ∀ i,(guard i)ᴴ = guard i)
    (sectors : ∀ i,Sectors (line i))
    (produces : ∀ i,Produces (guard i) (line i) (M i)) :
    h.Controls ((Physical.matrices P).pair (Physical.matrices P)) (fun i =>
      Register.control (line i) (line i)) := by
  choose c live eq using fun i => (produces i).comparison
  exact History.controls_guarded_weave_copy H h P line guard M positive available sector herm
    sectors (fun i => (produces i).trace) (fun i => (produces i).rank) c live eq

end Holant.Pauli.UniformCenter
