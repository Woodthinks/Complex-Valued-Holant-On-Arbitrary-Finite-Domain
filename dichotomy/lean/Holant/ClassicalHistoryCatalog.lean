import Holant.MachineFuseLift
import Holant.ClassicalDistinct
import Holant.ClassicalLineRead
import Holant.ClassicalPull

/-! A positive projection witnessed in one history can be retained as an
entry of an unconditional physical catalogue, together with its relation
to the original history register. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {C D X : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {G : Bundle C} {S : Set (Gate G D)} {P : Placement C D X}
  {h : History S} {M : Op X} (H : Physical S)

def historyCatalog (h : History S) : Display.Catalog S (fun _ : Unit => h.J) where
  A _ := h.A
  finite _ := inferInstance
  decide _ := inferInstance
  occupied _ := by
    classical
    by_contra empty
    let _ : IsEmpty h.A := not_nonempty_iff.mp empty
    apply h.code.sectors.live h.val
    ext x y
    exact isEmptyElim x
  P _ := h.P
  E _ := h.E
  code _ := h.code

include H in
theorem projection_catalog (seen : h.Has P M) (positive : M.PosSemidef)
    (idem : M * M = M) (live : M ≠ 0) :
    ∃ Z : h.J → Op X,
      Display.Code S P (named Z) ∧
      (h.P.pair P).Allows S (Reader.controlled h.E (named Z) (relation Z)) ∧
      ∃ name : Name Z,named Z name = M := by
  obtain ⟨W,gate,entry⟩ := seen
  have product := gate.mul (gate.adjoint H.adjoint)
  rw [Register.control_adj _ _ h.code.sectors.adj,h.code.sectors.mul] at product
  let hp (i : h.J) : (W i * (W i)ᴴ).PosSemidef := Matrix.posSemidef_self_mul_conjTranspose _
  obtain ⟨copied,relation⟩ := Conditional.copy_supports H h.code.sectors hp product
  let Z (i : h.J) := powerAt (hp i) 0
  have chosen : Z h.val = M := by
    have eq : W h.val * (W h.val)ᴴ = M := by
      rw [entry,positive.isHermitian.eq,idem]
    have support : SupportOf (W h.val * (W h.val)ᴴ) M := by
      rw [eq]
      exact ⟨positive.isHermitian.eq,idem,fun _ hz => hz⟩
    exact (support.eq_powerAt (hp h.val)).symm
  let name : Name Z := ⟨⟨M,⟨h.val,chosen⟩⟩,live⟩
  exact ⟨Z,⟨copied.sectors,copied.equality⟩,relation,name,rfl⟩

end Holant.Pauli.History

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional Slot Slot.Hilbert
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {C D X A B I : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype I] [AddCommGroup I] {G : Bundle C} {S : Set (Gate G D)}
  {P : Placement C D X} {h : History S} (H : Physical S)
  (U : Matrix X (A × B) ℂ) (T : Projective A I)

theorem packet_copy_live : Register.control T.lineProjector T.lineProjector ≠ 0 := by
  let R := T.line_resolution
  have sectors : Sectors T.lineProjector := ⟨R.adj,R.idem,R.orth,R.nz⟩
  have card : 0 < Fintype.card I := by rw [T.cardinality]; positivity
  let i : I := Classical.choice (Fintype.card_pos_iff.mp card)
  have positive : 0 < trace (Register.control T.lineProjector T.lineProjector) := by
    rw [Register.control,Matrix.trace_sum]
    exact Finset.sum_pos' (fun j _ => (sectors.square.strict j).le)
      ⟨i,Finset.mem_univ _,sectors.square.strict i⟩
  intro zero
  rw [zero,Matrix.trace_zero] at positive
  exact lt_irrefl _ positive

include H in
theorem Copies.projection_catalog (isoU : Uᴴ * U = 1)
    (copies : h.Copies P (fun i => action U (T.U i))) :
    ∃ Z : h.J → Op ((X × X) × (X × X)),
      Display.Code S ((Physical.matrices P).pair (Physical.matrices P)) (named Z) ∧
      (h.P.pair ((Physical.matrices P).pair (Physical.matrices P))).Allows S
        (Reader.controlled h.E (named Z) (relation Z)) ∧
      ∃ name : Name Z,named Z name =
        expand (lift U ⊗ₖ lift U) (Register.control T.lineProjector T.lineProjector) := by
  let R := T.line_resolution
  have sectors : Sectors T.lineProjector := ⟨R.adj,R.idem,R.orth,R.nz⟩
  let copy := Register.control T.lineProjector T.lineProjector
  have positive : copy.PosSemidef := sectors.positive_control (fun i => sectors.positive i)
  have idempotent : copy * copy = copy := by
    unfold copy
    rw [sectors.mul]
    simp only [sectors.idem]
  have isometry := pair_iso (U := U) (V := U) isoU isoU
  have liftedLive : expand (lift U ⊗ₖ lift U) copy ≠ 0 := by
    intro eq
    apply packet_copy_live T
    have pull := congrArg (expand (lift U ⊗ₖ lift U)ᴴ) eq
    rw [expand_pull isometry] at pull
    simpa [copy,Channel.expand] using pull
  exact h.projection_catalog H ((copied_iff U T).mpr copies)
    (expand_pos _ positive) (by rw [expand_mul isometry,idempotent]) liftedLive

end Holant.Pauli.History
