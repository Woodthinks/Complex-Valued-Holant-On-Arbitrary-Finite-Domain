import Holant.MachineFuseSpectator
import Holant.MachineFusePartner
import Holant.ClassicalGridDual

/-!
# Transport of a projective basis across an edge

Exchanging the two matrix coordinates transposes a line. The partner
placement uses the conjugated embedding, hence this transposition is
also the natural map in the two local coordinates.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli
open Matrix Channel Mixing Physical Cook.Directed Conditional Slot
open scoped Kronecker

namespace Projective
variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [AddCommGroup I]
  (T : Projective X I)

def transposed : Projective X I :=
  T.partner (W := 1) (by simp) (by simp)

theorem transposed_U (i : I) : T.transposed.U i = (T.U i)ᵀ := by
  change ((1 : Op X)ᴴ * T.U i * 1)ᵀ = _
  simp

end Projective

namespace History
variable {C D X Y A B I : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)} {h : History S} {P : Placement C D X}
  {Q : Placement C D Y} [Fintype I] {M : I → Op X}

theorem Copies.transpose (hm : h.Copies P M) :
    h.Copies P.dual (fun i => (M i)ᵀ) := by
  have hs : Placement.Order (matrices P.dual) (matrices P) (Equiv.prodComm X X) := by
    change Placement.Order (P.dual.pair P.dual.dual) (P.pair P.dual) _
    rw [double_dual]
    exact Conditional.swap _ _
  have ht := Has.move hm (hs.parallel hs)
  have he : (Register.control (outer ∘ M) (outer ∘ M)).submatrix
      ((Equiv.prodComm X X).prodCongr (Equiv.prodComm X X))
      ((Equiv.prodComm X X).prodCongr (Equiv.prodComm X X)) =
      Register.control (fun i => outer (M i)ᵀ) (fun i => outer (M i)ᵀ) := by
    ext
    simp only [Register.control,Matrix.submatrix_apply,Matrix.sum_apply]
    rfl
  rw [he] at ht
  exact ht

theorem Copies.mirror_iff {e : X ≃ Y} (he : Placement.Order P.dual Q e) :
    h.Copies Q (fun i => mirror e (M i)) ↔ h.Copies P M := by
  constructor
  · intro hm
    have ht := (hm.reorder he).transpose
    rw [double_dual] at ht
    simpa only [mirror,Matrix.submatrix_submatrix,Equiv.symm_comp_self,Matrix.submatrix_id_id,
      Matrix.transpose_transpose] using ht
  intro hm
  exact hm.transpose.reorder he.inverse

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {U : Matrix X (A × B) ℂ} {e : X ≃ Y} [AddCommGroup I]

omit [DecidableEq A] in
theorem mirror_action (U : Matrix X (A × B) ℂ) (e : X ≃ Y) (N : Op A) :
    action (Sites.reverse e U) Nᵀ = mirror e (action U N) := by
  rw [action_apply,action_apply,← Grid.reverse_expand]
  apply congrArg (Channel.expand (Sites.reverse e U))
  ext ⟨i,j⟩ ⟨a,b⟩
  simp [Matrix.one_apply,eq_comm]

theorem copies_turn (he : Placement.Order P.dual Q e) (T : Projective A I) :
    h.Copies Q (fun i => action (Sites.reverse e U) (T.transposed.U i)) ↔
      h.Copies P (fun i => action U (T.U i)) := by
  simp only [Projective.transposed_U,mirror_action]
  exact Copies.mirror_iff he

variable [Nonempty A] [Nonempty B]

theorem registered_turn (he : Placement.Order P.dual Q e) :
    h.Registered Q (Sites.reverse e U) ↔ h.Registered P U := by
  constructor
  · rintro ⟨n,g,T,size,ht⟩
    refine ⟨n,g,T.transposed,size,?_⟩
    apply (copied_iff _ _).mpr
    apply (copies_turn he T.transposed).mp
    simp only [Projective.transposed_U,Matrix.transpose_transpose]
    exact (copied_iff _ _).mp ht
  rintro ⟨n,g,T,size,ht⟩
  exact ⟨n,g,T.transposed,size,
    (copied_iff _ _).mpr ((copies_turn he T).mpr ((copied_iff _ _).mp ht))⟩

end History
end Holant.Pauli
