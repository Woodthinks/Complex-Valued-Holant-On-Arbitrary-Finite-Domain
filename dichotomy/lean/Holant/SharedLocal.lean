import Holant.SharedPush
import Holant.SharedMoves

/-! The push across two positions is a Hermitian action that can also be
performed on the source. All Schmidt spectators are retained. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I X Y Z : Type} [Fintype I] [DecidableEq I]
    {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    {s t u : Finset I} [Fintype X] [Fintype Y] [Fintype Z]

variable (A : Bundle B s X) (J : Bundle B t Y) (hd : Disjoint s t)
    (hu : u = s ∪ t) (f : Config B → ℂ)

def slices (A : Bundle B s X) (J : Bundle B t Y) (hd : Disjoint s t)
    (hu : u = s ∪ t) (f : Config B → ℂ) (z : Slice B uᶜ) : Matrix X Y ℂ :=
  Matrix.of fun x y => unfoldAt f (A.pair J hd hu) (view B uᶜ) rfl (x,y) z

omit [Fintype X] [Fintype Y] in
theorem slices_choi : choi (slices A J hd hu f) = reduced f (A.pair J hd hu) := rfl

variable [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] in
theorem slices_slot_left (M : Op X) (z : Slice B uᶜ) :
    slices A J hd hu (slot A M f) z = M * slices A J hd hu f z := by
  rw [← slot_left A J f hd hu M]
  ext x y
  simp [slices,unfold_slot,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

omit [DecidableEq Y] in
theorem slices_slot_right (N : Op Y) (z : Slice B uᶜ) :
    slices A J hd hu (slot J N f) z = slices A J hd hu f z * Nᵀ := by
  rw [← slot_right A J f hd hu N]
  ext x y
  simp [slices,unfold_slot,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,mul_comm]

theorem push_matches (ha : (reduced f A).PosDef) (hj : (reduced f J).PosDef)
    (hm : Matched (reduced f (A.pair J hd hu)))
    {N : Op Y} (hn : N.IsHermitian) (hc : Commute N (reduced f J)) :
    let M := push (reduced f (A.pair J hd hu)) N
    M.IsHermitian ∧ ∃ T : Op Y, T.IsHermitian ∧ slot A M f = slot J T f := by
  let V := slices A J hd hu f
  have hl : sigma V = reduced f A := by
    rw [sigma,← left_choi,slices_choi,reduced_left]
  have hr : sigma (adj V) = (reduced f J)ᵀ := by
    rw [sigma,← right_choi,slices_choi,reduced_right]
  have hs : Supported V := ⟨hr.symm ▸ hj.transpose,hl.symm ▸ ha⟩
  have hn' : Commute Nᵀ (sigma (adj V)) := by
    rw [hr,Commute,SemiconjBy,← Matrix.transpose_mul,← Matrix.transpose_mul,hc.eq]
  have hm' : Matched (choi V) := hm
  obtain ⟨hh,he,T,ht,htv⟩ := hm'.moves hs hn.transpose hn'
  have hp : push (reduced f (A.pair J hd hu)) N = phi V Nᵀ := by
    apply ha.isUnit.mul_right_cancel
    nth_rw 1 [← reduced_left f A J hd hu]
    rw [push_left (by rwa [reduced_left]),← hl,he,← contraction_choi]
    rfl
  rw [hp]
  refine ⟨hh,Tᵀ,ht.transpose,?_⟩
  apply unfold_injective (A.pair J hd hu) (view B uᶜ) rfl
  ext ⟨x,y⟩ z
  change slices A J hd hu (slot A (phi V Nᵀ) f) z x y = slices A J hd hu (slot J Tᵀ f) z x y
  rw [slices_slot_left,slices_slot_right,Matrix.transpose_transpose]
  exact congrArg (fun D : Matrix X Y ℂ => D x y) (htv z)

end Holant.Pauli.Change
