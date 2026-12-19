import Holant.ChannelFlagSurveyTiles
import Holant.ChannelFlagWalkUnit

/-! The restricted pair matrix is an invariant submatrix of the full pair in the
chosen frames. Vanishing outside the marked classes justifies the restriction. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Holant.Pauli.Slot.Toral
open Matrix Channel Gauge Channel.Filtration
open scoped Classical
variable {X Y D U V : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
  {u : X → D} {v : Y → D} {s t : D}
  (e : U ≃ {x // u x = s}) (g : V ≃ {y // v y = t})
  (P : Rot X) (Q : Rot Y) (M : Matrix X Y ℂ)

omit [Fintype V] [DecidableEq U] [DecidableEq V] in
theorem left_cut (hm : Matches u v (P.val * M * Q.valᵀ))
    (x : U) (y : V) (hn : restrictPair e g (P.val * M * Q.valᵀ) x y ≠ 0) :
    M * Q.valᵀ.submatrix id (fun j => (g j).val) =
      P.valᴴ.submatrix id (fun i => (e i).val) * restrictPair e g (P.val * M * Q.valᵀ) := by
  let T := P.val * M * Q.valᵀ
  have h : P.valᴴ * T = M * Q.valᵀ := by
    unfold T
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,rot_left,Matrix.one_mul]
  have hi : Function.Injective (fun i => (e i).val) := Subtype.val_injective.comp e.injective
  ext i j
  change (M * Q.valᵀ) i (g j).val = _
  rw [← h,Matrix.mul_apply,Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective _ hi _ _ ?_ (fun _ => rfl)
  intro z hz
  apply mul_eq_zero_of_right
  by_contra hn'
  have hzs := ((hm _ _ _ _ hn' hn).mpr ((g j).property.trans (g y).property.symm)).trans
    (e x).property
  exact hz ⟨e.symm ⟨z,hzs⟩,congrArg Subtype.val (e.apply_symm_apply ⟨z,hzs⟩)⟩

omit [Fintype U] [DecidableEq U] [DecidableEq V] in
theorem right_cut (hm : Matches u v (P.val * M * Q.valᵀ))
    (x : U) (y : V) (hn : restrictPair e g (P.val * M * Q.valᵀ) x y ≠ 0) :
    Mᵀ * P.valᵀ.submatrix id (fun i => (e i).val) =
      Q.valᴴ.submatrix id (fun j => (g j).val) * (restrictPair e g (P.val * M * Q.valᵀ))ᵀ := by
  have h : Q.val * Mᵀ * P.valᵀ = (P.val * M * Q.valᵀ)ᵀ := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
  have ht : Matches v u (Q.val * Mᵀ * P.valᵀ) := by
    rw [h]
    exact fun _ _ _ _ ha hb => (hm _ _ _ _ ha hb).symm
  have he : restrictPair g e (Q.val * Mᵀ * P.valᵀ) =
      (restrictPair e g (P.val * M * Q.valᵀ))ᵀ := by rw [h]; rfl
  rw [← he]
  exact left_cut g e Q P _ ht y x (by rw [he]; exact hn)

end Holant.Pauli.Slot.Toral

namespace Holant.Pauli.Change
open Matrix Channel Gauge Channel.Filtration Ready.Retained Slot.Toral
open scoped Classical
variable {I D : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]

namespace CutProfile
variable {f : Config X → ℂ} {F : ∀ i,Rot (X i)} {u : ∀ i,X i → D}
  (T : CutProfile f F u)
  {Z : I → Type} [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]
  {l : I → D} (e : ∀ i,Z i ≃ {x // u i x = l i}) (w : Config Z)
  (hw : (productFrame F *ᵥ f) (embed e w) ≠ 0)

def column (i : I) := (F i).valᴴ.submatrix id (fun x => (e i x).val)
def row (i : I) := (F i).valᵀ.submatrix id (fun x => (e i x).val)

include hw in
theorem transfer (p : T.L) (A : Link.Map ℂ (Z (T.first p)) (Z (T.last p)))
    (he : A.val = (T.bond e p)ᵀ) :
    A.Scaled ∧
    (T.Q p.val).W * row (F := F) e (T.last p) = column (F := F) e (T.first p) * A.valᵀ ∧
    (T.Q p.val).Wᵀ * row (F := F) e (T.first p) = column (F := F) e (T.last p) * A.val := by
  have h := T.nonzero hw p
  have hm := T.matched p.val
  refine ⟨Link.Map.scaled_of_pair ((T.proportional p.val).restrict _ _ hm _ _ h) he,?_,?_⟩
  · rw [he,Matrix.transpose_transpose]
    exact left_cut _ _ _ _ _ hm _ _ h
  rw [he]
  exact right_cut _ _ _ _ _ hm _ _ h

end CutProfile
end Holant.Pauli.Change
