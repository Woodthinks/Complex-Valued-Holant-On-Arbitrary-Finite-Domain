import Holant.ScalarCoverSlotReindex

/-! Compare slot matrices through their two actual ordinals. The
codomain of the array is fixed even when slot dimensions vary. -/
set_option autoImplicit false
set_option maxHeartbeats 380000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix
open scoped Classical

variable {A B C D K : Type} [Field K] (r : A → ℕ) (s : B → ℕ)

def slotArray (M : Matrix (A × A) (B × B) K) (i j : ℕ × ℕ) : K :=
  if h : ∃ a : (A × A) × (B × B),
      (r a.1.1,r a.1.2) = i ∧ (s a.2.1,s a.2.2) = j then
    M h.choose.1 h.choose.2 else 0

theorem slotArray_at (M : Matrix (A × A) (B × B) K)
    (hr : Function.Injective r) (hs : Function.Injective s) (a : A × A) (b : B × B) :
    slotArray r s M (r a.1,r a.2) (s b.1,s b.2) = M a b := by
  unfold slotArray
  split
  next h =>
    obtain ⟨x,y⟩ := h.choose_spec
    have l : h.choose.1 = a := Prod.ext (hr (congrArg Prod.fst x)) (hr (congrArg Prod.snd x))
    have t : h.choose.2 = b := Prod.ext (hs (congrArg Prod.fst y)) (hs (congrArg Prod.snd y))
    rw [l,t]
  next off => exact False.elim (off ⟨(a,b),rfl,rfl⟩)

theorem slotArray_submatrix [Fintype D] (U : Matrix (A × A) D K) (V : Matrix D (B × B) K)
    (hr : Function.Injective r) (hs : Function.Injective s)
    (l : C ≃ A) (t : C ≃ B) (count : C → ℕ)
    (left : ∀ c,count c = r (l c)) (right : ∀ c,count c = s (t c)) (a b : C × C) :
    slotArray r s (U * V) (count a.1,count a.2) (count b.1,count b.2) =
      (U.submatrix (l.prodCongr l) id * V.submatrix id (t.prodCongr t)) a b := by
  rw [left a.1,left a.2,right b.1,right b.2]
  exact slotArray_at r s (U * V) hr hs (l.prodCongr l a) (t.prodCongr t b)

theorem slotArray_transport {m : ℕ} (X Y : Matrix C C K)
    (e : C ≃ Fin m) (side : Bool) (Z : ℕ × ℕ → ℕ × ℕ → K)
    (hit : ∀ a b : C × C,
      Z ((e a.1).val,(e a.2).val) ((e b.1).val,(e b.2).val) =
        stack (if side then Yᵀ else X) (if side then Xᵀ else Y) a b) :
    let S := X.submatrix e.symm e.symm
    let T := Y.submatrix e.symm e.symm
    (if side then stack Tᵀ Sᵀ else stack S T) =
      Matrix.of (fun a b => Z (a.1.val,a.2.val) (b.1.val,b.2.val)) := by
  dsimp only
  ext a b
  have read := hit (e.symm a.1,e.symm a.2) (e.symm b.1,e.symm b.2)
  simp only [Equiv.apply_symm_apply] at read
  cases side <;> exact read.symm

end Holant.Oracle.Chart.JointFrame
