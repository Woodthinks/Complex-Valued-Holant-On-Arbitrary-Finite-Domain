import Holant.ClassicalLiftTensor

/-!
# Reading a single position on the second output
-/

set_option autoImplicit false
set_option maxHeartbeats 1550000
noncomputable section

namespace Holant.Pauli
namespace Slot.Spread

open Matrix Channel Change
open scoped Kronecker Classical MatrixOrder ComplexOrder

variable {I X Y C : Type} [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]
  {T : I → Type} [∀ i, Nonempty (T i)] [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
  (V : Matrix Y (Config T) ℂ) (i j : I)

omit [∀ i, DecidableEq (T i)] [∀ i, Fintype (T i)] in
theorem single_view :
    (rightView V {j}).submatrix id
      (((Bundle.one T j).equiv (Bundle.view T {j})).prodCongr (Equiv.refl _)) =
        Slot.chart V j := by
  ext y x
  obtain ⟨a,rfl⟩ := (separate T j).surjective x
  let e := (Bundle.one T j).equiv (Bundle.view T {j})
  have g : (e.prodCongr (Equiv.refl _)) (separate T j a) = splitView T {j} a :=
    Prod.ext ((Bundle.one T j).equiv_read _ a) rfl
  rw [Matrix.submatrix_apply,g,rightView,Matrix.submatrix_apply,Equiv.symm_apply_apply,
    Slot.chart,Matrix.submatrix_apply,Equiv.symm_apply_apply]
  rfl

theorem single_expose (U : Matrix X (T i × C) ℂ) (f : Config T → ℂ)
    (h : i ∉ ({j} : Finset I)) :
    expose U (rightView V {j}) (reduced f ((Bundle.view T {j}).add i h)) =
      expose U (Slot.chart V j) (reduced f ((Bundle.one T j).add i h)) := by
  rw [expose_reindex _ _ ((Bundle.one T j).equiv (Bundle.view T {j})),single_view]
  congr 1
  symm
  ext x y
  apply reduced_map
  exact fun a => Prod.ext rfl ((Bundle.one T j).equiv_read _ a)

end Slot.Spread

end Holant.Pauli

