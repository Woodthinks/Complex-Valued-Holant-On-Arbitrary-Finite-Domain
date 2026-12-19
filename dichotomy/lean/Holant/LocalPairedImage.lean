import Holant.ChannelFlagPack
import Holant.PackedPairedSupport
import Holant.PairedImage

/-! Comparison of packed supports with the individual local tables. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Physical
open Matrix Finset
open scoped Classical

variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] [Fintype W] [Fintype C] [DecidableEq C]
  (pin : (Σ v, I v) ≃ C × Bool)

/-- Columns are padded by the assignment at the selected port. -/
def localFlatten (f : Input K D I) (v : W) (i : I v) : Matrix D (I v → D) K :=
  Matrix.of fun d z => f v (Function.update z i d)

omit [Field K] [Fintype C] [Fintype W] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] in
private theorem layout_replace (x : Packed.Word C D) (v : W) (i : I v) (d : D) :
    layout pin D (Function.update x (pin ⟨v,i⟩) d) v =
      Function.update (layout pin D x v) i d := by
  funext j
  by_cases h : j = i
  · subst j
    simp [layout]
  · have h' : pin ⟨v,j⟩ ≠ pin ⟨v,i⟩ := fun e => h (by simpa using pin.injective e)
    simp [layout, Function.update_of_ne, h, h']

omit [Field K] [Fintype C] [Fintype W] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] in
private theorem layout_replace_other (x : Packed.Word C D) {v w : W} (h : w ≠ v) (i : I v) (d : D) :
    layout pin D (Function.update x (pin ⟨v,i⟩) d) w = layout pin D x w := by
  funext j
  have h' : pin ⟨w,j⟩ ≠ pin ⟨v,i⟩ := fun e => h (congrArg Sigma.fst (pin.injective e))
  simp [layout, Function.update_of_ne, h']

omit [Fintype C] [Fintype D] [DecidableEq D] [∀ v, Fintype (I v)] in
private theorem flatten_pack_col (f : Input K D I) (v : W) (i : I v) (x : Packed.Word C D) :
    (Packed.flatten (pin ⟨v,i⟩) (pack pin f)).col ((Packed.cut (pin ⟨v,i⟩) x).2) =
      (∏ w ∈ univ.erase v, f w (layout pin D x w)) • (localFlatten f v i).col (layout pin D x v) := by
  funext d
  let a := pin ⟨v,i⟩
  have e : (Packed.cut a).symm (d,(Packed.cut a x).2) = Function.update x a d := by
    funext j
    by_cases h : j = a
    · subst j
      simp [Packed.cut]
    · simp [Packed.cut, Function.update_of_ne, h]
  change pack pin f ((Packed.cut a).symm (d,(Packed.cut a x).2)) = _
  rw [e, pack, ← Finset.prod_erase_mul _ _ (Finset.mem_univ v), layout_replace pin]
  change _ = _ * f v (Function.update (layout pin D x v) i d)
  congr 1
  exact prod_congr rfl fun w hw => by rw [layout_replace_other pin x (Finset.mem_erase.mp hw).1]

omit [DecidableEq D] in
/-- In a nonzero packed product, the packed image at any incidence is
exactly the image of the local table at that port. -/
theorem flatten_pack_range [Nonempty D] {f : Input K D I} (h : pack pin f ≠ 0) (v : W) (i : I v) :
    (Packed.flatten (pin ⟨v,i⟩) (pack pin f)).mulVecLin.range =
      (localFlatten f v i).mulVecLin.range := by
  classical
  let a := pin ⟨v,i⟩
  let U := Packed.flatten a (pack pin f)
  let V := localFlatten f v i
  change U.mulVecLin.range = V.mulVecLin.range
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    let x := (Packed.cut a).symm (Classical.choice ‹Nonempty D›,z)
    have e : (Packed.cut a x).2 = z := congrArg Prod.snd ((Packed.cut a).apply_symm_apply _)
    rw [← e]
    exact (flatten_pack_col pin f v i x).symm ▸
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨layout pin D x v,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨z,rfl⟩
    obtain ⟨x₀,h₀⟩ := Function.ne_iff.mp h
    let x := (layout pin D).symm (Function.update (layout pin D x₀) v z)
    have hl : layout pin D x v = z := by
      rw [(layout pin D).apply_symm_apply, Function.update_self]
    have he (w : W) (hw : w ∈ univ.erase v) : layout pin D x w = layout pin D x₀ w := by
      rw [(layout pin D).apply_symm_apply, Function.update_of_ne (Finset.mem_erase.mp hw).1]
    let s := ∏ w ∈ univ.erase v, f w (layout pin D x w)
    have hs : s ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro w hw e
      rw [he w hw] at e
      exact h₀ (Finset.prod_eq_zero (Finset.mem_univ w) e)
    have hc : U.col ((Packed.cut a x).2) = s • V.col z := by
      simpa only [hl] using flatten_pack_col pin f v i x
    have hm := Submodule.smul_mem (Submodule.span K (Set.range U.col)) s⁻¹
      (Submodule.subset_span ⟨(Packed.cut a x).2,rfl⟩)
    rwa [hc, smul_smul, inv_mul_cancel₀ hs, one_smul] at hm

end Holant.Channel.Filtration.Physical
