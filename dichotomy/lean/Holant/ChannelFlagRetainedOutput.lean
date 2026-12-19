import Holant.ChannelFlagRetainedInput

/-! The pair maps and dual factors of one occupied mark slice. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Change
open Matrix Finset Channel Gauge Channel.Filtration
open Ready.Retained Slot.Toral
open scoped Classical
variable {I D : Type} [Fintype I] [DecidableEq I] {X : I → Type}
    [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]


namespace CutProfile
variable {f : Config X → ℂ} {F : ∀ i,Rot (X i)} {u : ∀ i,X i → D}
  (T : CutProfile f F u)


variable {Z : I → Type} [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)]
    {l : I → D} (e : ∀ i,Z i ≃ {x // u i x = l i}) (w : Config Z)


abbrev embed (e : ∀ i,Z i ≃ {x // u i x = l i}) (w : Config Z) : Config X :=
  fun i => (e i (w i)).val

def coord (i : T.U) : T.X₀ i ≃ Z i.val where
  toFun x := (e i.val).symm ⟨x,(T.constant i x _).trans (e i.val (w i.val)).property⟩
  invFun y := (e i.val y).val
  left_inv _x := congrArg Subtype.val ((e i.val).apply_symm_apply _)
  right_inv y := (e i.val).symm_apply_apply y

abbrev ket (x : Config (fun i : T.U => Z i.val)) : ℂ :=
  T.residual (fun i => (e i.val (x i)).val)

include w in
theorem flat_ket : Rigid.Uniform (X := fun i : T.U => Z i.val) (T.ket e) (star (T.ket e)) := by
  have hs (x : Config T.X₀) : T.ket e (Equiv.piCongrRight (T.coord e w) x) = T.residual x := by
    apply congrArg T.residual
    funext i
    exact (T.coord e w i).symm_apply_apply (x i)
  exact T.uniform.relabel (T.coord e w) hs (fun x => congrArg star (hs x))

abbrev bond (p : T.L) := restrictPair (e (T.first p)) (e (T.last p)) (T.pair p)

theorem maps (hw : (productFrame F *ᵥ f) (embed e w) ≠ 0) (p : T.L) :
    ∃ A B : Link.Map ℂ (Z (T.first p)) (Z (T.last p)),
      A.val = (T.bond e p)ᵀ ∧ B.val = (T.bond e p)ᴴ ∧ Link.DualPair A B :=
  ((T.proportional p.val).restrict (e (T.first p)) (e (T.last p))
    (T.matched p.val) (w (T.first p)) (w (T.last p)) (T.nonzero hw p)).pair

omit [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] in
theorem product (x : Config Z) :
    (productFrame F *ᵥ f) (embed e x) =
      T.ket e (fun i => x i.val) * ∏ p : T.L,T.bond e p (x (T.first p)) (x (T.last p)) :=
  T.factor (embed e x)

end CutProfile
end Holant.Pauli.Change
