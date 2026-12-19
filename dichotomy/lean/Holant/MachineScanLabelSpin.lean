import Holant.MachineScanLocalFrames
import Holant.MachineScanFlatten
import Holant.ChannelFlagSpin

/-! A label support can be computed from the primal flattening in the
chosen chart. The spectrum and support certificate stay in the
geometric coordinates in which the scan was defined. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Oracle.Chart.Images
open Matrix Channel Pauli Descent Transfer Channel.Filtration Channel.Filtration.ReplayOp
open scoped Classical Kronecker

variable {X A B K : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Field K] {v : Place K}
  {f g : X → v.A} {x : X → ℂ} {E : Channel.Op X} {T : Matrix X X K}

theorem project_range_in_view (w : X ≃ A × B) (e : Eᴴ = E)
    (u : View ℂ X) (a : View ℂ A) (b : View ℂ B) (hu : u.Isometry) (ha : a.Isometry) (hb : b.Isometry)
    (split : u.g.val.submatrix w.symm w.symm = a.g.val ⊗ₖ b.g.val)
    (t : Along v (Controlled.conj u.g E) T)
    (hf : v.A.subtype ∘ f = u.g.val *ᵥ x) (hg : v.A.subtype ∘ g = star (u.g.val *ᵥ x))
    (reg : Replay.regular (Good v) (flat w (E *ᵥ x) * (flat w (E *ᵥ x))ᴴ))
    {M : Channel.Op A} (hM : SupportOf (flat w (E *ᵥ x) * (flat w (E *ᵥ x))ᴴ) M) :
    ∃ N, Along v (Controlled.conj a.g M) N ∧ Range (flat w (T *ᵥ (v.reduce ∘ f))) N := by
  let y := u.g.val *ᵥ x
  let C := Controlled.conj u.g E
  have cov : C *ᵥ y = u.g.val *ᵥ (E *ᵥ x) := by
    change (u.g.val * E * u.g.inv) *ᵥ (u.g.val *ᵥ x) = u.g.val *ᵥ (E *ᵥ x)
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc _ u.g.inv,u.g.inv_val,Matrix.mul_one,Matrix.mulVec_mulVec]
  have newFlat : flat w (C *ᵥ y) = a.g.val * flat w (E *ᵥ x) * b.g.valᵀ := by
    rw [cov]
    exact BasisMap.flat_push (u := BasisMap.fromUnit u.g) (a := BasisMap.fromUnit a.g)
      (n := BasisMap.fromUnit b.g) split (E *ᵥ x)
  have hright : b.g.valᵀ * b.g.valᵀᴴ = 1 := by
    have transpose : b.g.valᵀᴴ = b.g.valᴴᵀ := by ext; simp
    rw [transpose,← Matrix.transpose_mul,hb.mul,Matrix.transpose_one]
  have gram : flat w (C *ᵥ y) * (flat w (C *ᵥ y))ᴴ =
      Controlled.conj a.g (flat w (E *ᵥ x) * (flat w (E *ᵥ x))ᴴ) := by
    rw [newFlat,ha.change,expand,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul]
    calc
      _ = a.g.val * flat w (E *ᵥ x) * ((b.g.valᵀ * b.g.valᵀᴴ) * ((flat w (E *ᵥ x))ᴴ * a.g.valᴴ)) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hright,Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have herm : Cᴴ = C := by
    change (Controlled.conj u.g E)ᴴ = Controlled.conj u.g E
    rw [hu.change,expand,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,e,Matrix.mul_assoc]
  apply project_range w herm t hf hg
  · rw [gram]
    exact regular_change a reg
  · rw [gram]
    exact ha.supp hM

end Holant.Oracle.Chart.Images
