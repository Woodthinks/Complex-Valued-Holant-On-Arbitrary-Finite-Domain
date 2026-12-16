import Holant.CookTwoWire

/-! Disjoint union of two directed networks and its partition sum. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.TwoWire

variable {L D : Type}

def offset (m n : ℕ) : (Fin m × Bool) ⊕ (Fin n × Bool) ≃ Fin (m+n) × Bool :=
  (Equiv.sumProdDistrib _ _ _).symm.trans (finSumFinEquiv.prodCongr (Equiv.refl _))

theorem offset_left {m n : ℕ} (i : Fin m) (b : Bool) :
    offset m n (.inl (i,b)) = (finSumFinEquiv (.inl i),b) := rfl

theorem offset_right {m n : ℕ} (i : Fin n) (b : Bool) :
    offset m n (.inr (i,b)) = (finSumFinEquiv (.inr i),b) := rfl

variable (H G : TwoWire L)

abbrev union : TwoWire L where
  n := H.n + G.n
  label t := Sum.elim H.label G.label (finSumFinEquiv.symm t)
  wire :=
    let e := offset H.n G.n
    (e.symm.trans (H.wire.sumCongr G.wire)).trans e

theorem union_wire_left (i : Fin H.n) (b : Bool) :
    (union H G).wire (finSumFinEquiv (.inl i),b) =
      (finSumFinEquiv (.inl (H.wire (i,b)).1),(H.wire (i,b)).2) := by
  change (union H G).wire (offset H.n G.n (.inl (i,b))) = _
  simp only [union,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl]
  rfl

theorem union_wire_right (i : Fin G.n) (b : Bool) :
    (union H G).wire (finSumFinEquiv (.inr i),b) =
      (finSumFinEquiv (.inr (G.wire (i,b)).1),(G.wire (i,b)).2) := by
  change (union H G).wire (offset H.n G.n (.inr (i,b))) = _
  simp only [union,Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inr]
  rfl

def splitAssignment (D : Type) :
    (Fin (H.n+G.n) × Bool → D) ≃ (Fin H.n × Bool → D) × (Fin G.n × Bool → D) where
  toFun x := (fun p => x (offset H.n G.n (.inl p)),fun p => x (offset H.n G.n (.inr p)))
  invFun y s := Sum.elim y.1 y.2 ((offset H.n G.n).symm s)
  left_inv x := by
    funext s
    obtain ⟨t,rfl⟩ := (offset H.n G.n).surjective s
    cases t <;> simp
  right_inv y := by simp

theorem union_value [Fintype D] (T : L → Gate D) :
    (union H G).value T = H.value T * G.value T := by
  unfold value
  rw [← (splitAssignment H G D).symm.sum_comp,Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [← finSumFinEquiv.prod_comp,Fintype.prod_sum_type]
  simp only [union,splitAssignment,Equiv.coe_fn_symm_mk,← offset_left,← offset_right,
    Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.sumCongr_apply,Sum.map_inl,Sum.map_inr,
    Sum.elim_inl,Sum.elim_inr]

end Holant.Cook.TwoWire
