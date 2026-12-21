import Holant.BinaryRowTransfer

/-! Joining the column port of one diagram to the row port of another
uses a single new internal edge. Summing over its state gives matrix
multiplication, with no additional scalar factor. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Structure

private def joinPins (E H : Type) :
    ((E × Bool) ⊕ Bool) ⊕ ((H × Bool) ⊕ Bool) ≃ (Option (E ⊕ H) × Bool) ⊕ Bool where
  toFun
    | .inl (.inl (e, c)) => .inl (some (.inl e), c)
    | .inr (.inl (h, c)) => .inl (some (.inr h), c)
    | .inl (.inr false) => .inr false
    | .inl (.inr true) => .inl (none, false)
    | .inr (.inr false) => .inl (none, true)
    | .inr (.inr true) => .inr true
  invFun
    | .inl (some (.inl e), c) => .inl (.inl (e, c))
    | .inl (some (.inr h), c) => .inr (.inl (h, c))
    | .inl (none, false) => .inl (.inr true)
    | .inl (none, true) => .inr (.inr false)
    | .inr false => .inl (.inr false)
    | .inr true => .inr (.inr true)
  left_inv := by rintro ((⟨e,c⟩ | (_ | _)) | (⟨h,c⟩ | (_ | _))) <;> rfl
  right_inv := by rintro (⟨(_ | (e | h)), (_ | _)⟩ | (_ | _)) <;> rfl

private def joinStates (D E H : Type) :
    D × (E → D) × (H → D) ≃ (Option (E ⊕ H) → D) :=
  ((Equiv.refl D).prodCongr (Equiv.sumArrowEquivProdArrow E H D).symm).trans
    (Equiv.piOptionEquivProd (β := fun _ : Option (E ⊕ H) => D)).symm

variable {D : Type} {F : Alphabet D} (G H : Diagram F Bool)

private def joined :
    Wiring F.degree (Fin G.vertices ⊕ Fin H.vertices) (Option (Fin G.edges ⊕ Fin H.edges)) Bool where
  label := Sum.elim G.graph.label H.graph.label
  pin := (Equiv.sumSigmaDistrib (fun v => Fin (F.degree
    (Sum.elim G.graph.label H.graph.label v)))).trans
      ((Equiv.sumCongr G.graph.pin H.graph.pin).trans (joinPins _ _))

def serial : Diagram F Bool := Diagram.ofWiring (joined G H)

variable [Fintype D] [DecidableEq D]

theorem bend_serial : bend (serial G H) = bend G * bend H := by
  ext i j
  simp only [Matrix.mul_apply, bend, Matrix.of_apply, serial, Diagram.eval_ofWiring]
  rw [Wiring.eval, ← (joinStates D (Fin G.edges) (Fin H.edges)).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold Diagram.eval Wiring.eval
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold Wiring.term
  rw [Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun w _ => ?_
    apply congrArg (F.table (G.graph.label w))
    funext a
    unfold Wiring.port
    rw [show (joined G H).pin ⟨.inl w, a⟩ =
      joinPins _ _ (.inl (G.graph.pin ⟨w,a⟩)) from rfl]
    rcases G.graph.pin ⟨w,a⟩ with ⟨e,c⟩ | (_ | _) <;> rfl
  · refine Finset.prod_congr rfl fun w _ => ?_
    apply congrArg (F.table (H.graph.label w))
    funext a
    unfold Wiring.port
    rw [show (joined G H).pin ⟨.inr w, a⟩ =
      joinPins _ _ (.inr (H.graph.pin ⟨w,a⟩)) from rfl]
    rcases H.graph.pin ⟨w,a⟩ with ⟨e,c⟩ | (_ | _) <;> rfl

theorem ordinary_mul {M N : Matrix D D ℂ} (hM : M ∈ ordinary F) (hN : N ∈ ordinary F) :
    M * N ∈ ordinary F := by
  obtain ⟨G, rfl⟩ := hM
  obtain ⟨H, rfl⟩ := hN
  exact ⟨serial G H, bend_serial G H⟩

theorem invertibleOrdinary_mul {M N : Matrix D D ℂ}
    (hM : M ∈ invertibleOrdinary F) (hN : N ∈ invertibleOrdinary F) :
    M * N ∈ invertibleOrdinary F :=
  ⟨ordinary_mul hM.1 hN.1, by rw [Matrix.det_mul]; exact mul_ne_zero hM.2 hN.2⟩

end Holant.Structure
