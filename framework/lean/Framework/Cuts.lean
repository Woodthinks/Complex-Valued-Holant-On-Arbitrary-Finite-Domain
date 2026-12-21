import Holant.BinaryRows
import Framework.Spectral

/-!
# Ordinary diagrams on a cut of arbitrary width

Each new edge has two separately identified pins. In particular the
proof of serial composition uses the contraction model of Holant and
does not postulate multiplication for a set of flattenings.
-/
set_option autoImplicit false
noncomputable section

namespace Holant.Framework.Cut
open Structure Matrix

variable {D ι : Type} {F : Alphabet D}

/-- Two ordered copies of the wire set, with left and right distinguished. -/
abbrev Open (F : Alphabet D) (ι : Type) := Diagram F (ι × Bool)

private def pins (E H ι : Type) :
    ((E × Bool) ⊕ (ι × Bool)) ⊕ ((H × Bool) ⊕ (ι × Bool)) ≃
    ((ι ⊕ E ⊕ H) × Bool) ⊕ (ι × Bool) where
  toFun
    | .inl (.inl (e, c)) => .inl (.inr (.inl e), c)
    | .inr (.inl (h, c)) => .inl (.inr (.inr h), c)
    | .inl (.inr (i, false)) => .inr (i, false)
    | .inl (.inr (i, true)) => .inl (.inl i, false)
    | .inr (.inr (i, false)) => .inl (.inl i, true)
    | .inr (.inr (i, true)) => .inr (i, true)
  invFun
    | .inl (.inr (.inl e), c) => .inl (.inl (e, c))
    | .inl (.inr (.inr h), c) => .inr (.inl (h, c))
    | .inl (.inl i, false) => .inl (.inr (i, true))
    | .inl (.inl i, true) => .inr (.inr (i, false))
    | .inr (i, false) => .inl (.inr (i, false))
    | .inr (i, true) => .inr (.inr (i, true))
  left_inv := by rintro ((⟨e,c⟩ | ⟨i,_ | _⟩) | (⟨h,c⟩ | ⟨i,_ | _⟩)) <;> rfl
  right_inv := by rintro (⟨(i | (e | h)), (_ | _)⟩ | ⟨i,_ | _⟩) <;> rfl

private def states (D E H ι : Type) :
    (ι → D) × (E → D) × (H → D) ≃ ((ι ⊕ E ⊕ H) → D) :=
  ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow E H D).symm).trans
    (Equiv.sumArrowEquivProdArrow ι (E ⊕ H) D).symm

private def joined (G H : Open F ι) :
    Wiring F.degree (Fin G.vertices ⊕ Fin H.vertices) (ι ⊕ Fin G.edges ⊕ Fin H.edges)
        (ι × Bool) where
  label := Sum.elim G.graph.label H.graph.label
  pin := (Equiv.sumSigmaDistrib (fun v => Fin (F.degree
    (Sum.elim G.graph.label H.graph.label v)))).trans
      ((Equiv.sumCongr G.graph.pin H.graph.pin).trans (pins _ _ _))

def serial [Fintype ι] (G H : Open F ι) : Open F ι := Diagram.ofWiring (joined G H)

def reverse (G : Open F ι) : Open F ι where
  vertices := G.vertices
  edges := G.edges
  graph := {
    label := G.graph.label
    pin := G.graph.pin.trans (Equiv.sumCongr (Equiv.refl _)
      ((Equiv.refl ι).prodCongr ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩))
  }

variable [Fintype D] [DecidableEq D]

def transfer (G : Open F ι) : Matrix (ι → D) (ι → D) ℂ :=
  Matrix.of fun x y => G.eval fun p => if p.2 then y p.1 else x p.1

def ordinary (F : Alphabet D) (ι : Type) : Set (Matrix (ι → D) (ι → D) ℂ) :=
  Set.range (transfer (F := F) (ι := ι))

theorem transpose (G : Open F ι) : transfer (reverse G) = (transfer G)ᵀ := by
  ext x y
  simp only [transfer, Matrix.of_apply, Matrix.transpose_apply, Diagram.eval,
    Wiring.eval, Wiring.term]
  refine Finset.sum_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => ?_
  apply congrArg (F.table (G.graph.label v))
  funext i
  dsimp only [reverse, Wiring.port, Equiv.trans_apply, Equiv.sumCongr_apply]
  rcases G.graph.pin ⟨v,i⟩ with a | ⟨j,_ | _⟩ <;> rfl

theorem from_field (G : Open F ι) :
    ∃ M : Matrix (ι → D) (ι → D) (Coordinates.subfield F),
      M.map (algebraMap (Coordinates.subfield F) ℂ) = transfer G :=
  ⟨Matrix.of fun x y => ⟨transfer G x y,
    Coordinates.eval_mem G (fun p => if p.2 then y p.1 else x p.1)⟩, rfl⟩

variable [Fintype ι] [DecidableEq ι]

theorem transfer_serial (G H : Open F ι) :
    transfer (serial G H) = transfer G * transfer H := by
  ext x y
  simp only [Matrix.mul_apply, transfer, Matrix.of_apply, serial, Diagram.eval_ofWiring]
  rw [Wiring.eval, ← (states D (Fin G.edges) (Fin H.edges) ι).sum_comp,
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
    rw [show (joined G H).pin ⟨.inl w,a⟩ =
      pins _ _ _ (.inl (G.graph.pin ⟨w,a⟩)) from rfl]
    rcases G.graph.pin ⟨w,a⟩ with ⟨e,c⟩ | ⟨i,_ | _⟩ <;> rfl
  · refine Finset.prod_congr rfl fun w _ => ?_
    apply congrArg (F.table (H.graph.label w))
    funext a
    unfold Wiring.port
    rw [show (joined G H).pin ⟨.inr w,a⟩ =
      pins _ _ _ (.inr (H.graph.pin ⟨w,a⟩)) from rfl]
    rcases H.graph.pin ⟨w,a⟩ with ⟨e,c⟩ | ⟨i,_ | _⟩ <;> rfl

theorem mul {A B : Matrix (ι → D) (ι → D) ℂ}
    (ha : A ∈ ordinary F ι) (hb : B ∈ ordinary F ι) :
    A * B ∈ ordinary F ι := by
  obtain ⟨G, rfl⟩ := ha
  obtain ⟨H, rfl⟩ := hb
  exact ⟨serial G H, transfer_serial G H⟩

/-- The exponent depends on the alphabet and the width alone. -/
abbrev exponent (F : Alphabet D) (ι : Type) [Fintype ι] [DecidableEq ι] :=
  Orders.exponent (Coordinates.subfield F) (Fintype.card (ι → D))

theorem spectral_test (F : Alphabet D) :
    (∀ G : Open F ι, Spectral.Periodic (transfer G)) ↔
    ∀ G : Open F ι, Spectrum.traceGap (transfer G) (exponent F ι) = 0 := by
  have e := Spectral.criterion (Coordinates.subfield F) (ordinary F ι)
    (by rintro _ ⟨G, rfl⟩; exact from_field G) (fun _ ha _ hb => mul ha hb)
  simpa only [ordinary, Set.forall_mem_range] using e

/-- A common positive exponent, of any size, gives the same answer. -/
theorem exists_exponent (F : Alphabet D) :
    (∀ G : Open F ι, Spectral.Periodic (transfer G)) ↔
    ∃ m : ℕ, 0 < m ∧ ∀ G : Open F ι, Spectrum.traceGap (transfer G) m = 0 := by
  refine ⟨fun h => ⟨_, Orders.exponent_pos (K := Coordinates.subfield F) _,
    (spectral_test F).mp h⟩, ?_⟩
  rintro ⟨m, hm, h⟩ G
  apply Spectral.periodic_of_powers _ hm
  intro k hk
  have power : transfer G ^ k ∈ ordinary F ι := by
    induction k with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero => simpa using (show transfer G ∈ ordinary F ι from ⟨G, rfl⟩)
      | succ n => rw [pow_succ]; exact mul (ih (Nat.succ_pos _)) ⟨G, rfl⟩
  obtain ⟨H, e⟩ := power
  rw [← e]
  exact h H

end Holant.Framework.Cut
