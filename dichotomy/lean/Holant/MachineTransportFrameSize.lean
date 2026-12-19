import Holant.MachineTransportFrameMatch

/-! Matching the simple-factor axes also matches the remaining spectator
dimension, since both frames chart the same active projection. -/
set_option autoImplicit false
set_option maxHeartbeats 550000
noncomputable section

namespace Holant.Oracle.Chart.Frame
open Matrix
open scoped Classical Kronecker

variable {X A B A' B' T T' k : Type} [Fintype X] [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [DecidableEq A] [DecidableEq B] [DecidableEq A'] [DecidableEq B'] [Field k]
  {P : Matrix X X k} {F : T → Matrix X X k} {F' : T' → Matrix X X k}
  {U : Matrix X (A × B) k} {V : Matrix (A × B) X k} {W : T → Matrix A A k}
  {U' : Matrix X (A' × B') k} {V' : Matrix (A' × B') X k} {W' : T' → Matrix A' A' k}

theorem rank_project (h : Frame P F U V W) : P.rank = Fintype.card (A × B) := by
  apply le_antisymm
  · rw [← h.project]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  · have names : V * P * U = 1 := by
      rw [← h.project,← Matrix.mul_assoc V U V,h.inverse,Matrix.one_mul,h.inverse]
    simpa only [names,Matrix.rank_one] using
      (Matrix.rank_mul_le_left (V * P) U).trans (Matrix.rank_mul_le_right V P)

theorem spectator_card [Nonempty A] (h : Frame P F U V W) (g : Frame P F' U' V' W')
    (axes : Fintype.card A = Fintype.card A') : Fintype.card B = Fintype.card B' := by
  have rank : Fintype.card (A × B) = Fintype.card (A' × B') := h.rank_project.symm.trans g.rank_project
  rw [Fintype.card_prod,Fintype.card_prod,← axes] at rank
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos rank

theorem reindex_axes (h : Frame P F' U' V' W') (a : A ≃ A') (b : B ≃ B') :
    Frame P F' (U'.submatrix id (a.prodCongr b)) (V'.submatrix (a.prodCongr b) id)
      (fun t => (W' t).submatrix a a) := by
  let e := a.prodCongr b
  refine ⟨?_,?_,fun t => ?_⟩
  · rw [Matrix.submatrix_mul_equiv,h.project,Matrix.submatrix_id_id]
  · change V'.submatrix e (Equiv.refl _) * U'.submatrix (Equiv.refl _) e = _
    rw [Matrix.submatrix_mul_equiv,h.inverse,Matrix.submatrix_one_equiv]
  · change V'.submatrix e (Equiv.refl _) * (F' t).submatrix (Equiv.refl _) (Equiv.refl _) *
      U'.submatrix (Equiv.refl _) e = _
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,h.slice]
    ext ⟨i,j⟩ ⟨q,r⟩
    change W' t (a i) (a q) * (1 : Matrix B' B' k) (b j) (b r) =
      W' t (a i) (a q) * (1 : Matrix B B k) j r
    simp only [Matrix.one_apply,b.injective.eq_iff]

section Matching
open Pieces

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq X]
  {A₁ S₁ : I → Type} {A₂ S₂ : J → Type}
  [∀ i, Fintype (A₁ i)] [∀ j, Fintype (A₂ j)] [∀ i, Fintype (S₁ i)] [∀ j, Fintype (S₂ j)]
  [∀ i, DecidableEq (A₁ i)] [∀ j, DecidableEq (A₂ j)] [∀ i, DecidableEq (S₁ i)] [∀ j, DecidableEq (S₂ j)]
  [∀ i, Nonempty (A₁ i)] [∀ j, Nonempty (A₂ j)] [∀ i, Nonempty (S₁ i)]
  {M₁ : ∀ i, A₁ i → A₁ i → Matrix X X k} {M₂ : ∀ j, A₂ j → A₂ j → Matrix X X k}
  {m₁ : I → ℕ} {m₂ : J → ℕ}
  {U₁ : ∀ i, Matrix X (A₁ i × S₁ i) k} {V₁ : ∀ i, Matrix (A₁ i × S₁ i) X k}
  {U₂ : ∀ j, Matrix X (A₂ j × S₂ j) k} {V₂ : ∀ j, Matrix (A₂ j × S₂ j) X k}
  {T₁ : ∀ i, A₁ i × A₁ i → Matrix (A₁ i) (A₁ i) k}
  {T₂ : ∀ j, A₂ j × A₂ j → Matrix (A₂ j) (A₂ j) k}

/-- A single intrinsic trace projector identifies both coordinate factors
of each component and the product change from one paired frame to the other. -/
theorem match_decompositions (h : Pieces M₁ m₁) (g : Pieces M₂ m₂)
    (same : Pieces.normalized M₁ m₁ = Pieces.normalized M₂ m₂)
    (f₁ : ∀ i, Frame (Pieces.block M₁ i) (fun t => M₁ i t.1 t.2) (U₁ i) (V₁ i) (T₁ i))
    (f₂ : ∀ j, Frame (Pieces.block M₂ j) (fun t => M₂ j t.1 t.2) (U₂ j) (V₂ j) (T₂ j))
    (full : ∀ i, Full (T₁ i)) :
    ∃ e : I ≃ J, ∀ i, Pieces.block M₁ i = Pieces.block M₂ (e i) ∧
      ∃ (a : A₁ i ≃ A₂ (e i)) (b : S₁ i ≃ S₂ (e i)),
      Nonempty (Product (V₁ i * (U₂ (e i)).submatrix id (a.prodCongr b))
        ((V₂ (e i)).submatrix (a.prodCongr b) id * U₁ i)) := by
  obtain ⟨e,block,axes⟩ := h.match_blocks_and_axes g same
  refine ⟨e,fun i => ⟨block i,?_⟩⟩
  obtain ⟨a⟩ := axes i
  have p : Frame (Pieces.block M₁ i) (fun t => M₂ (e i) t.1 t.2) (U₂ (e i)) (V₂ (e i)) (T₂ (e i)) :=
    (block i).symm ▸ f₂ (e i)
  let b := Fintype.equivOfCardEq ((f₁ i).spectator_card p (Fintype.card_congr a))
  exact ⟨a,b,factor_matching_block h g (h.same_space g same) (block i) (f₁ i) ((f₂ (e i)).reindex_axes a b) (full i)⟩

end Matching

end Holant.Oracle.Chart.Frame
