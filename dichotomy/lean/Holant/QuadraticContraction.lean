import Holant.QuadraticNetwork
import Holant.QuadraticResolution
import Holant.QuadraticPaired

/-!
# Registered contractions and local line tables

This is the graph identity in Section 6 for a fixed choice of physical blocks.
The scalar table of line labels is a product of local expectations. Its sum
is the product of the ket and dual contractions times the edge normalization.
For reduced registered factors the sum tests the ket contraction for zero.
-/

set_option autoImplicit false

namespace Holant.Quadratic

namespace Registered

open Resolution

variable {I D K : Type} {r : I → ℕ} {v n : ℕ} (G : Wiring r (Fin v) (Fin n) Empty)

def positions : (Σ a, Fin (r (G.label a))) ≃ Fin n × Bool :=
  G.pin.trans (Equiv.sumEmpty _ Empty)

abbrev States (D : Type) (n : ℕ) := Ends (fun _ : Fin n => D)

def slots : States D n ≃ (∀ a, Fin (r (G.label a)) → D × D) :=
  ((Equiv.curry (Fin n) Bool (D × D)).symm.trans
    ((positions G).symm.arrowCongr (Equiv.refl (D × D)))).trans
    (Equiv.piCurry (fun a (_ : Fin (r (G.label a))) => D × D))

theorem slots_apply (z : States D n) (a : Fin v) (j : Fin (r (G.label a))) :
    slots G z a j = z (positions G ⟨a,j⟩).1 (positions G ⟨a,j⟩).2 := rfl

theorem slots_diag (u : (Fin n → D) × (Fin n → D)) (a : Fin v)
    (j : Fin (r (G.label a))) :
    slots G (diag u) a j =
      (G.port u.1 Empty.elim a j,G.port u.2 Empty.elim a j) := by
  rw [slots_apply]
  simp only [diag,positions,Equiv.trans_apply,Wiring.port]
  cases G.pin ⟨a,j⟩ with
  | inl p => rfl
  | inr t => exact t.elim

variable [Field K] (ket dual : ∀ i, (Fin (r i) → D) → K)

def localEntry (a : Fin v) (x : Fin (r (G.label a)) → D × D) :=
  dual (G.label a) (Prod.fst ∘ x) * ket (G.label a) (Prod.snd ∘ x)

def coefficient (z : States D n) := ∏ a, localEntry G ket dual a (slots G z a)

theorem diagonal_entry (u : (Fin n → D) × (Fin n → D)) :
    coefficient G ket dual (diag u) =
      G.term dual u.1 Empty.elim * G.term ket u.2 Empty.elim := by
  rw [coefficient,Wiring.term,Wiring.term,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  unfold localEntry
  congr 2
  · funext j
    rw [Function.comp_apply,slots_diag]
  · funext j
    rw [Function.comp_apply,slots_diag]

variable {L : Fin n → Type} [∀ e, Fintype (L e)] [DecidableEq D]
  (P : ∀ e, Resolution D (L e) K)

def wire (s : ∀ e, L e) (p : Fin n × Bool) (z : D × D) :=
  (P p.1).line (s p.1) p.2 z

theorem transfer (s : ∀ e, L e) (z : States D n) :
    (∏ a, ∏ j, wire P s (positions G ⟨a,j⟩) (slots G z a j)) = kernel P z s := by
  let f := fun p : Fin n × Bool => wire P s p (z p.1 p.2)
  have h := Equiv.prod_comp (positions G) f
  rw [Fintype.prod_sigma,Fintype.prod_prod_type] at h
  exact h

variable [Fintype D]

/-- A single local eigenvalue calculation in a choice of edge lines. -/
def observable (s : ∀ e, L e) (a : Fin v) :=
  ∑ x, localEntry G ket dual a x * ∏ j, wire P s (positions G ⟨a,j⟩) (x j)

theorem expansion (s : ∀ e, L e) :
    (∏ a, observable G ket dual P s a) = doubled P (coefficient G ket dual) s := by
  unfold observable doubled
  rw [Fintype.prod_sum]
  symm
  apply Fintype.sum_equiv (slots G)
  intro z
  rw [Finset.prod_mul_distrib,transfer]
  rfl

/-- Pauli resolution over a closed network, including self-loops. -/
theorem line_sum :
    (∑ s, ∏ a, observable G ket dual P s a) =
      G.eval dual Empty.elim * G.eval ket Empty.elim * ∏ e, (P e).scale := by
  simp_rw [expansion]
  rw [Resolution.contract,Fintype.sum_prod_type,Wiring.eval,Wiring.eval,Finset.sum_mul_sum]
  simp only [diagonal_entry]

variable [AddCommGroup D]

omit [DecidableEq D] in
theorem dual_live (hD : (Fintype.card D : K) ≠ 0)
    (hc : ∀ i, ∃ y, Chart (ket i) y) (hp : ∀ i, Paired (ket i) (dual i))
    (h : G.eval ket Empty.elim ≠ 0) : G.eval dual Empty.elim ≠ 0 := by
  have hn : (Fintype.card (Fin n → D) : K) ≠ 0 := by
    rw [Fintype.card_pi_const,Nat.cast_pow]
    exact pow_ne_zero _ hD
  exact paired_product_live (A := fun a => Fin (r (G.label a)) → D) (Network.read (D := D) G) (fun a => ket (G.label a))
    (fun a => dual (G.label a)) hn (fun a => hc _) (fun a => hp _) h

theorem detects (hD : (Fintype.card D : K) ≠ 0) (hs : ∀ e, (P e).scale ≠ 0)
    (hc : ∀ i, ∃ y, Chart (ket i) y) (hp : ∀ i, Paired (ket i) (dual i)) :
    (∑ s, ∏ a, observable G ket dual P s a) ≠ 0 ↔ G.eval ket Empty.elim ≠ 0 := by
  rw [line_sum,mul_ne_zero_iff,mul_ne_zero_iff]
  exact ⟨fun h => h.1.2,fun h =>
    ⟨⟨dual_live G ket dual hD hc hp h,h⟩,Finset.prod_ne_zero_iff.mpr (fun i _ => hs i)⟩⟩


section Reduced

variable {R : Type} [CommRing R] {B : I → Type} [∀ i, AddCommGroup (B i)] [∀ i, Fintype (B i)]
  (M : ∀ i, Model R (Fin (r i) → D) (B i)) (ρ : R →+* K)
  (hB : ∀ i, (Fintype.card (B i) : K) ≠ 0)

include hB in
theorem reduced_detects (hD : (Fintype.card D : K) ≠ 0) (hs : ∀ e, (P e).scale ≠ 0) :
    (∑ s, ∏ a, observable G (fun i => ρ ∘ (M i).ket)
      (fun i => ρ ∘ (M i).dual) P s a) ≠ 0 ↔
      G.eval (fun i => ρ ∘ (M i).ket) Empty.elim ≠ 0 :=
  detects G _ _ P hD hs (fun i => (M i).has_chart ρ (hB i)) (fun i => (M i).paired ρ)

variable [DecidableEq K] {b : ℕ} (hb : ∀ i, Fintype.card (Fin (r i) → D) ≤ b)
  (views : ∀ i, List (Fin (r i) → D)) (allViews : ∀ i z, z ∈ views i)
  (letters : List D) (allLetters : ∀ z, z ∈ letters)

/-- The solver reads local ket entries. All dual and embedding data in the
chart argument occur in proofs. -/
def reducedValue :=
  Network.evaluate G (fun i => Chart.compile (ρ ∘ (M i).ket) (views i) (allViews i)
    ((M i).has_chart ρ (hB i)) (hb i)) letters allLetters

omit [DecidableEq D] in
theorem reducedValue_correct :
    reducedValue G M ρ hB hb views allViews letters allLetters =
      G.eval (fun i => ρ ∘ (M i).ket) Empty.elim :=
  Network.evaluate_correct G _ letters allLetters _ (fun i =>
    Chart.compile_correct (ρ ∘ (M i).ket) (views i) (allViews i)
      ((M i).has_chart ρ (hB i)) (hb i))

end Reduced

end Registered

end Holant.Quadratic

