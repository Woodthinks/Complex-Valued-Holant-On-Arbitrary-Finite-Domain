import Holant.MachineRouteToralDensity

/-! Lift independent slot units through the actual pair flattening.
All spectator units cancel against the dual. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Pauli.Change Oracle.Transfer
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  (i j : I) (different : i ≠ j) (align : D i ≃ D j)
  (u : ∀ p,D p → Kˣ) (c : Kˣ)

def slotWeighted (f : Config D → K) : Config D → K := fun x =>
  ((c * ∏ p,u p (x p) : Kˣ) : K) * f x

def slotWeightedDual (f : Config D → K) : Config D → K := fun x =>
  (((c * ∏ p,u p (x p) : Kˣ)⁻¹ : Kˣ) : K) * f x

private def restUnit (z : PairRest (D := D) i j) : Kˣ :=
  c * ∏ p : ({i,j}ᶜ : Finset I),u p.val (z p)

omit [(i : I) → Fintype (D i)] in
private theorem weight_split (q : D i × D i) (z : PairRest (D := D) i j) :
    (c * ∏ p,u p ((pairWord (D := D) i j different).symm ((q.1,align q.2),z) p)) =
      u i q.1 * u j (align q.2) * restUnit i j u c z := by
  let x := (pairWord (D := D) i j different).symm ((q.1,align q.2),z)
  obtain ⟨xi,xj,xrest⟩ := pairWord_coordinates (D := D) i j different q.1 (align q.2) z
  have product : (∏ p,u p (x p)) = u i q.1 * u j (align q.2) *
      ∏ p : ({i,j}ᶜ : Finset I),u p.val (z p) := by
    rw [← Finset.prod_mul_prod_compl {i,j} (fun p => u p (x p)),
      Finset.prod_insert (by simpa using different),Finset.prod_singleton,← Finset.prod_coe_sort]
    rw [show x i = q.1 from xi,show x j = align q.2 from xj]
    congr 1
    apply Finset.prod_congr rfl
    intro p hp
    rw [show x p.val = z p from xrest p]
  rw [product]
  simp only [restUnit]
  ac_rfl

/-- Diagonal source units and inverse dual units preserve a scalar
identity density on the two selected slots. -/
theorem slotWeighted_identity_density (f g : Config D → K) (z : K)
    (density : Matrix.of (flattenPair i j different (f := fun _ : Unit => f) align ()) *
      flattenPairDual i j different align g = z •
        (1 : Matrix (D i × D i) (D i × D i) K)) :
    Matrix.of (flattenPair i j different (f := fun _ : Unit => slotWeighted u c f) align ()) *
      flattenPairDual i j different align (slotWeightedDual u c g) = z •
        (1 : Matrix (D i × D i) (D i × D i) K) := by
  let A := fun x : D i => u i x
  let B := fun x : D i => u j (align x)
  let H := restUnit i j u c
  let F := Matrix.of (flattenPair i j different (f := fun _ : Unit => f) align ())
  let G := Matrix.of (flattenPair i j different (f := fun _ : Unit => g) align ())
  have primal : Matrix.of (flattenPair i j different
      (f := fun _ : Unit => slotWeighted u c f) align ()) = weightedPrimal A B H F := by
    ext q r
    simp only [Matrix.of_apply,flattenPair,slotWeighted,weightedPrimal]
    rw [weight_split i j different align u c q r]
    simp [A,B,H,F,Matrix.of_apply,flattenPair,mul_assoc]
  have dual : flattenPairDual i j different align (slotWeightedDual u c g) = weightedDual A B H G := by
    ext r q
    simp only [flattenPairDual,slotWeightedDual,weightedDual]
    rw [weight_split i j different align u c q r]
    simp [A,B,H,G,Matrix.of_apply,flattenPair,mul_assoc,mul_comm,mul_left_comm]
  have core : F * Gᵀ = z • (1 : Matrix (D i × D i) (D i × D i) K) := by
    exact density
  rw [primal,dual]
  ext q r
  rw [weighted_density,core]
  by_cases h : q = r
  · subst r
    simp [Matrix.smul_apply,A,B,mul_assoc,mul_comm,mul_left_comm]
  · simp [Matrix.smul_apply,h]

end Holant.Oracle.Chart.Weyl
