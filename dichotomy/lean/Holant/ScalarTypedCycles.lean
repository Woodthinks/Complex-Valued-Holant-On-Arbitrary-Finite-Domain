import Holant.MachineCycleValue
import Holant.MachinePairedValue

/-! Cycle products with different wire dimensions in different components.
Successive carriers are identified only within one cycle. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Oracle.Tour
open ClassicalSum.Cycle Matrix
open scoped Classical

variable {n : ℕ} {K : Type} [Field K] (π : Equiv.Perm (Fin n))
  {D : Fin n → Type} [∀ i, Fintype (D i)]
  (dim : ∀ x, Fintype.card (D x) = Fintype.card (D (π x)))

abbrev fibre (i : Fin (count π)) := Fin (Fintype.card (D (seed π i)))

include dim in
private theorem iterate_card (x : Fin n) (m : ℕ) :
    Fintype.card (D ((⇑π)^[m] x)) = Fintype.card (D x) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',← dim,ih]

def decode (i : Fin (count π)) (j : Fin (steps π i + 1)) :
    fibre (D := D) π i ≃ D (flatten π ⟨i,j⟩) :=
  (Fintype.equivFinOfCardEq (iterate_card π dim (seed π i) j.val)).symm

def successorDecode (i : Fin (count π)) (j : Fin (steps π i + 1)) :
    fibre (D := D) π i ≃ D (π (flatten π ⟨i,j⟩)) :=
  (decode π dim i (finRotate _ j)).trans (Equiv.cast (congrArg D (next π i j)))

variable (M : ∀ x, Matrix (D x) (D (π x)) K)

def typedWalk (i : Fin (count π)) : Walk K where
  dim := Fintype.card (D (seed π i))
  steps := steps π i
  matrices j := (M (flatten π ⟨i,j⟩)).submatrix (decode π dim i j) (successorDecode π dim i j)

def typedRows : (∀ x, D x) ≃ (∀ i, Fin (steps π i + 1) → fibre (D := D) π i) :=
  ((Equiv.piCongrLeft D (flatten π)).symm.trans
    (Equiv.piCurry (fun i j => D (flatten π ⟨i,j⟩)))).trans
    (Equiv.piCongrRight fun i => Equiv.piCongrRight fun j => (decode π dim i j).symm)

theorem typedRows_read (x : ∀ j, D j) (i : Fin (count π)) (j : Fin (steps π i + 1)) :
    decode π dim i j (typedRows π dim x i j) = x (flatten π ⟨i,j⟩) := by
  change decode π dim i j ((decode π dim i j).symm (x (flatten π ⟨i,j⟩))) = _
  exact Equiv.apply_symm_apply _ _

theorem typedRows_successor (x : ∀ j, D j) (i : Fin (count π)) (j : Fin (steps π i+1)) :
    successorDecode π dim i j (typedRows π dim x i (finRotate _ j)) =
      x (π (flatten π ⟨i,j⟩)) := by
  rw [successorDecode,Equiv.trans_apply,typedRows_read]
  have aux (u v : Fin n) (e : u = v) : Equiv.cast (congrArg D e) (x u) = x v := by subst v; rfl
  exact aux _ _ (next π i j)

theorem typed_trace_formula :
    (∑ x : ∀ j, D j, ∏ j, M j (x j) (x (π j))) =
      Walk.product (List.ofFn (typedWalk π dim M)) := by
  rw [Walk.product_correct,List.map_ofFn,Fin.prod_ofFn]
  simp only [Function.comp_apply,Walk.contraction]
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (typedRows π dim)
  intro x
  rw [← (flatten π).prod_comp (fun j => M j (x j) (x (π j))),Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  change M (flatten π ⟨i,j⟩) _ _ =
    M (flatten π ⟨i,j⟩) (decode π dim i j (typedRows π dim x i j))
      (successorDecode π dim i j (typedRows π dim x i (finRotate _ j)))
  rw [typedRows_read,typedRows_successor]

namespace Pairing

variable (P : Pairing n) {D : Fin n → Type} [∀ i, Fintype (D i)]
  (A : ∀ s : End n, Matrix (D s.1) (D (P.join s).1) K)

def orientedMatrix (i : Fin n) : Matrix (D i) (D (P.cycleMap i)) K :=
  (A (P.lead i)).submatrix (Equiv.cast (congrArg D (P.lead_fst i).symm)) id

omit [Field K] [∀ i, Fintype (D i)] in
theorem orientedMatrix_apply (i : Fin n) (x : ∀ j, D j) :
    P.orientedMatrix A i (x i) (x (P.cycleMap i)) =
      A (P.lead i) (x (P.lead i).1) (x (P.join (P.lead i)).1) := by
  change A (P.lead i) (Equiv.cast (congrArg D (P.lead_fst i).symm) (x i))
    (x (P.cycleMap i)) = _
  have aux (u v : Fin n) (e : u = v) : Equiv.cast (congrArg D e) (x u) = x v := by subst v; rfl
  rw [aux i (P.lead i).1 (P.lead_fst i).symm]
  rfl

theorem dimension_along (h : ∀ s : End n, Fintype.card (D s.1) =
    Fintype.card (D (P.join s).1)) (i : Fin n) :
    Fintype.card (D i) = Fintype.card (D (P.cycleMap i)) := by
  have p := h (P.lead i)
  rwa [P.lead_fst] at p

theorem typed_pair_trace_formula (h : ∀ s : End n, Fintype.card (D s.1) =
    Fintype.card (D (P.join s).1)) (q : End n → Prop)
    (hq : ∀ s, q (P.join s) ↔ ¬q s)
    (hA : ∀ (x : ∀ j, D j) (s : End n),
      A (P.join s) (x (P.join s).1) (x (P.join (P.join s)).1) =
        A s (x s.1) (x (P.join s).1)) :
    (∑ x : ∀ j, D j, ∏ s : {s // q s}, A s.val (x s.val.1) (x (P.join s.val).1)) =
      Walk.product (List.ofFn (typedWalk P.cycleMap (P.dimension_along h) (P.orientedMatrix A))) := by
  rw [← typed_trace_formula]
  apply Finset.sum_congr rfl
  intro x _
  rw [← (P.enumerate q hq).prod_comp (fun s => A s.val (x s.val.1) (x (P.join s.val).1))]
  refine Finset.prod_congr rfl fun j _ => ?_
  change A (P.select q j) (x (P.select q j).1) (x (P.join (P.select q j)).1) = _
  rw [P.orientedMatrix_apply]
  by_cases hq₀ : q (P.lead j)
  · have hj : P.select q j = P.lead j := ite_eq_left hq₀
    rw [hj]
  · have hj : P.select q j = P.join (P.lead j) := ite_eq_right hq₀
    rw [hj]
    exact hA x (P.lead j)

end Pairing

end Holant.Oracle.Tour
