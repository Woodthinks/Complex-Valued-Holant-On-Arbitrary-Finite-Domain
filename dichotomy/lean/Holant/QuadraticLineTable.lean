import Holant.QuadraticContraction

/-!
# Computing the registered line table from a ket

A line either stabilizes the ket or contributes zero. Test the candidate scalar
at a live coefficient and then verify every coefficient. This reads the ket
and the translation and character data. The dual is used in the proof only.
-/

set_option autoImplicit false

namespace Holant.Quadratic

variable {G B K : Type} [AddCommGroup G] [AddCommGroup B] [Field K]

namespace Characters

variable (P : Characters G B K)

theorem neg_left (b : B) (x : G) : P.val (-b) x = P.val b (-x) := by
  apply mul_left_cancel₀ (P.nz b x)
  rw [← P.left,add_neg_cancel,P.zero_left,← P.add,add_neg_cancel,P.zero]

variable [Fintype G] (v w : G → K) (a : G) (b : B)
  (hn : (∑ x, w x * v x) = 1)

include hn in
theorem eigenvalue {c : K} (h : ∀ x, P.val b x * v x = c * v (x+a)) :
    P.expectation v w a b = c := by
  have he : (∑ x, w (x+a) * v (x+a)) = 1 :=
    (Equiv.sum_comp (Equiv.addRight a) (fun x => w x * v x)).trans hn
  unfold expectation
  calc
    _ = c * (∑ x, w (x+a) * v (x+a)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [mul_assoc,h,mul_left_comm]
    _ = c := by rw [he,mul_one]

variable [DecidableEq K] (views : List G) (full : ∀ x, x ∈ views)

def candidate (y : G) := P.val b (y-a) * v (y-a) / v y

def readLine : K :=
  let c := P.candidate v a b (Chart.reference v views)
  if views.all (fun x => decide (P.val b x * v x = c * v (x+a))) then c else 0

include full hn in
theorem readLine_correct (he : P.Eigenlines v w) :
    P.readLine v a b views = P.expectation v w a b := by
  have hy : v (Chart.reference v views) ≠ 0 := by
    unfold Chart.reference
    cases hh : views.find? (fun x => decide (v x ≠ 0)) with
    | none =>
      have hz : ∀ z, v z = 0 := by
        intro z
        simpa only [decide_eq_true_eq,not_not] using List.find?_eq_none.mp hh z (full z)
      have h := hn
      simp only [hz,mul_zero,Finset.sum_const_zero,zero_ne_one] at h
    | some x => simpa only [Option.getD_some,decide_eq_true_eq] using List.find?_some hh
  unfold readLine
  dsimp only
  split
  next ha =>
    exact (P.eigenvalue v w a b hn (fun x =>
      of_decide_eq_true (List.all_eq_true.mp ha x (full x)))).symm
  next ha =>
    symm
    by_contra h
    have hc : P.candidate v a b (Chart.reference v views) = P.expectation v w a b := by
      rw [candidate,he _ _ h,sub_add_cancel,mul_div_cancel_right₀ _ hy]
    apply ha
    rw [hc]
    exact List.all_eq_true.mpr (fun x _ => decide_eq_true (he _ _ h x))

end Characters

namespace Registered

variable {I D : Type} [AddCommGroup D] [DecidableEq D] [Fintype D] [Fintype B]
  {r : I → ℕ} {v n : ℕ} (G : Wiring r (Fin v) (Fin n) Empty)
  (P : ∀ _ : Fin n, Characters D B K)
  (C : ∀ i, Characters (Fin (r i) → D) (Fin (r i) → B) K)

abbrev shift (s : Fin n → D × B) (a : Fin v) (j : Fin (r (G.label a))) : D :=
  (s (positions G ⟨a,j⟩).1).1

def frequency (s : Fin n → D × B) (a : Fin v) (j : Fin (r (G.label a))) : B :=
  let p := positions G ⟨a,j⟩
  if p.2 then -(s p.1).2 else (s p.1).2

/-- The local character table in product coordinates. -/
def Compatible : Prop :=
  ∀ a b x, (C (G.label a)).val b x = ∏ j, (P (positions G ⟨a,j⟩).1).val (b j) (x j)

variable (hc : Compatible G P C) (s : Fin n → D × B) (a : Fin v)

include hc in
theorem line_action (x : Fin (r (G.label a)) → D × D) :
    (∏ j, wire (fun e => (P e).resolution) s (positions G ⟨a,j⟩) (x j)) =
      if (Prod.fst ∘ x) = (Prod.snd ∘ x) + shift G s a
      then (C (G.label a)).val (frequency G s a) (Prod.snd ∘ x) else 0 := by
  rw [hc]
  have he (j : Fin (r (G.label a))) :
      wire (fun e => (P e).resolution) s (positions G ⟨a,j⟩) (x j) =
        if (x j).1 = (x j).2 + shift G s a j then
          (P (positions G ⟨a,j⟩).1).val (frequency G s a j) (x j).2 else 0 := by
    unfold wire
    simp only [Characters.resolution,Characters.line,shift,frequency]
    cases (positions G ⟨a,j⟩).2 <;>
      simp only [Bool.false_eq_true,↓reduceIte,Characters.neg_left]
  simp only [he,Finset.prod_ite_zero,Finset.mem_univ,true_implies,
    funext_iff,Function.comp_apply,Pi.add_apply]

variable (ket dual : ∀ i, (Fin (r i) → D) → K)

include hc in
theorem observable_eq :
    observable G ket dual (fun e => (P e).resolution) s a =
      (C (G.label a)).expectation (ket (G.label a)) (dual (G.label a))
        (shift G s a) (frequency G s a) := by
  let F := fun (x : Fin (r (G.label a)) → D) j => ((x + shift G s a) j,x j)
  have hi : Function.Injective F := by
    intro x y h
    exact funext fun j => congrArg Prod.snd (congrFun h j)
  unfold observable Characters.expectation
  symm
  refine Fintype.sum_of_injective F hi _ _ ?_ ?_
  · intro x hx
    have hn : Prod.fst ∘ x ≠ Prod.snd ∘ x + shift G s a := by
      intro h
      apply hx
      refine ⟨Prod.snd ∘ x,?_⟩
      funext j
      exact Prod.ext (congrFun h.symm j) rfl
    rw [line_action G P C hc s a]
    simp only [hn,↓reduceIte,mul_zero]
  · intro x
    rw [line_action G P C hc s a,localEntry]
    have h1 : Prod.fst ∘ F x = x + shift G s a := rfl
    have h2 : Prod.snd ∘ F x = x := rfl
    rw [h1,h2]
    simp only [↓reduceIte]
    ac_rfl


variable [DecidableEq K] (views : ∀ i, List (Fin (r i) → D))
  (allViews : ∀ i x, x ∈ views i)

/-- The product of the local scalar tests in the reduced field. -/
def lineEntry (s : Fin n → D × B) : K :=
  ∏ a, (C (G.label a)).readLine (ket (G.label a))
    (shift G s a) (frequency G s a) (views (G.label a))

include hc allViews in
theorem lineEntry_correct (hn : ∀ i, (∑ x, dual i x * ket i x) = 1)
    (he : ∀ i, (C i).Eigenlines (ket i) (dual i)) :
    lineEntry G C ket views s =
      ∏ a, observable G ket dual (fun e => (P e).resolution) s a := by
  unfold lineEntry
  apply Finset.prod_congr rfl
  intro a _
  rw [observable_eq G P C hc]
  exact Characters.readLine_correct _ _ _ _ _ (hn _) _ (allViews _) (he _)

variable {R : Type} [CommRing R] (ρ : R →+* K)
  (M : ∀ i, Model R (Fin (r i) → D) (Fin (r i) → B))
  (hB : ∀ i, (Fintype.card (Fin (r i) → B) : K) ≠ 0)

include allViews in
theorem lineEntry_detects (hD : (Fintype.card D : K) ≠ 0) (hs : (Fintype.card B : K) ≠ 0)
    (hm : Compatible G P (fun i => (M i).reduced ρ (hB i))) :
    (∑ s, lineEntry G (fun i => (M i).reduced ρ (hB i))
      (fun i => ρ ∘ (M i).ket) views s) ≠ 0 ↔
      G.eval (fun i => ρ ∘ (M i).ket) Empty.elim ≠ 0 := by
  have hn (i : I) : (∑ x, (ρ ∘ (M i).dual) x * (ρ ∘ (M i).ket) x) = 1 := by
    simpa only [Function.comp_apply,map_sum,map_mul,map_one] using congrArg ρ (M i).normalization
  have he (i : I) := (M i).reduced_eigenlines ρ (hB i)
  simp_rw [lineEntry_correct G P _ hm _ _ _ views allViews hn he]
  exact reduced_detects G (fun e => (P e).resolution) M ρ hB hD (fun _ => hs)

end Registered

end Holant.Quadratic

