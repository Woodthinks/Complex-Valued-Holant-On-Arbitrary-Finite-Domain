import Holant.MachineMonomial

/-!
# Simultaneous product tests

The list of coordinates is fixed. For each coordinate, the power sums
on the configurations left by earlier tests are obtained by increasing
one exponent. The resulting stack program has polynomial cost even if
the list of candidate monomials contains zeroes and repetitions.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Exact

variable {A C K X I : Type} [CommRing A] [Fintype C] [Field K] [Fintype I]
variable {d : ℕ} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
variable {B : Frame d A} {φ : A →+* K}

open scoped Classical

private theorem add_power (i : C) (v : C → K) (k : C → ℕ) (m : ℕ) :
    (∏ c, v c ^ (k c + (if c = i then m else 0))) = (∏ c, v c ^ k c) * v i ^ m := by
  simp only [pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ e
    simp [e]

theorem weighted_filters (inj : Function.Injective φ)
    (w : I → K) (hw : ∀ i, Fractional φ (w i)) (r : X → ℕ) (hr : Unary ε ok enc r)
    {J : X → Type} [∀ x, Fintype (J x)]
    (v : (x : X) → J x → K) (u : (x : X) → J x → C → K) (z : X → C → K)
    (hz : ∀ c, Exact ε ok enc B φ (fun x => z x c))
    (reach : ∀ x j c, ∃ i, monomial w (r x) i = u x j c)
    (moments : ∀ {Y : Type} {code : Y → Word} (a : Y → X) (k : Y → C → ℕ),
      Builds ε ok code (fun y => enc (a y)) →
      (∀ c, Unary ε ok code (fun y => k y c)) →
      Exact ε ok code B φ (fun y => ∑ j, v (a y) j * ∏ c, (u (a y) j c)^(k y c))) :
    Exact ε ok enc B φ (fun x => ∑ j, if ∀ c, u x j c = z x c then v x j else 0) := by
  have filter (s : Finset C) : ∀ {Y : Type} {code : Y → Word}
      (a : Y → X) (k : Y → C → ℕ),
      Builds ε ok code (fun y => enc (a y)) →
      (∀ c, Unary ε ok code (fun y => k y c)) →
      Exact ε ok code B φ (fun y => ∑ j, if ∀ c ∈ s, u (a y) j c = z (a y) c
        then v (a y) j * ∏ c, (u (a y) j c)^(k y c) else 0) := by
    induction s using Finset.induction_on with
    | empty =>
      intro Y code a k ha hk
      exact (moments a k ha hk).cong (by simp)
    | @insert i s _ ih =>
      intro Y code a k ha hk
      let n := fun y => listSize I (r (a y))
      let m := fun y => n y + 1
      let shifted := fun (p : Range m) (c : C) =>
        k p.1 c + if c = i then p.2.val else 0
      have hs (c : C) : Unary ε ok (atIndex code m) (fun p => shifted p c) := by
        apply ((hk c).atBase m).add
        by_cases e : c = i
        · simp only [e,ite_true]
          exact Unary.index code m
        · simp only [e,ite_false]
          exact .const _ _
      have prev := ih (fun p : Range m => a p.1) shifted
        (ha.read Sigma.fst (.base _ m)) hs
      let W := fun (y : Y) (j : J (a y)) => if ∀ c ∈ s, u (a y) j c = z (a y) c
        then v (a y) j * ∏ c, (u (a y) j c)^(k y c) else 0
      have h := interpolate inj (fun p : Range n => monomial w (r (a p.1)) p.2)
        (fun y j => u (a y) j i) W (fun y => z (a y) i) (fun y j _ => reach (a y) j i)
        ((hr.read a ha).listSize I) (monomials w hw (hr.read a ha)) ((hz i).read a ha)
        (prev.cong (by
          intro p
          apply Finset.sum_congr rfl
          intro j _
          simp only [W,shifted,add_power,← mul_assoc]
          split <;> simp))
      refine h.cong ?_
      intro y
      apply Finset.sum_congr rfl
      intro j _
      simp only [W, Finset.forall_mem_insert]
      split <;> simp_all only [true_and,false_and,ite_false]
  exact (filter Finset.univ id (fun _ _ => 0) (.identity _) (fun _ => .const _ 0)).cong
    (by simp)

theorem filters (inj : Function.Injective φ)
    (w : I → K) (hw : ∀ i, Fractional φ (w i)) (r : X → ℕ) (hr : Unary ε ok enc r)
    {J : X → Type} [∀ x, Fintype (J x)]
    (u : (x : X) → J x → C → K) (z : X → C → K)
    (hz : ∀ c, Exact ε ok enc B φ (fun x => z x c))
    (reach : ∀ x j c, ∃ i, monomial w (r x) i = u x j c)
    (moments : ∀ {Y : Type} {code : Y → Word} (a : Y → X) (k : Y → C → ℕ),
      Builds ε ok code (fun y => enc (a y)) →
      (∀ c, Unary ε ok code (fun y => k y c)) →
      Exact ε ok code B φ (fun y => ∑ j, ∏ c, (u (a y) j c)^(k y c))) :
    Exact ε ok enc B φ (fun x => ∑ j, if ∀ c, u x j c = z x c then 1 else 0) := by
  refine weighted_filters inj w hw r hr (fun _ _ => 1) u z hz reach ?_
  intro Y code a k ha hk
  simpa only [one_mul] using moments a k ha hk

end Holant.Oracle.Exact
