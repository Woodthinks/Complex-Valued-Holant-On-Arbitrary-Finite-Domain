import Holant.Network
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-!
# The structural columns of Section 1

A tensor is a table on assignments to ordered ports. A matching is given by a
map to pair indices with two ports in every fibre. The minor test below works
for arbitrary partitions, including tensors with zero entries.
-/

set_option autoImplicit false

namespace Holant.Structure

variable {D : Type} {k : ℕ}

abbrev Tensor (D : Type) (k : ℕ) := (Fin k → D) → ℂ

def DependsOn (s : Finset (Fin k)) (f : Tensor D k) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

def mix (s : Finset (Fin k)) (x y : Fin k → D) : Fin k → D :=
  fun i => if i ∈ s then x i else y i

/-- A rank-at-most-one factorization on a specified cut. -/
def Splits (f : Tensor D k) (s : Finset (Fin k)) : Prop :=
  ∃ g h : Tensor D k, DependsOn s g ∧ DependsOn sᶜ h ∧ ∀ x, f x = g x * h x

/-- Entries x and y give one diagonal of the minor. Mixing the two
assignments on the chosen cut gives its other diagonal. -/
def MinorsVanish (f : Tensor D k) (s : Finset (Fin k)) : Prop :=
  ∀ x y, f x * f y = f (mix s x y) * f (mix s y x)

theorem splits_iff_minors (f : Tensor D k) (s : Finset (Fin k)) :
    Splits f s ↔ MinorsVanish f s := by
  constructor
  · rintro ⟨g, h, hg, hh, he⟩ x y
    have gl (u v : Fin k → D) := hg (mix s u v) u (by
      intro i hi
      simp [mix, hi])
    have hr (u v : Fin k → D) := hh (mix s u v) v (by
      intro i hi
      simp [mix, Finset.mem_compl.mp hi])
    rw [he, he, he, he, gl, gl, hr, hr]
    ring
  · intro h
    by_cases hz : f = 0
    · subst f
      exact ⟨0, 0, fun _ _ _ => rfl, fun _ _ _ => rfl, by simp⟩
    obtain ⟨u, hu⟩ := Function.ne_iff.mp hz
    change f u ≠ 0 at hu
    refine ⟨fun x => f (mix s x u), fun x => f (mix s u x) / f u, ?_, ?_, ?_⟩
    · intro x y he
      apply congrArg f
      funext i
      by_cases hi : i ∈ s
      · simp [mix, hi, he i hi]
      · simp [mix, hi]
    · intro x y he
      have hu' : mix s u x = mix s u y := by
        funext i
        by_cases hi : i ∈ s
        · simp [mix, hi]
        · simp [mix, hi, he i (Finset.mem_compl.mpr hi)]
      simp only [hu']
    · intro x
      rw [← mul_div_assoc, eq_div_iff hu]
      exact h x u

variable {r : ℕ}

def block (p : Fin k → Fin r) (j : Fin r) : Finset (Fin k) :=
  Finset.univ.filter fun i => p i = j

@[simp] theorem mem_block {p : Fin k → Fin r} {i : Fin k} {j : Fin r} :
    i ∈ block p j ↔ p i = j := by simp [block]

def ProductAlong (p : Fin k → Fin r) (f : Tensor D k) : Prop :=
  ∃ (c : ℂ) (g : Fin r → Tensor D k), (∀ j, DependsOn (block p j) (g j)) ∧
    ∀ x, f x = c * ∏ j, g j x

theorem ProductAlong.splits {p : Fin k → Fin r} {f : Tensor D k}
    (h : ProductAlong p f) (j : Fin r) : Splits f (block p j) := by
  obtain ⟨c, g, hg, he⟩ := h
  refine ⟨g j, fun x => c * ∏ l ∈ Finset.univ.erase j, g l x, hg j, ?_, ?_⟩
  · intro x y hxy
    apply congrArg (c * ·)
    refine Finset.prod_congr rfl ?_
    intro l hl
    apply hg l
    intro i hi
    apply hxy i
    rw [Finset.mem_compl, mem_block, mem_block.mp hi]
    exact (Finset.mem_erase.mp hl).1
  · intro x
    rw [he, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    ring

/-- A pivot common to all block cuts reconstructs the product, without a
nonzero assumption on every entry. -/
theorem productAlong_iff_minors (p : Fin k → Fin r) (f : Tensor D k) :
    ProductAlong p f ↔ ∀ j, MinorsVanish f (block p j) := by
  constructor
  · exact fun h j => (splits_iff_minors _ _).mp (h.splits j)
  intro h
  by_cases hz : f = 0
  · subst f
    exact ⟨0, fun _ => 0, fun _ _ _ _ => rfl, by simp⟩
  obtain ⟨u, hu⟩ := Function.ne_iff.mp hz
  change f u ≠ 0 at hu
  let g : Fin r → Tensor D k := fun j x => f (mix (block p j) x u) / f u
  refine ⟨f u, g, ?_, ?_⟩
  · intro j x y he
    have hm : mix (block p j) x u = mix (block p j) y u := by
      funext i
      by_cases hi : i ∈ block p j
      · simp [mix, mem_block.mp hi, he i hi]
      · simp [mix, (mt mem_block.mpr hi)]
    simp only [g, hm]
  intro x
  let b := fun (t : Finset (Fin r)) (i : Fin k) => if p i ∈ t then x i else u i
  have aux (t : Finset (Fin r)) : f (b t) = f u * ∏ j ∈ t, g j x := by
    induction t using Finset.induction_on with
    | empty => simp [b]
    | @insert j t hj ih =>
      have hl : mix (block p j) (b (insert j t)) u = mix (block p j) x u := by
        funext i
        by_cases hi : p i = j <;> simp [mix, b, hi]
      have hr : mix (block p j) u (b (insert j t)) = b t := by
        funext i
        by_cases hi : p i = j <;> simp [mix, b, hi, hj]
      have hp := h j (b (insert j t)) u
      rw [hl, hr, ih] at hp
      rw [Finset.prod_insert hj]
      apply (mul_right_cancel₀ hu)
      rw [hp]
      rw [mul_assoc (f u) (g j x * _), mul_right_comm (g j x), show g j x * f u = f (mix (block p j) x u) from div_mul_cancel₀ _ hu]
      ring
  simpa [b] using aux Finset.univ

/-- The scalar is absorbed into the product at positive arity.
At arity zero it records the empty matching's value. -/
def Pairing (f : Tensor D k) : Prop :=
  Even k ∧ ∃ p : Fin k → Fin (k / 2), (∀ j, (block p j).card = 2) ∧ ProductAlong p f

theorem pairing_iff_minors (f : Tensor D k) :
    Pairing f ↔ Even k ∧ ∃ p : Fin k → Fin (k / 2),
      (∀ j, (block p j).card = 2) ∧ ∀ j, MinorsVanish f (block p j) := by
  simp only [Pairing, productAlong_iff_minors]

/-- The matching test has only finite quantifiers after eliminating factors. -/
def decidePairing [Fintype D] [DecidableEq ℂ] (f : Tensor D k) : Decidable (Pairing f) := by
  letI : ∀ s, Decidable (MinorsVanish f s) := fun s => by
    unfold MinorsVanish
    infer_instance
  exact decidable_of_iff _ (pairing_iff_minors f).symm

theorem nonpairing_minor_iff (f : Tensor D k) (he : Even k) :
    ¬Pairing f ↔ ∀ p : Fin k → Fin (k / 2), (∀ j, (block p j).card = 2) →
      ∃ j x y, f x * f y ≠ f (mix (block p j) x y) * f (mix (block p j) y x) := by
  rw [pairing_iff_minors, and_iff_right he]
  simp only [MinorsVanish, not_exists, not_and, not_forall]

theorem pairing_zero (f : Tensor D 0) : Pairing f := by
  apply (pairing_iff_minors _).mpr
  exact ⟨⟨0, rfl⟩, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩

theorem pairing_two (f : Tensor D 2) : Pairing f := by
  apply (pairing_iff_minors _).mpr
  let p : Fin 2 → Fin 1 := fun _ => 0
  have hp (j : Fin 1) : block p j = Finset.univ := by
    ext i
    simp [p, Subsingleton.elim (0 : Fin 1) j]
  refine ⟨⟨1, rfl⟩, p, ?_, ?_⟩
  · intro j
    rw [hp, Finset.card_univ, Fintype.card_fin]
  · intro j
    rw [hp]
    intro x y
    have hu (a b : Fin 2 → D) : mix Finset.univ a b = a := by
      funext i
      simp [mix]
    rw [hu, hu]

theorem four_le_of_nonpairing {f : Tensor D k} (he : Even k) (hp : ¬Pairing f) :
    4 ≤ k := by
  by_cases hk : k = 0
  · subst k
    exact (hp (pairing_zero f)).elim
  by_cases hk' : k = 2
  · subst k
    exact (hp (pairing_two f)).elim
  obtain ⟨a, ha⟩ := he
  omega

/-- A nonzero tensor with no proper product decomposition. -/
def Indecomposable (f : Tensor D k) : Prop :=
  f ≠ 0 ∧ ∀ s : Finset (Fin k), 0 < s.card → s.card < k → ¬Splits f s

theorem Indecomposable.not_pairing {f : Tensor D k} (h : Indecomposable f)
    (hk : 4 ≤ k) : ¬Pairing f := by
  rintro ⟨_, p, hp, hg⟩
  let j : Fin (k / 2) := ⟨0, by omega⟩
  exact h.2 (block p j) (by rw [hp]; omega) (by rw [hp]; omega) (hg.splits j)

/-- In four positions every balanced split consists of two binary factors. -/
theorem pairing_four_iff (f : Tensor D 4) :
    Pairing f ↔ ∃ s : Finset (Fin 4), s.card = 2 ∧ Splits f s := by
  constructor
  · rintro ⟨_, p, hp, hg⟩
    exact ⟨block p 0, hp 0, hg.splits 0⟩
  rintro ⟨s, hs, g, h, hg, hh, he⟩
  let p : Fin 4 → Fin 2 := fun i => if i ∈ s then 0 else 1
  have hp0 : block p 0 = s := by
    ext i
    by_cases hi : i ∈ s <;> simp [p, hi]
  have hp1 : block p 1 = sᶜ := by
    ext i
    by_cases hi : i ∈ s <;> simp [p, hi]
  let g' : Fin 2 → Tensor D 4 := fun i => if i = 0 then g else h
  refine ⟨⟨2, rfl⟩, p, ?_, 1, g', ?_, ?_⟩
  · intro j
    change Fin 2 at j
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · exact hp0 ▸ hs
    · simp only [hp1, Finset.card_compl, Fintype.card_fin, hs]
  · intro j
    change Fin 2 at j
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hj with rfl | rfl
    · simpa [g', hp0] using hg
    · simpa [g', hp1] using hh
  · intro x
    change f x = 1 * ∏ j : Fin 2, g' j x
    simpa [Fin.prod_univ_two, g'] using he x

theorem Splits.compl {f : Tensor D k} {s : Finset (Fin k)} (h : Splits f s) :
    Splits f sᶜ := by
  obtain ⟨g, h, hg, hh, he⟩ := h
  exact ⟨h, g, hh, by simpa only [compl_compl] using hg,
    fun x => by rw [he, mul_comm]⟩

theorem singleton_split_of_nonpairing {f : Tensor D 4} (hf : f ≠ 0)
    (hp : ¬Pairing f) (hi : ¬Indecomposable f) :
    ∃ s : Finset (Fin 4), s.card = 1 ∧ Splits f s := by
  by_contra hn
  apply hi
  refine ⟨hf, ?_⟩
  intro s hs hs' hsplit
  apply hn
  have h2 : s.card ≠ 2 := fun he => hp ((pairing_four_iff f).mpr ⟨s, he, hsplit⟩)
  by_cases h1 : s.card = 1
  · exact ⟨s, h1, hsplit⟩
  · refine ⟨sᶜ, ?_, hsplit.compl⟩
    rw [Finset.card_compl, Fintype.card_fin]
    omega

/-- A table that ignores positions outside s can restrict a split to s. -/
theorem Splits.restrict {s t : Finset (Fin k)} {f : Tensor D k}
    (ht : Splits f t) (hf : DependsOn s f) : Splits f (s ∩ t) := by
  have hmix (x y : Fin k → D) : f (mix (s ∩ t) x y) = f (mix t x y) := by
    apply hf
    intro i hi
    simp [mix, hi]
  apply (splits_iff_minors _ _).mpr
  intro x y
  rw [hmix, hmix]
  exact (splits_iff_minors _ _).mp ht x y

/-- Indecomposability relative to a designated set of active positions. -/
def IndecomposableOn (s : Finset (Fin k)) (f : Tensor D k) : Prop :=
  f ≠ 0 ∧ DependsOn s f ∧
    ∀ t : Finset (Fin k), t ⊆ s → 0 < t.card → t.card < s.card → ¬Splits f t

theorem triple_of_nonpairing {f : Tensor D 4} (hf : f ≠ 0)
    (hp : ¬Pairing f) (hi : ¬Indecomposable f) :
    ∃ (s : Finset (Fin 4)) (g h : Tensor D 4), s.card = 1 ∧ DependsOn s g ∧
      IndecomposableOn sᶜ h ∧ ∀ x, f x = g x * h x := by
  obtain ⟨s, hs, g, h, hg, hh, he⟩ := singleton_split_of_nonpairing hf hp hi
  have hcard : sᶜ.card = 3 := by simp [Finset.card_compl, hs]
  have hbad (u : Finset (Fin 4)) (hu : u ⊆ sᶜ) (hc : u.card = 2) (hu' : Splits h u) : False := by
    obtain ⟨l, r, hl, hr, hlr⟩ := hu'
    apply hp
    apply (pairing_four_iff _).mpr
    refine ⟨u, hc, l, fun x => g x * r x, hl, ?_, ?_⟩
    · intro x y hxy
      have hxy' : g x = g y := by
        apply hg
        intro i hi
        exact hxy i (Finset.mem_compl.mpr (fun hmem => Finset.mem_compl.mp (hu hmem) hi))
      simp only [hxy', hr x y hxy]
    · intro x
      rw [he, hlr]
      ring
  refine ⟨s, g, h, hs, hg, ⟨?_, hh, ?_⟩, he⟩
  · intro hz
    apply hf
    funext x
    simp [he, hz]
  · intro t ht ht' ht'' hsplit
    by_cases h2 : t.card = 2
    · exact hbad t ht h2 hsplit
    · refine hbad (sᶜ \ t) Finset.sdiff_subset ?_ ?_
      · rw [Finset.card_sdiff_of_subset ht]
        omega
      · rw [Finset.sdiff_eq_inter_compl]
        exact hsplit.compl.restrict hh

section Inputs
variable {V B : Type} (F : Alphabet D)

/-- Disjoint vertices with no internal edges and any ordering of their ports. -/
def inputWiring (L : V → Fin F.count) (σ : (Σ v, Fin (F.arity (L v))) ≃ B) :
    Wiring F.degree V Empty B where
  label v := some (L v)
  pin := {
    toFun z := Sum.inr (σ z)
    invFun := Sum.elim (fun z => Empty.elim z.1) σ.symm
    left_inv := fun z => σ.symm_apply_apply z
    right_inv := by
      rintro (z | i)
      · exact Empty.elim z.1
      · exact congrArg Sum.inr (σ.apply_symm_apply i)
  }

noncomputable def inputDiagram [Fintype V] (L : V → Fin F.count)
    (σ : (Σ v, Fin (F.arity (L v))) ≃ B) : Diagram F B :=
  Diagram.ofWiring (inputWiring F L σ)

theorem inputDiagram_eval [Fintype V] [Fintype D] [DecidableEq D]
    (L : V → Fin F.count) (σ : (Σ v, Fin (F.arity (L v))) ≃ B) :
    (inputDiagram F L σ).eval = fun x => ∏ v, F.entry (L v) (fun i => x (σ ⟨v, i⟩)) := by
  funext x
  unfold inputDiagram
  rw [Diagram.eval_ofWiring, Wiring.eval, Fintype.sum_unique]
  rfl

def singleOrder (i : Fin F.count) :
    (Σ _ : Unit, Fin (F.arity i)) ≃ Fin (F.arity i) where
  toFun z := z.2
  invFun j := ⟨(), j⟩
  left_inv := by rintro ⟨⟨⟩, _⟩; rfl
  right_inv := fun _ => rfl

noncomputable def singleDiagram (i : Fin F.count) (e : Fin (F.arity i) ≃ B) : Diagram F B :=
  inputDiagram F (fun _ : Unit => i) ((singleOrder F i).trans e)

theorem singleDiagram_eval [Fintype D] [DecidableEq D] (i : Fin F.count)
    (e : Fin (F.arity i) ≃ B) (x : B → D) :
    (singleDiagram F i e).eval x = F.entry i (x ∘ e) := by
  rw [singleDiagram, inputDiagram_eval]
  simp only [Fintype.prod_unique]
  rfl

theorem single_boundary [Fintype D] [DecidableEq D] (i : Fin F.count)
    (e : Fin (F.arity i) ≃ B) :
    ∃ G : Diagram F B, ∀ x, G.eval x = F.entry i (x ∘ e) :=
  ⟨singleDiagram F i e, singleDiagram_eval F i e⟩

theorem single_eval [Fintype D] [DecidableEq D] (i : Fin F.count) :
    (inputDiagram F (fun _ : Unit => i) (singleOrder F i)).eval = F.entry i := by
  rw [inputDiagram_eval]
  funext x
  rw [Fintype.prod_unique]
  rfl

end Inputs

section Columns

variable [Fintype D] [DecidableEq D] (F : Alphabet D)

/-- Actual diagram outputs, with no passage to the linear span. -/
def Witness (n : ℕ) : Prop :=
  4 ≤ n ∧ Even n ∧ ∃ G : Diagram F (Fin n), G.eval ≠ 0 ∧ ¬Pairing G.eval

def LeastWitness (n : ℕ) : Prop :=
  Witness F n ∧ ∀ m, Witness F m → n ≤ m

/-- Any ordered product of input vertices, in particular a pair of odd
vertices, gives an explicit arity bound when it fails the matching test. -/
theorem least_le_product {V : Type} [Fintype V] (L : V → Fin F.count)
    (σ : (Σ v, Fin (F.arity (L v))) ≃ Fin k) (he : Even k)
    (f : Tensor D k) (hf : ∀ x, f x = ∏ v, F.entry (L v) (fun i => x (σ ⟨v, i⟩)))
    (hn : f ≠ 0) (hp : ¬Pairing f) : ∃ b, LeastWitness F b ∧ b ≤ k := by
  classical
  have heq : (inputDiagram F L σ).eval = f := by
    rw [inputDiagram_eval]
    exact (funext hf).symm
  have hw : Witness F k := ⟨four_le_of_nonpairing he hp, he, inputDiagram F L σ, heq.symm ▸ hn, heq.symm ▸ hp⟩
  have hex : ∃ n, Witness F n := ⟨k, hw⟩
  exact ⟨Nat.find hex, ⟨Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩, Nat.find_min' hex hw⟩

theorem least_le_input (i : Fin F.count) (he : Even (F.arity i))
    (hn : F.entry i ≠ 0) (hp : ¬Pairing (F.entry i)) :
    ∃ b, LeastWitness F b ∧ b ≤ F.arity i := by
  apply least_le_product F (fun _ : Unit => i) (singleOrder F i) he (F.entry i) _ hn hp
  intro x
  rw [Fintype.prod_unique]
  rfl

def HasQ : Prop := ∃ G : Diagram F (Fin 4), Indecomposable G.eval

theorem witness_four_of_Q (h : HasQ F) : Witness F 4 := by
  obtain ⟨G, hi⟩ := h
  exact ⟨le_rfl, ⟨2, rfl⟩, G, hi.1, hi.not_pairing le_rfl⟩

inductive Column where
  | P | H | Q | T
  deriving DecidableEq

def InColumn : Column → Prop
  | .P => ∀ n, ¬Witness F n
  | .H => ∃ n, 6 ≤ n ∧ LeastWitness F n
  | .Q => HasQ F
  | .T => Witness F 4 ∧ ¬HasQ F

theorem high_iff :
    InColumn F .H ↔ (∃ n, Witness F n) ∧ ¬Witness F 4 := by
  classical
  constructor
  · rintro ⟨n, hn, hw, hmin⟩
    exact ⟨⟨n, hw⟩, fun h => by have := hmin 4 h; omega⟩
  · rintro ⟨h, h4⟩
    have hw := Nat.find_spec h
    refine ⟨Nat.find h, ?_, hw, fun _ h' => Nat.find_min' h h'⟩
    have hn := hw.1
    obtain ⟨i, hi⟩ := hw.2.1
    have hne : Nat.find h ≠ 4 := fun he => h4 (he ▸ hw)
    omega

/-- Exhaustiveness and disjointness of the four structural columns. -/
theorem column_partition : ∃! c, InColumn F c := by
  classical
  by_cases hq : HasQ F
  · have h4 := witness_four_of_Q F hq
    refine ⟨.Q, hq, ?_⟩
    rintro (_ | _ | _ | _) hc
    · exact (hc 4 h4).elim
    · exact (((high_iff F).mp hc).2 h4).elim
    · rfl
    · exact (hc.2 hq).elim
  by_cases h4 : Witness F 4
  · refine ⟨.T, ⟨h4, hq⟩, ?_⟩
    rintro (_ | _ | _ | _) hc
    · exact (hc 4 h4).elim
    · exact (((high_iff F).mp hc).2 h4).elim
    · exact (hq hc).elim
    · rfl
  by_cases h : ∃ n, Witness F n
  · refine ⟨.H, (high_iff F).mpr ⟨h, h4⟩, ?_⟩
    rintro (_ | _ | _ | _) hc
    · obtain ⟨n, hn⟩ := h
      exact (hc n hn).elim
    · rfl
    · exact (hq hc).elim
    · exact (h4 hc.1).elim
  · refine ⟨.P, fun n hn => h ⟨n, hn⟩, ?_⟩
    rintro (_ | _ | _ | _) hc
    · rfl
    · exact (h ((high_iff F).mp hc).1).elim
    · exact (hq hc).elim
    · exact (h4 hc.1).elim

theorem triple_witness_of_T (h : InColumn F .T) :
    ∃ G : Diagram F (Fin 4), G.eval ≠ 0 ∧ ¬Pairing G.eval ∧
      ∃ (s : Finset (Fin 4)) (g t : Tensor D 4), s.card = 1 ∧ DependsOn s g ∧
        IndecomposableOn sᶜ t ∧ ∀ x, G.eval x = g x * t x := by
  obtain ⟨⟨_, _, G, hG, hp⟩, hq⟩ := h
  exact ⟨G, hG, hp, triple_of_nonpairing hG hp (fun hi => hq ⟨G, hi⟩)⟩

end Columns

end Holant.Structure
