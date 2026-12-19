import Holant.ClassicalPositive

/-!
# Diagonal realization of weighted equivalence classes

An injective enumeration of disjoint positive-weight classes defines
a matched state. The shared factor in each block is one-dimensional,
and the two spectator distributions are independent copies of the
normalized class weights.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.ClassicalSum

open Channel Matrix
open scoped Classical

variable {X I : Type} [Fintype X] [Fintype I]

def amplitude (w : I → ℝ) (hw : ∀ i, 0 < w i) (ht : 0 < ∑ i, w i) :
    Amplitudes I where
  val i := Real.sqrt (w i / ∑ j, w j)
  positive i := Real.sqrt_pos.mpr (div_pos (hw i) ht)
  norm := by
    simp only [Real.sq_sqrt (div_pos (hw _) ht).le,← Finset.sum_div,div_self ht.ne']

theorem amplitude_mass (w : I → ℝ) (hw : ∀ i, 0 < w i) (ht : 0 < ∑ i, w i) (i : I) :
    (amplitude w hw ht).mass i = ((w i / (∑ j, w j) : ℝ) : ℂ) := by
  simp only [Amplitudes.mass,Amplitudes.coeff,amplitude,← Complex.ofReal_pow,
    Real.sq_sqrt (div_pos (hw i) ht).le]

def trivialAmplitude : Amplitudes (Fin 1) where
  val _ := 1
  positive _ := one_pos
  norm := by simp

def standard [DecidableEq I] (e : I → X) (h : Function.Injective e) : Frame X I where
  vec i x := if e i = x then 1 else 0
  orth i j := by
    simp [dotProduct,h.eq_iff,eq_comm]

/-- The table entry on a pair in one class is the product of their weights. -/
structure Classes (X : Type) where
  n : ℕ
  b : Fin n → ℕ
  slot : ∀ i, Fin (b i) → X
  index : ∀ i j x y, slot i x = slot j y → i = j
  injective : ∀ i, Function.Injective (slot i)
  wt : ∀ i, Fin (b i) → ℝ
  positive : ∀ i j, 0 < wt i j
  inhabited : ∀ i, Nonempty (Fin (b i))

namespace Classes

variable (P : Classes X)

abbrev total (i : Fin P.n) := ∑ j, P.wt i j

abbrev mass := ∑ i, P.total i ^ 2

omit [Fintype X] in
theorem total_pos (i : Fin P.n) : 0 < P.total i := by
  obtain ⟨j⟩ := P.inhabited i
  exact Finset.sum_pos (fun j _ => P.positive i j) ⟨j,Finset.mem_univ _⟩

omit [Fintype X] in
theorem mass_pos (i : Fin P.n) : 0 < P.mass :=
  Finset.sum_pos (fun j _ => pow_pos (P.total_pos j) _) ⟨i,Finset.mem_univ _⟩

abbrev Index := Σ i, Fin 1 × Fin (P.b i)

def place (z : P.Index) : X := P.slot z.1 z.2.2

omit [Fintype X] in
theorem place_injective : Function.Injective P.place := by
  rintro ⟨i,x,b⟩ ⟨j,y,c⟩ h
  have e := P.index i j b c h
  subst j
  have hbc : b = c := P.injective i h
  subst c
  rw [Subsingleton.elim x y]

def blocks (hm : 0 < P.mass) : Blocks X X where
  n := P.n
  a _ := 1
  b := P.b
  c := P.b
  p := amplitude (fun i => P.total i ^ 2) (fun i => pow_pos (P.total_pos i) _) hm
  eta _ := trivialAmplitude
  beta i := amplitude (P.wt i) (P.positive i) (P.total_pos i)
  theta i := amplitude (P.wt i) (P.positive i) (P.total_pos i)
  L := standard P.place P.place_injective
  R := standard P.place P.place_injective

variable (hm : 0 < P.mass)

theorem blocks_wt (i : Fin P.n) (b c : Fin (P.b i)) :
    (P.blocks hm).wt i b c (0 : Fin 1) (0 : Fin 1) =
      (P.mass : ℂ)⁻¹ * (↑(P.wt i b * P.wt i c) : ℂ) := by
  change (amplitude (fun i => P.total i ^ 2) (fun i => pow_pos (P.total_pos i) _) hm).mass i *
    (amplitude (P.wt i) (P.positive i) (P.total_pos i)).mass b *
    (amplitude (P.wt i) (P.positive i) (P.total_pos i)).mass c *
    (1 : ℂ) * 1 = _
  rw [amplitude_mass,amplitude_mass,amplitude_mass,mul_one,mul_one]
  have ht : (P.total i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (P.total_pos i).ne'
  have hx : (P.mass : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  change (↑((P.total i)^2 / P.mass) : ℂ) * ↑(P.wt i b / P.total i) *
    ↑(P.wt i c / P.total i) = _
  rw [Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_mul]
  field_simp

theorem summand (i : Fin P.n) (b c : Fin (P.b i)) (x y z w : X) :
    ((P.blocks hm).wt i b c (0 : Fin 1) (0 : Fin 1) •
      (P.blocks hm).pair i b c (0 : Fin 1) (0 : Fin 1)) (x,y) (z,w) =
    if P.slot i b = x ∧ P.slot i c = y ∧ P.slot i b = z ∧ P.slot i c = w then
      (P.mass : ℂ)⁻¹ * ↑(P.wt i b * P.wt i c) else 0 := by
  rw [P.blocks_wt]
  simp only [Matrix.smul_apply,smul_eq_mul,Blocks.pair,Matrix.kronecker_apply,Frame.unit_apply]
  have h (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d] (z : ℂ) :
      z * (((if a then 1 else 0) * star (if c then 1 else 0 : ℂ)) *
        ((if b then 1 else 0) * star (if d then 1 else 0 : ℂ))) =
        if a ∧ b ∧ c ∧ d then z else 0 := by
    by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
      simp [ha,hb,hc,hd]
  exact h _ _ _ _ _

theorem entry (x y z w : X) :
    (P.blocks hm).rho (x,y) (z,w) = ∑ i, ∑ b, ∑ c,
      if P.slot i b = x ∧ P.slot i c = y ∧ P.slot i b = z ∧ P.slot i c = w then
        (P.mass : ℂ)⁻¹ * ↑(P.wt i b * P.wt i c) else 0 := by
  rw [Blocks.expansion]
  simp only [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  change (∑ a : Fin 1, ∑ d : Fin 1,
    ((P.blocks hm).wt i b c a d • (P.blocks hm).pair i b c a d) (x,y) (z,w)) = _
  rw [Fin.sum_univ_one,Fin.sum_univ_one]
  exact P.summand hm i b c x y z w

theorem diagonal : Diagonal (P.blocks hm).rho := by
  rintro ⟨x,y⟩ ⟨z,w⟩ h
  rw [P.entry hm]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro c _
  apply ite_eq_right
  rintro ⟨hx,hy,hz,hw⟩
  exact h (Prod.ext (hx.symm.trans hz) (hy.symm.trans hw))

theorem diagonal_value (i : Fin P.n) (b c : Fin (P.b i)) :
    (P.blocks hm).rho (P.slot i b,P.slot i c) (P.slot i b,P.slot i c) =
      (P.mass : ℂ)⁻¹ * ↑(P.wt i b * P.wt i c) := by
  rw [P.entry hm,Finset.sum_eq_single i]
  · simp [P.injective i |>.eq_iff,ite_and]
  · intro j _ hji
    apply Finset.sum_eq_zero
    intro b' _
    apply Finset.sum_eq_zero
    intro c' _
    exact ite_eq_right (fun h => hji (P.index j i b' b h.1))
  exact fun h => (h (Finset.mem_univ _)).elim

theorem tested (g : X → X → ℝ)
    (cover : ∀ x y, g x y ≠ 0 → ∃ i b c, P.slot i b = x ∧ P.slot i c = y)
    (eqn : ∀ i b c, g (P.slot i b) (P.slot i c) = P.wt i b * P.wt i c) :
    Tested g := by
  intro x y h
  obtain ⟨i,_,_,_,_⟩ := cover _ _ h
  have hpos := P.mass_pos i
  refine ⟨(P.blocks hpos).rho,(P.mass : ℂ)⁻¹,
    inv_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),⟨_,rfl⟩,P.diagonal hpos,?_⟩
  intro u v
  by_cases hs : g u v = 0
  · rw [P.entry hpos,hs,Complex.ofReal_zero,mul_zero]
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    apply ite_eq_right
    rintro ⟨rfl,rfl,_,_⟩
    exact (mul_pos (P.positive j a) (P.positive j b)).ne' ((eqn j a b).symm.trans hs)
  obtain ⟨j,a,b,rfl,rfl⟩ := cover _ _ hs
  rw [eqn]
  exact P.diagonal_value hpos j a b

end Classes

end Holant.ClassicalSum

