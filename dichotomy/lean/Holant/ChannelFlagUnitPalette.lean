import Holant.ChannelFlagUnitPhase

/-! Diagonal unit phases at the chosen place and integral changes of basis. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
namespace Holant.Channel.Filtration.Local
open Matrix Finset
open scoped Classical

variable {k I D : Type} [Field k]
    {v : Descent.Place k} {M : Finset ℂ}

def UnitPhase (v : Descent.Place k) (a : ℂ) := star a * a = 1 ∧ v.A.valuation a = 1

theorem UnitPhase.conj {a : ℂ} (h : UnitPhase v a) : v.A.valuation (star a) = 1 := by
  have e := congrArg v.A.valuation h.1
  rwa [map_mul,h.2,mul_one,map_one] at e

variable [Fintype I] [Fintype D] [DecidableEq D] {p : I → D → D} {f : Data ℂ I D}

def UnitPalette (v : Descent.Place k) (M : Finset ℂ) (p : I → D → D) (f : Data ℂ I D) : Prop :=
  ∀ t, ∃ (z : ℂ) (a : I → D → ℂ), UnitPhase v z ∧ (∀ i j,UnitPhase v (a i j)) ∧
    ∀ x,z * (phaseProduct a x * part p t f x) ∈ M

def EntryPalette (M : Finset ℂ) (f : Data ℂ I D) : Prop :=
  ∀ x, ∃ z : ℂ, star z * z = 1 ∧ z * f x ∈ M

omit [Fintype D] [DecidableEq D] in
theorem UnitPhase.prod {a : I → D → ℂ} (h : ∀ i j,UnitPhase v (a i j)) (x : I → D) :
    UnitPhase v (phaseProduct a x) := by
  constructor
  · rw [phaseProduct_conj]
    exact phaseProduct_pair (fun i j => (h i j).1) x
  unfold phaseProduct
  rw [map_prod]
  exact prod_eq_one fun i _ => (h i (x i)).2

theorem UnitPhase.mul {a b : ℂ} (h : UnitPhase v a) (g : UnitPhase v b) :
    UnitPhase v (a*b) := by
  constructor
  · rw [star_mul',mul_mul_mul_comm,h.1,g.1,one_mul]
  rw [map_mul,h.2,g.2,one_mul]

omit [Fintype D] in
theorem UnitPalette.at_row (h : UnitPalette v M p f) (x : I → D) :
    ∃ z : ℂ,UnitPhase v z ∧ z * f x ∈ M := by
  obtain ⟨z,a,hz,ha,ht⟩ := h (labels p x)
  refine ⟨_,hz.mul (UnitPhase.prod ha x),?_⟩
  rw [mul_assoc]
  simpa only [part,ite_true] using ht x

omit [Fintype D] in
theorem UnitPalette.entries (h : UnitPalette v M p f) : EntryPalette M f := by
  intro x
  obtain ⟨z,hz,ht⟩ := h.at_row x
  exact ⟨z,hz.1,ht⟩

variable [DecidableEq I] {N : ℕ}

theorem Accept.adjust (hM : Accept D I M v)
    (x y : Data v.A I D) (hd : v.A.subtype ∘ y = adj (v.A.subtype ∘ x))
    (h : Anchor p (v.A.subtype ∘ x) (v.A.subtype ∘ y))
    {z : ℂ} {a : I → D → ℂ} (hz : UnitPhase v z) (ha : ∀ i j,UnitPhase v (a i j))
    (ht : ∀ s,z * (phaseProduct a s * (x s : ℂ)) ∈ M) :
    Anchor p (v.reduce ∘ x) (v.reduce ∘ y) := by
  let b := fun i j => star (a i j)
  let A : I → D → v.A := fun i j => ⟨_,(v.A.valuation_le_one_iff _).mp (ha i j).2.le⟩
  let B : I → D → v.A := fun i j => ⟨_,(v.A.valuation_le_one_iff _).mp (ha i j).conj.le⟩
  have eq {L : Type} [Field L] (ρ : v.A →+* L) (T : I → D → v.A) (r : Data v.A I D) :
      ρ ∘ (phaseProduct T * r) = phaseProduct (fun i j => ρ (T i j)) * (ρ ∘ r) := by
    funext s
    simp only [Function.comp_apply,Pi.mul_apply,phaseProduct,map_mul,map_prod]
  have ht₁ : v.A.subtype ∘ (phaseProduct A * x) = phaseProduct a * (v.A.subtype ∘ x) :=
    eq v.A.subtype A x
  have ht₂ : v.A.subtype ∘ (phaseProduct B * y) = phaseProduct b * (v.A.subtype ∘ y) :=
    eq v.A.subtype B y
  have e₁ : ∀ i j,a i j * b i j = 1 := fun i j => (mul_comm _ _).trans (ha i j).1
  have e₂ : ∀ i j,v.reduce (A i j) * v.reduce (B i j) = 1 := by
    intro i j
    rw [← map_mul,← map_one v.reduce]
    exact congrArg v.reduce (Subtype.ext (e₁ i j))
  apply Anchor.undiagonal e₂
  rw [← eq,← eq]
  refine hM.slice _ _ ?_ ?_ hz.2 hz.conj ?_
  · rw [ht₁,ht₂,hd]
    funext s
    simp only [Pi.mul_apply,adj,star_mul',phaseProduct_conj,b]
  · rw [ht₁,ht₂]
    exact h.diagonal e₁
  intro s
  change z * (v.A.subtype ∘ (phaseProduct A * x)) s ∈ M
  rw [ht₁]
  exact ht s

theorem Approved.adjust (hM : Approved D I M N) (hp : N < ringChar k)
    (x y : Data v.A I D) (hd : v.A.subtype ∘ y = adj (v.A.subtype ∘ x))
    (h : Anchor p (v.A.subtype ∘ x) (v.A.subtype ∘ y))
    {z : ℂ} {a : I → D → ℂ} (hz : UnitPhase v z) (ha : ∀ i j,UnitPhase v (a i j))
    (ht : ∀ s,z * (phaseProduct a s * (x s : ℂ)) ∈ M) :
    Anchor p (v.reduce ∘ x) (v.reduce ∘ y) :=
  Accept.adjust (hM k v hp) x y hd h hz ha ht

end Holant.Channel.Filtration.Local
