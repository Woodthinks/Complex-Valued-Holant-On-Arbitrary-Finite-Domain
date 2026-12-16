import Holant.CookFill
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# Boolean forbidden pairs with an exact cardinality

A site contributes one vertex for each possible letter. Conflicts join
different letters of one site and every pair violating a constraint.
An independent set of the requested size must select one letter per site.
The vertex enumeration is a parameter of the bijection.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook

variable {V S K : Type} [Fintype V] [Fintype S] [Fintype K]

def weight (σ : V → Bool) : ℕ := ∑ i, if σ i then 1 else 0

def independent (bad : V → V → Prop) (m : ℕ) (σ : V → Bool) : Prop :=
  weight σ = m ∧ ∀ i j, σ i = true → σ j = true → ¬ bad i j

open scoped Classical

def sets (bad : V → V → Prop) (m : ℕ) : ℕ := models (independent bad m)

theorem weight_card (σ : V → Bool) :
    Fintype.card {i // σ i = true} = weight σ := by
  rw [Fintype.card_subtype, weight,Finset.sum_boole,Nat.cast_id]

theorem weight_le (σ : V → Bool) : weight σ ≤ Fintype.card V :=
  (weight_card σ).symm.le.trans (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)

section
variable (code : V ≃ S × K) (r : S → S → K → K → Prop)
def conflict (i j : V) : Prop :=
  ((code i).1 = (code j).1 ∧ (code i).2 ≠ (code j).2) ∨
  ¬r (code i).1 (code j).1 (code i).2 (code j).2

def assignment (f : S → K) : Prop := ∀ i j, r i j (f i) (f j)

def chooseLetters (f : S → K) : V → Bool := fun i => decide ((code i).2 = f (code i).1)

omit [Fintype V] [Fintype S] [Fintype K] in
theorem selected (f : S → K) (i : V) :
    chooseLetters code f i = true ↔ (code i).2 = f (code i).1 := by
  simp [chooseLetters]

def sectionEquiv (f : S → K) : {i // chooseLetters code f i = true} ≃ S where
  toFun i := (code i.val).1
  invFun s := ⟨code.symm (s,f s), by rw [selected,code.apply_symm_apply]⟩
  left_inv i := by
    apply Subtype.ext
    exact code.injective (by rw [code.apply_symm_apply]; exact Prod.ext rfl ((selected code f i.val).mp i.property).symm)
  right_inv i := by simp

omit [Fintype K] in
theorem chooses_iff (f : S → K) :
    independent (conflict code r) (Fintype.card S) (chooseLetters code f) ↔ assignment r f := by
  constructor
  · intro h i j
    have g := h.2 (code.symm (i,f i)) (code.symm (j,f j))
      (by rw [selected,code.apply_symm_apply]) (by rw [selected,code.apply_symm_apply])
    unfold conflict at g
    rw [code.apply_symm_apply,code.apply_symm_apply] at g
    exact of_not_not (fun e => g (Or.inr e))
  · intro hf
    refine ⟨(weight_card _).symm.trans (Fintype.card_congr (sectionEquiv code f)),?_⟩
    intro i j hi hj
    rw [selected] at hi hj
    unfold conflict
    rw [hi,hj]
    exact fun h => h.elim (fun e => e.2 (congrArg f e.1)) (fun e => e (hf _ _))

omit [Fintype K] in
theorem unique_letters {σ : V → Bool}
    (h : independent (conflict code r) (Fintype.card S) σ) :
    ∃ f, chooseLetters code f = σ := by
  let project := fun i : {i // σ i = true} => (code i.val).1
  have hp : Function.Injective project := by
    intro i j hij
    refine Subtype.ext (code.injective (Prod.ext hij ?_))
    exact of_not_not (fun e => h.2 _ _ i.property j.property (Or.inl ⟨hij,e⟩))
  let e := Equiv.ofBijective project ((Fintype.bijective_iff_injective_and_card project).mpr
    ⟨hp,(weight_card _).trans h.1⟩)
  let f := fun s => (code (e.symm s).val).2
  refine ⟨f,?_⟩
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [selected]
  constructor
  · intro h2
    have h1 : (code (e.symm (code i).1).val).1 = (code i).1 :=
      e.apply_symm_apply _
    have eq : i = (e.symm (code i).1).val := code.injective (Prod.ext h1.symm h2)
    exact eq.symm ▸ (e.symm (code i).1).property
  · intro hi
    have hu : e.symm (code i).1 = ⟨i,hi⟩ := e.symm_apply_apply ⟨i,hi⟩
    unfold f
    rw [hu]

def bijection : {f // assignment r f} ≃
    {σ // independent (conflict code r) (Fintype.card S) σ} :=
  Equiv.ofBijective
    (fun f => ⟨chooseLetters code f.val,(chooses_iff code r f.val).mpr f.property⟩) (by
      constructor
      · intro f g eq
        have e : chooseLetters code f.val = chooseLetters code g.val := congrArg Subtype.val eq
        apply Subtype.ext
        funext s
        have h : chooseLetters code g.val (code.symm (s,f.val s)) = true := by
          rw [← e,selected,code.apply_symm_apply]
        rw [selected,code.apply_symm_apply] at h
        exact h
      · intro σ
        obtain ⟨f,hf⟩ := unique_letters code r σ.property
        exact ⟨⟨f,(chooses_iff code r f).mp (hf.symm ▸ σ.property)⟩,Subtype.ext hf⟩)

theorem count_sets : sets (conflict code r) (Fintype.card S) = models (assignment r) :=
  models_equiv (bijection code r).symm

end
end Holant.Cook
