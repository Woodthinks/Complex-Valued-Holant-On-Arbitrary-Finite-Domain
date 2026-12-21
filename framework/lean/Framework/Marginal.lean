import Framework.Purity

/-! Marginals in a fixed ambient assignment space. A discarded or dummy
coordinate is summed over, so partial trace has an explicit cardinal factor. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Holant.Framework.Ports
open scoped ComplexConjugate
variable {A D : Type} [DecidableEq A] [Fintype A]

def pair (x y : A → D) : A × Bool → D := fun p => if p.2 then y p.1 else x p.1

def side (x : A × Bool → D) (b : Bool) := fun i => x (i,b)

omit [DecidableEq A] [Fintype A] in
theorem side_pair (x : A × Bool → D) : pair (side x false) (side x true) = x := by
  funext ⟨i,b⟩; cases b <;> rfl

def both (s : Finset A) : Finset (A × Bool) := s ×ˢ Finset.univ

omit [DecidableEq A] [Fintype A] in
@[simp] theorem mem_both {p : A × Bool} {s : Finset A} :
    p ∈ both s ↔ p.1 ∈ s := by simp [both]

omit [DecidableEq A] [Fintype A] in
@[simp] theorem card_both (s : Finset A) : (both s).card = s.card * 2 := by simp [both]

omit [DecidableEq A] [Fintype A] in
theorem both_mono {s t : Finset A} (h : s ⊆ t) : both s ⊆ both t :=
  fun _ e => mem_both.mpr (h (mem_both.mp e))

omit [Fintype A] in
theorem paste_pair (s : Finset A) (x y z w : A → D) :
    paste (both s) (pair x y) (pair z w) = pair (paste s x z) (paste s y w) := by
  funext ⟨i,b⟩
  cases b <;> simp [pair,paste]

omit [Fintype A] in
theorem side_paste (s : Finset A) (x y : A × Bool → D) (b : Bool) :
    side (paste (both s) x y) b = paste s (side x b) (side y b) := by
  funext i; simp [side,paste]

omit [Fintype A] in
def exchange (s : Finset A) (D : Type) : ((A → D) × (A → D)) ≃ ((A → D) × (A → D)) :=
  Equiv.mk (fun p => (paste s p.1 p.2,paste s p.2 p.1))
    (fun p => (paste s p.1 p.2,paste s p.2 p.1))
    (by rintro ⟨x,y⟩; apply Prod.ext <;> funext i <;> by_cases h : i ∈ s <;> simp [paste,h])
    (by rintro ⟨x,y⟩; apply Prod.ext <;> funext i <;> by_cases h : i ∈ s <;> simp [paste,h])

variable [Fintype D]

def marginal (f : Table A D) (s : Finset A) : Table (A × Bool) D :=
  fun x => red f s (side x false) (side x true)

theorem marginal_pair (f : Table A D) (s : Finset A) (x y : A → D) :
    marginal f s (pair x y) = red f s x y := rfl

theorem marginal_on (f : Table A D) (s : Finset A) : On (both s) (marginal f s) := by
  intro x y e
  have eq (b : Bool) (v : A → D) :
      paste s (side x b) v = paste s (side y b) v := by
    funext i; by_cases hi : i ∈ s
    · simp [paste,hi,side,e (i,b) (mem_both.mpr hi)]
    · simp [paste,hi]
  simp only [marginal,red,eq]

theorem marginal_ne {f : Table A D} (s : Finset A) (nz : f ≠ 0) : marginal f s ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp nz
  exact fun e => diag_ne s _ hx (congrFun e (pair x x))

theorem sum_paste (s : Finset A) (f : (A → D) → ℂ) :
    ∑ x : A → D, ∑ y : A → D, f (paste s x y) =
      (Fintype.card (A → D) : ℂ) * ∑ x, f x := by
  have e := Equiv.sum_comp (exchange s D) (fun p => f p.1)
  simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← Finset.mul_sum] at e
  exact e

theorem nested (f : Table A D) {s t : Finset A} (le : t ⊆ s) (x y : A → D) :
    ∑ b : A → D, red f s (paste t x b) (paste t y b) =
    (Fintype.card (A → D) : ℂ) * red f t x y := by
  have e (u b d : A → D) : paste s (paste t u b) d = paste t u (paste s b d) := by
    funext i
    by_cases h : i ∈ t
    · simp [paste,h,le h]
    · simp [paste,h]
  simp only [red,e]
  exact sum_paste s (fun z => f (paste t x z) * conj (f (paste t y z)))

theorem partial_trace (f : Table A D) {s t : Finset A} (le : t ⊆ s) (x : A × Bool → D) :
    ∑ b : A → D, marginal f s (paste (both t) x (pair b b)) =
    (Fintype.card (A → D) : ℂ) * marginal f t x := by
  simp only [marginal,side_paste]
  exact nested f le _ _

end Holant.Framework.Ports
