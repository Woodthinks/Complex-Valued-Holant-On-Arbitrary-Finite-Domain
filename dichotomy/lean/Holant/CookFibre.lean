import Holant.CookEmbed

/-!
# Gates acting on a disjoint sum of sectors

Only two-wire transitions staying within a single sector have nonzero
entries. Each sector can have its own local alphabet and dimension.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.TwoWire.Fibre
open scoped Classical Kronecker

variable {I Y : Type} {B : I → Type}

def pair (l : I) (p : B l × B l) : (Σ l, B l) × (Σ l, B l) :=
  (⟨l,p.1⟩,⟨l,p.2⟩)

theorem pair_inj (l : I) : Function.Injective (pair (B := B) l) := by
  intro x y h
  simpa [pair,Prod.ext_iff] using h

variable [Fintype I] [∀ l, Fintype (B l)]
variable (V : ∀ l, Gate (B l))

def direct : Gate (Σ l, B l) :=
  Matrix.of fun x y => ∑ l, ∑ p : B l × B l, ∑ q : B l × B l,
    if x = pair l p ∧ y = pair l q then V l p q else 0

theorem direct_same (l : I) (p q : B l × B l) :
    direct V (pair l p) (pair l q) = V l p q := by
  rw [direct,Matrix.of_apply,Finset.sum_eq_single_of_mem l (Finset.mem_univ l)]
  · simp only [(pair_inj l).eq_iff]
    rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ p)]
    · simp
    intro p' _ h
    simp [Ne.symm h]
  intro m _ h
  have e (r : B m × B m) : pair l p ≠ pair m r :=
    fun t => h (congrArg (fun x => x.1.1) t).symm
  simp [e]

theorem direct_ne {x y : (Σ l, B l) × (Σ l, B l)} (h : x.1.1 ≠ x.2.1) :
    direct V x y = 0 := by
  have ne (l : I) (p : B l × B l) : x ≠ pair l p := by
    rintro rfl
    exact h rfl
  simp [direct,ne]

theorem direct_control [∀ l, DecidableEq (B l)] (x y u v : Σ l, B l) :
    direct (B := B) (fun _ => 1) (x,y) (u,v) =
      if x = u ∧ y = v ∧ x.1 = y.1 then 1 else 0 := by
  by_cases e : x.1 = y.1
  · obtain ⟨k,a⟩ := x
    obtain ⟨l,b⟩ := y
    change k = l at e
    subst l
    change direct (B := B) (fun _ => 1) (pair k (a,b)) (u,v) = _
    rw [direct,Matrix.of_apply,Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp only [(pair_inj k).eq_iff]
      rw [Finset.sum_eq_single_of_mem (a,b) (Finset.mem_univ _)]
      · simp only [true_and,Matrix.one_apply]
        rw [Finset.sum_eq_single_of_mem (a,b) (Finset.mem_univ _)]
        · simp [pair,eq_comm]
        intro q _ h
        simp [Ne.symm h]
      intro q _ h
      simp [Ne.symm h]
    intro l _ h
    have ne (p : B l × B l) : pair (B := B) k (a,b) ≠ pair l p :=
      fun t => h (congrArg (fun x => x.1.1) t).symm
    simp [ne]
  · rw [direct_ne _ e]
    simp [e]

def into (i : ∀ l, Matrix Y (B l) ℂ) : Matrix Y (Σ l, B l) ℂ :=
  Matrix.of fun y t => i t.1 y t.2

def out (j : ∀ l, Matrix (B l) Y ℂ) : Matrix (Σ l, B l) Y ℂ :=
  Matrix.of fun t y => j t.1 t.2 y

variable (i : ∀ l, Matrix Y (B l) ℂ) (j : ∀ l, Matrix (B l) Y ℂ)

omit [Fintype I] [∀ l, Fintype (B l)] in
theorem retract [Fintype Y] [DecidableEq I] [∀ l, DecidableEq (B l)]
    (ji : ∀ l, j l * i l = 1) (orth : ∀ l m, l ≠ m → j l * i m = 0) :
    out j * into i = 1 := by
  ext ⟨l,p⟩ ⟨m,q⟩
  change (j l * i m) p q = _
  by_cases e : l = m
  · subst m
    simp [ji,Matrix.one_apply]
  · rw [orth _ _ e,Matrix.zero_apply,Matrix.one_apply,ite_eq_right]
    exact fun h => e (congrArg Sigma.fst h)

theorem direct_form (a b : (Σ l, B l) × (Σ l, B l) → ℂ) :
    (∑ x, ∑ y, a x * direct V x y * b y) =
      ∑ l, ∑ p : B l × B l, ∑ q : B l × B l,
        a (pair l p) * V l p q * b (pair l q) := by
  simp only [direct,Matrix.of_apply,Finset.mul_sum,Finset.sum_mul]
  conv_lhs =>
    enter [2,x]
    rw [Finset.sum_comm]
    enter [2,l]
    rw [Finset.sum_comm]
    enter [2,p]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_eq_single_of_mem (pair l p) (Finset.mem_univ _)]
  · simp [mul_ite,ite_mul]
  intro x _ h
  simp [h]

theorem embed_direct :
    embed (into i) (out j) (direct V) = ∑ l, embed (i l) (j l) (V l) := by
  ext x y
  rw [embed_apply,Matrix.sum_apply]
  rw [direct_form V (fun u => (into i ⊗ₖ into i) x u) (fun v => (out j ⊗ₖ out j) v y)]
  simp only [embed_apply]
  rfl

end Holant.Cook.TwoWire.Fibre
