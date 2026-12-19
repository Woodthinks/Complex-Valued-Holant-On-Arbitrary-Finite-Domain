import Holant.QuadraticPauli

/-!
# Specialization of the Pauli calculation

An integral presentation contains both the ket and the dual fixed in the
original complex embedding. All identities used after reduction are polynomial.
In particular, multiplying the eigenline equation by the expectation removes
the conditional hypothesis from that equation. A nonzero image then permits
cancellation in the target field.
-/

set_option autoImplicit false

namespace Holant.Quadratic

variable {R G B K : Type} [CommRing R] [AddCommGroup G] [AddCommGroup B] [Field K]

/-- Data and the classical positive-table test in a certifying frame. -/
structure Model (R G B : Type) [CommRing R] [AddCommGroup G] [AddCommGroup B]
    [Fintype G] where
  embed : R →+* ℂ
  injective : Function.Injective embed
  chars : Characters G B ℂ
  chi : B → G → R
  realization : ∀ b x, embed (chi b x) = chars.val b x
  ket : G → R
  dual : G → R
  adjoint : ∀ x, embed (dual x) = star (embed (ket x))
  norm : ∑ x, Complex.normSq (embed (ket x)) = 1
  test : BlockRankOne (chars.mass (fun x => embed (ket x)))

namespace Model

variable [Fintype G] (M : Model R G B)

theorem add (b : B) (x y : G) : M.chi b (x+y) = M.chi b x * M.chi b y := by
  apply M.injective
  rw [map_mul,M.realization,M.realization,M.realization,M.chars.add]

theorem left (b c : B) (x : G) : M.chi (b+c) x = M.chi b x * M.chi c x := by
  apply M.injective
  rw [map_mul,M.realization,M.realization,M.realization,M.chars.left]

theorem zero (b : B) : M.chi b 0 = 1 := by
  apply M.injective
  rw [M.realization,M.chars.zero,map_one]

theorem zero_left (x : G) : M.chi 0 x = 1 := by
  apply M.injective
  rw [M.realization,M.chars.zero_left,map_one]

def line (a : G) (b : B) : R := ∑ x, M.dual (x+a) * M.chi b x * M.ket x

theorem embedded (a : G) (b : B) :
    M.embed (M.line a b) = M.chars.expectation (fun x => M.embed (M.ket x))
      (fun x => star (M.embed (M.ket x))) a b := by
  simp only [line,map_sum,map_mul,M.realization,M.adjoint,Characters.expectation]

theorem normalization : ∑ x, M.dual x * M.ket x = 1 := by
  have he : M.line 0 0 = 1 := M.injective
    ((M.embedded 0 0).trans ((M.chars.origin (fun x => M.embed (M.ket x)) M.norm).trans
      (map_one M.embed).symm))
  simpa only [line,zero_left,add_zero,mul_one] using he

variable [Fintype B]

theorem orthogonal {x : G} (hx : x ≠ 0) : ∑ b, M.chi b x = 0 := by
  apply M.injective
  simp only [map_sum,M.realization,M.chars.orthogonal hx,map_zero]

theorem line_equation (a x : G) (b : B) :
    M.line a b * (M.chi b x * M.ket x) = M.line a b * (M.line a b * M.ket (x+a)) := by
  apply M.injective
  simp only [map_mul,M.realization,M.embedded]
  let v := fun t => M.embed (M.ket t)
  by_cases h : M.chars.expectation v (fun t => star (v t)) a b = 0
  · simp only [v] at h
    rw [h,zero_mul,zero_mul]
  · exact congrArg (_ * ·) (M.chars.eigenlines v M.norm M.test a b h x)

variable (ρ : R →+* K) (hB : (Fintype.card B : K) ≠ 0)

/-- Prime-to-cardinality reduction retains all separating characters. -/
def reduced : Characters G B K where
  val b x := ρ (M.chi b x)
  nz b x := by
    have he : ρ (M.chi b x) * ρ (M.chi b (-x)) = 1 := by
      rw [← map_mul,← M.add,add_neg_cancel,M.zero,map_one]
    exact left_ne_zero_of_mul_eq_one he
  add b x y := by rw [M.add,map_mul]
  left b c x := by rw [M.left,map_mul]
  separates := by
    intro x hx
    by_contra! h
    have he := congrArg ρ (M.orthogonal hx)
    simp only [map_sum,h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      mul_one,map_zero,hB] at he

theorem reduced_line (a : G) (b : B) :
    (M.reduced ρ hB).expectation (ρ ∘ M.ket) (ρ ∘ M.dual) a b = ρ (M.line a b) := by
  simp only [line,Characters.expectation,Function.comp_apply,map_sum,map_mul,reduced]

theorem reduced_eigenlines :
    (M.reduced ρ hB).Eigenlines (ρ ∘ M.ket) (ρ ∘ M.dual) := by
  intro a b hn x
  rw [M.reduced_line] at hn ⊢
  apply mul_left_cancel₀ hn
  have he := congrArg ρ (M.line_equation a x b)
  simpa only [map_mul,Function.comp_apply,reduced] using he

omit [Fintype B] in
theorem anchor : ∃ y, ρ (M.dual y) ≠ 0 ∧ ρ (M.ket y) ≠ 0 := by
  have he := congrArg ρ M.normalization
  rw [map_sum,map_one] at he
  by_contra! h
  apply (zero_ne_one : (0:K) ≠ 1)
  exact (Finset.sum_eq_zero fun x _ => by
    rw [map_mul]
    by_cases hx : ρ (M.dual x) = 0
    · rw [hx,zero_mul]
    · rw [h x hx,mul_zero]).symm.trans he

include hB in
theorem reduced_chart {y : G} (hy : ρ (M.dual y) ≠ 0) : Chart (ρ ∘ M.ket) y :=
  let ⟨_,_,hx⟩ := M.anchor ρ
  (M.reduced ρ hB).chart hB (M.reduced_eigenlines ρ hB) hy hx

include hB in
theorem has_chart : ∃ y, Chart (ρ ∘ M.ket) y := by
  obtain ⟨y,hy,_⟩ := M.anchor ρ
  exact ⟨y,M.reduced_chart ρ hB hy⟩

end Model

namespace Chart

variable {v : G → K} {y : G}

theorem recenter (T : Chart v y) {z : G} (hz : v z ≠ 0) : Chart v z := by
  refine ⟨hz,?_⟩
  intro u hu
  have hm := T.H.sub_mem ((T.live_iff _).mp hu) ((T.live_iff _).mp hz)
  rw [show z+u-y-(z-y) = u by abel] at hm
  exact T.shift _ hm

variable (v : G → K) [DecidableEq K] (letters : List G) (full : ∀ x, x ∈ letters)
  (h : ∃ y, Chart v y)

/-- Select an origin using the reduced ket alone. -/
def reference : G := (letters.find? (fun x => decide (v x ≠ 0))).getD 0

include full h in
theorem at_reference : Chart v (reference v letters) := by
  obtain ⟨y,T⟩ := h
  apply T.recenter
  unfold reference
  cases he : letters.find? (fun x => decide (v x ≠ 0)) with
  | none => exact False.elim (List.find?_eq_none.mp he y (full y) (decide_eq_true T.nz))
  | some a => simpa only [Option.getD_some,decide_eq_true_eq] using List.find?_some he

variable [Fintype G] {b : ℕ} (hG : Fintype.card G ≤ b)

/-- The data needed by the local solver are the ket and the local domain list.
The characteristic-zero presentation occurs only in the proof of the promise. -/
def compile : Weight G K b := (at_reference v letters full h).weight hG

theorem compile_correct (z : G) : (compile v letters full h hG).val z = v z :=
  (at_reference v letters full h).weight_val hG z

end Chart

end Holant.Quadratic

