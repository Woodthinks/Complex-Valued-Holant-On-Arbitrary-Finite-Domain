import Holant.FiniteCovers
import Holant.Regular

/-! The bouquet passing set is the regular image of the real points of
one explicitly finite system of complex polynomial equations. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Directed
open Interpolation
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The first bit selects the input or its representative. The second
bit selects a real or imaginary coordinate. -/
abbrev PairCoordinates (D : Type) := Bool × Variables D

def readPairTensor (rep dual : Bool) (x : PairCoordinates D → ℂ) : Four D :=
  fun j => x (rep,false,j) + (if dual then -Complex.I else Complex.I) * x (rep,true,j)

omit [Fintype D] [DecidableEq D] in
theorem readPairTensor_regular (rep dual : Bool) (j : Port → D) :
    Regular (fun x : PairCoordinates D → ℂ => readPairTensor rep dual x j) :=
  (Regular.var _).add ((Regular.const _).mul (Regular.var _))

def realPoints (f : Set (PairCoordinates D → ℂ)) : Set (PairCoordinates D → ℂ) :=
  {x | x ∈ f ∧ ∀ i, star (x i) = x i}

omit [Fintype D] [DecidableEq D] in
private theorem conjugate_read {x : PairCoordinates D → ℂ}
    (hx : ∀ i, star (x i) = x i) (rep : Bool) :
    readPairTensor rep true x = star (readPairTensor rep false x) := by
  funext j
  have hI : star Complex.I = -Complex.I := Complex.conj_I
  simp only [readPairTensor, Bool.false_eq_true, ite_true, ite_false, Pi.star_apply, star_add, star_mul', hx, hI]

private def encodePair (T U : Four D) : PairCoordinates D → ℂ :=
  fun ⟨r,b,j⟩ =>
    let V := if r then U else T
    if b then (V j).im else (V j).re

omit [Fintype D] [DecidableEq D] in
private theorem encode_real (T U : Four D) : ∀ i, star (encodePair T U i) = encodePair T U i := by
  rintro ⟨r,b,j⟩
  cases b <;> simp [encodePair]

omit [Fintype D] [DecidableEq D] in
private theorem encode_read (T U : Four D) (rep : Bool) :
    readPairTensor rep false (encodePair T U) = if rep then U else T := by
  funext j
  change ((if rep then U else T) j).re + Complex.I * ((if rep then U else T) j).im =
    (if rep then U else T) j
  rw [mul_comm, Complex.re_add_im]

private def balanceEquation (x : PairCoordinates D → ℂ) (b : Bool) (i j : D) : ℂ :=
  (∑ k, ∑ u, ∑ v, loop (readPairTensor true false x) b i k u v *
    loop (readPairTensor true true x) b j k u v) -
  (∑ k, ∑ u, ∑ v, loop (readPairTensor true false x) b k j u v *
    loop (readPairTensor true true x) b k i u v)

omit [DecidableEq D] in
private theorem balance_regular (b : Bool) (i j : D) :
    Regular (fun x => balanceEquation x b i j) := by
  have h (d : Bool) (i j k l : D) : Regular (fun x => loop (readPairTensor true d x) b i j k l) := by
    cases b <;> exact readPairTensor_regular _ _ _
  exact
    (Regular.sum fun k => Regular.sum fun u => Regular.sum fun v =>
      (h false i k u v).mul (h true j k u v)).sub
    (Regular.sum fun k => Regular.sum fun u => Regular.sum fun v =>
      (h false k j u v).mul (h true k i u v))

omit [DecidableEq D] in
private theorem balance_iff_real {x : PairCoordinates D → ℂ}
    (hx : ∀ i, star (x i) = x i) :
    (∀ b i j, balanceEquation x b i j = 0) ↔ Balanced (readPairTensor true false x) := by
  rw [Balanced]
  simp only [balanceEquation, conjugate_read hx true, sub_eq_zero]
  have h (T : Four D) (b : Bool) (i j k l : D) :
      loop (star T) b i j k l = star (loop T b i j k l) := by
    cases b <;> rfl
  simp only [h]

private theorem passes_finite_cover_witness (a : Finset Cover) (s : Finset (TestIndex D))
    (ha : ∀ T U : Four D, (∀ c : Cover, c.value T = c.value U) ↔ ∀ c ∈ a, c.value T = c.value U)
    (hs : ∀ T : Four D, Ordinary T ↔ ∀ e ∈ s, e.Checks T) (T : Four D) :
    PassesBase T ↔ ∃ U : Four D, Balanced U ∧ (∀ c ∈ a, c.value T = c.value U) ∧
      (U = 0 ∨ ∀ e ∈ s, e.Checks U) := by
  constructor
  · intro h
    obtain ⟨U,hu,hb,hU⟩ := passes_iff_exists.mp h
    exact ⟨U,hb,fun c _ => (Gauge.closure_invariant hu c).symm,hU.imp_right (hs U).mp⟩
  · rintro ⟨U,hb,hc,hU⟩
    apply (Invariant.passes_of_values ((ha T U).mpr hc)).mpr
    exact (passes_iff_at (Gauge.mem_closure U) hb).mpr (hU.imp_right (hs U).mpr)

private abbrev EquationIndex (a : Finset Cover) (s : Finset (TestIndex D)) :=
  a ⊕ (Bool × D × D) ⊕ ((Port → D) × s)

private def equations (a : Finset Cover) (s : Finset (TestIndex D))
    (x : PairCoordinates D → ℂ) : EquationIndex a s → ℂ
  | .inl c => MvPolynomial.eval (fun j => readPairTensor j.1 false x j.2) (Invariant.valueDifference D c)
  | .inr (.inl (b,i,j)) => balanceEquation x b i j
  | .inr (.inr (j,e)) => readPairTensor true false x j *
      MvPolynomial.eval (fun q => readPairTensor true q.1 x q.2) e.val.equation

private theorem equations_regular (a : Finset Cover) (s : Finset (TestIndex D)) (j : EquationIndex a s) :
    Regular (fun x => equations a s x j) := by
  rcases j with c | (⟨b,i,j⟩ | ⟨j,e⟩)
  · exact Regular.eval (fun _ => readPairTensor_regular _ _ _) _
  · exact balance_regular b i j
  · exact (readPairTensor_regular _ _ _).mul (Regular.eval (fun _ => readPairTensor_regular _ _ _) _)

private theorem equations_iff_real (a : Finset Cover) (s : Finset (TestIndex D))
    {x : PairCoordinates D → ℂ} (hx : ∀ i, star (x i) = x i) :
    (∀ j, equations a s x j = 0) ↔
      Balanced (readPairTensor true false x) ∧
      (∀ c ∈ a, c.value (readPairTensor false false x) = c.value (readPairTensor true false x)) ∧
      (readPairTensor true false x = 0 ∨ ∀ e ∈ s, e.Checks (readPairTensor true false x)) := by
  have hv : (fun j => readPairTensor j.1 false x j.2) =
      Invariant.pairPoint (readPairTensor false false x) (readPairTensor true false x) := by
    funext q
    rcases q with ⟨b,j⟩
    cases b <;> rfl
  have hc : (fun q => readPairTensor true q.1 x q.2) =
      coordinates (readPairTensor true false x) := by
    funext q
    rcases q with ⟨b,j⟩
    cases b
    · rfl
    · exact congrFun (conjugate_read hx true) j
  constructor
  · intro h
    refine ⟨(balance_iff_real hx).mp (fun b i j => h (.inr (.inl (b,i,j)))), ?_, ?_⟩
    · intro c hm
      exact sub_eq_zero.mp (by simpa only [equations,hv,Invariant.eval_valueDifference] using h (.inl ⟨c,hm⟩))
    by_cases hzero : readPairTensor true false x = 0
    · exact Or.inl hzero
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp hzero
      apply Or.inr
      intro e he
      apply (TestIndex.checks_iff _ _).mpr
      have hz := h (.inr (.inr (j,⟨e,he⟩)))
      simp only [equations,hc] at hz
      exact (mul_eq_zero.mp hz).resolve_left hj
  · rintro ⟨hb,hh,ho⟩ j
    rcases j with c | (⟨b,i,j⟩ | ⟨j,e⟩)
    · simp only [equations,hv,Invariant.eval_valueDifference,hh _ c.property,sub_self]
    · exact (balance_iff_real hx).mpr hb b i j
    · simp only [equations,hc]
      rcases ho with hz | ho
      · rw [hz]
        exact zero_mul _
      · rw [(TestIndex.checks_iff _ _).mp (ho e e.property), mul_zero]

/-- A finite algebraic system with real coordinates realizes precisely
the passing bouquets under the projection to the original tensor. -/
theorem passes_real_presentation (D : Type) [Fintype D] [DecidableEq D] :
    ∃ (n : ℕ) (Q : Fin n → MvPolynomial (PairCoordinates D) ℂ),
      {T : Four D | PassesBase T} =
        readPairTensor false false '' realPoints {x | ∀ j, MvPolynomial.eval x (Q j) = 0} := by
  obtain ⟨a,ha⟩ := Invariant.finite_covers D
  obtain ⟨s,hs⟩ := ordinary_finite D
  choose q hq using equations_regular a s
  let e := Fintype.equivFin (EquationIndex a s)
  refine ⟨_,q ∘ e.symm,Set.Subset.antisymm ?_ ?_⟩
  · intro T hT
    obtain ⟨U,hb,hc,hU⟩ := (passes_finite_cover_witness a s ha hs T).mp hT
    refine ⟨encodePair T U,⟨fun j => ?_,encode_real T U⟩,encode_read T U false⟩
    change MvPolynomial.eval (encodePair T U) (q (e.symm j)) = 0
    rw [hq]
    apply (equations_iff_real a s (encode_real T U)).mpr _ (e.symm j)
    simpa only [encode_read, Bool.false_eq_true, ite_false, ite_true] using And.intro hb (And.intro hc hU)
  · rintro T ⟨x,⟨hx,hreal⟩,rfl⟩
    have hcheck (j : EquationIndex a s) : equations a s x j = 0 := by
      have h := hx (e j)
      change MvPolynomial.eval x (q (e.symm (e j))) = 0 at h
      rwa [e.symm_apply_apply, hq] at h
    obtain ⟨hb,hc,ho⟩ := (equations_iff_real a s hreal).mp hcheck
    exact (passes_finite_cover_witness a s ha hs _).mpr ⟨_,hb,hc,ho⟩

end Holant.Directed
