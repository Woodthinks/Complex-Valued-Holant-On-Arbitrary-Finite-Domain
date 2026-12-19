import Holant.ChannelFlagTrack

/-! Specializing both the coefficients and the arguments of a separating polynomial. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Extension
open MvPolynomial Finset
open scoped Classical

variable {K L I J : Type} [Field K] [Field L]
    {φ : K →+* L} {x : I → L} {y : I → K}

theorem Tracks.pow {a : L} {b : K} (h : Tracks φ x y a b) (n : ℕ) :
    Tracks φ x y (a^n) (b^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact Tracks.one _ _ _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem Good.restrict {a : J → L} {b : J → K} (hy : Good φ x y)
    (h : ∀ i, Tracks φ x y (a i) (b i)) : Good φ a b := by
  intro p he
  have t : Tracks φ x y (eval₂ φ a p) (eval b p) := by
    rw [eval₂_eq,eval_eq]
    exact Tracks.sum _ fun d => (Tracks.constant _ _ _ _).mul
      (Tracks.prod _ fun i => (h i).pow _)
  exact t.eq (Tracks.zero _ _ _) hy he

def readPoly (p : MvPolynomial J L) (c : (J →₀ ℕ) → K) (v : J → K) :=
  ∑ d ∈ p.support, c d * ∏ i ∈ d.support, v i ^ d i

theorem readPoly_tracks (p : MvPolynomial J L) {c : (J →₀ ℕ) → K}
    {u : J → L} {v : J → K}
    (hc : ∀ d, Tracks φ x y (p.coeff d) (c d))
    (hu : ∀ i, Tracks φ x y (u i) (v i)) :
    Tracks φ x y (eval u p) (readPoly p c v) := by
  rw [eval_eq]
  exact Tracks.sum _ fun d => (hc d).mul (Tracks.prod _ fun i => (hu i).pow _)

variable (φ)

theorem specialize_separating [IsAlgClosed K] [Finite I] (a : I → L)
    (p : MvPolynomial J L) {f : J → K} (hn : eval (φ ∘ f) p ≠ 0) :
    ∃ (M : Type) (t : M → L) (q : M → K) (b : I → K) (c : (J →₀ ℕ) → K),
      Good φ t q ∧ (∀ i, Tracks φ t q (a i) (b i)) ∧
      (∀ d, Tracks φ t q (p.coeff d) (c d)) ∧ readPoly p c f ≠ 0 := by
  let M := I ⊕ (↥p.support ⊕ Unit)
  let t : M → L := Sum.elim a (Sum.elim (fun d => p.coeff d.val)
    (fun _ => (eval (φ ∘ f) p)⁻¹))
  obtain ⟨q,hq⟩ := specialize φ t
  let c := fun d => if h : d ∈ p.support then q (.inr (.inl ⟨d,h⟩)) else 0
  have hc (d) : Tracks φ t q (p.coeff d) (c d) := by
    dsimp only [c]
    split
    · rename_i h
      exact Tracks.input φ t q (.inr (.inl ⟨d,h⟩))
    rename_i h
    rw [notMem_support_iff.mp h]
    exact Tracks.zero _ _ _
  refine ⟨M,t,q,fun i => q (.inl i),c,hq,fun i => Tracks.input φ t q (.inl i),hc,?_⟩
  have ht := readPoly_tracks p hc (u := φ ∘ f) (v := f)
    (fun i => Tracks.constant _ _ _ _)
  have hi : Tracks φ t q (eval (φ ∘ f) p)⁻¹ (q (.inr (.inr ()))) :=
    Tracks.input φ t q (.inr (.inr ()))
  have e := (ht.mul hi).eq (Tracks.one _ _ _) hq (mul_inv_cancel₀ hn)
  exact left_ne_zero_of_mul (e.trans_ne one_ne_zero)

end Holant.Channel.Filtration.Extension
