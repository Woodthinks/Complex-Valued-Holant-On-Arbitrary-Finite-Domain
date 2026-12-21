import Holant.Regular

/-! One finite subfamily suffices for every parameter simultaneously. In the vector version the reconstruction coefficients themselves are regular functions of the parameters. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Uniform
open Interpolation

variable {I J W : Type}

theorem selection {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [IsNoetherian R M]
    (v : W → M) :
    ∃ s : Finset W, ∀ w, ∃ c : s → R, v w=∑ i, c i • v i.val := by
  classical
  obtain ⟨t,ht,e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) (Set.range v)).mp
    (IsNoetherian.noetherian _)
  have lift (x : t) : ∃ w : W, v w=x.val := ht x.property
  choose f hf using lift
  let s := t.attach.image f
  have sub : (t : Set M) ⊆ Set.range (fun i : s => v i.val) := by
    intro x hx
    let a : t := ⟨x,hx⟩
    exact ⟨⟨f a,Finset.mem_image.mpr ⟨a,t.mem_attach a,rfl⟩⟩,hf a⟩
  refine ⟨s,fun w => ?_⟩
  have h : v w ∈ Submodule.span R (Set.range v) := Submodule.subset_span (Set.mem_range_self w)
  rw [e] at h
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp (Submodule.span_mono sub h)
  exact ⟨c,hc.symm⟩

theorem vectors [Fintype I] [Fintype J] {v : W → (I → ℂ) → J → ℂ}
    (h : ∀ w j, Regular (fun x => v w x j)) :
    ∃ s : Finset W, ∀ w, ∃ c : s → MvPolynomial I ℂ, ∀ x,
      v w x=∑ i, MvPolynomial.eval x (c i) • v i.val x := by
  unfold Regular at h
  choose p hp using h
  dsimp only at hp
  obtain ⟨s,hs⟩ := selection (R := MvPolynomial I ℂ) p
  refine ⟨s,fun w => ?_⟩
  obtain ⟨c,hc⟩ := hs w
  refine ⟨c,fun x => ?_⟩
  ext j
  rw [← hp w j x,hc]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,hp]

theorem family [Fintype I] {p : W → (I → ℂ) → ℂ} (hp : ∀ w, Regular (p w)) :
    ∃ s : Finset W, ∀ x, (∀ w, p w x=0) ↔ ∀ w ∈ s, p w x=0 := by
  unfold Regular at hp
  choose q hq using hp
  obtain ⟨s,hs⟩ := Directed.finite_zero_subfamily q
  refine ⟨s,fun x => ?_⟩
  simpa only [hq] using hs (MvPolynomial.eval x)

theorem open_failure {p : W → (I → ℂ) → ℂ} (hp : ∀ w, Regular (p w)) :
    IsOpen {x | ∃ w, p w x≠0} := by
  simp only [Set.ofPred_exists]
  apply isOpen_iUnion
  intro w
  obtain ⟨q,hq⟩ := hp w
  simp only [← hq]
  exact isOpen_ne.preimage (MvPolynomial.continuous_eval q)

end Holant.Framework.Uniform
