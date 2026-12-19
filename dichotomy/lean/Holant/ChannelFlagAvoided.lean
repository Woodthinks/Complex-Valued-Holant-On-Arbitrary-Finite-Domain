import Holant.ChannelFlagAnchor

/-! A finite set of coefficients controls all failures of the local dual
test.  This version applies to arbitrary complex entries. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Channel.Filtration.Local
open Finset MvPolynomial
open scoped Classical
variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {R : Type} [CommRing R] [IsDomain R] {ι : R →+* ℂ}
    {f d : Data R I D} {p : I → D → D}

theorem DualSafe.exclusions (hi : Function.Injective ι)
    (h : DualSafe p (ι ∘ f) (ι ∘ d)) :
    ∃ E : Finset R,∀ (k : Type) [Field k] (φ : R →+* k),
      (∀ e ∈ E,e ≠ 0 → φ e ≠ 0) → DualSafe p (φ ∘ f) (φ ∘ d) := by
  have each (t : Set (I → D) × (I → D)) :
      ∃ e : R,∀ (k : Type) [Field k] (φ : R →+* k), (e ≠ 0 → φ e ≠ 0) →
        ¬ Test.Bad p t.1 t.2 (ι ∘ f) (ι ∘ d) → ¬ Test.Bad p t.1 t.2 (φ ∘ f) (φ ∘ d) := by
    by_cases hh : Test.Bad p t.1 t.2 (ι ∘ f) (ι ∘ d)
    · exact ⟨0,fun _ _ _ _ hn => (hn hh).elim⟩
    let T := Test.system p t.1 t.2 f d
    obtain ⟨a,ha,hm⟩ := Extension.certificate ι T hi
      (mt (Test.witness_iff p t.1 t.2 f d ι).mp hh)
    refine ⟨a,fun k _ φ hn _ e => ?_⟩
    obtain ⟨x,hx⟩ := (Test.witness_iff p t.1 t.2 f d φ).mpr e
    have hl : Ideal.span T ≤ RingHom.ker (eval₂Hom φ x) :=
      Ideal.span_le.mpr fun b hb => RingHom.mem_ker.mpr (hx b hb)
    exact hn ha (by simpa using RingHom.mem_ker.mp (hl hm))
  choose a ha using each
  refine ⟨univ.image a,fun k _ φ hv => dualSafe_of_test fun w hw y hy => ?_⟩
  exact ha (forbidden w,y) k φ (hv _ (mem_image_of_mem a (mem_univ _))) (h.test hw hy)

theorem Anchor.exclusions (hi : Function.Injective ι)
    (h : Anchor p (ι ∘ f) (ι ∘ d)) :
    ∃ E : Finset R,∀ (k : Type) [Field k] (φ : R →+* k),
      (∀ e ∈ E,e ≠ 0 → φ e ≠ 0) → Anchor p (φ ∘ f) (φ ∘ d) := by
  obtain ⟨E,hE⟩ := h.safe.exclusions hi
  have hn : bond f d ≠ 0 := fun e => h.nz ((map_bond ι f d).symm.trans (by rw [e,map_zero]))
  refine ⟨insert (bond f d) E,fun k _ φ hφ =>
    ⟨?_,hE k φ (fun e he => hφ e (mem_insert_of_mem he))⟩⟩
  rw [← map_bond]
  exact hφ _ (mem_insert_self _ _) hn

end Holant.Channel.Filtration.Local
