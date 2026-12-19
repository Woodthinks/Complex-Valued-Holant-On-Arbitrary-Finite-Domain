import Mathlib.Analysis.Complex.Polynomial.Basic
import Holant.ChannelFlagFault
import Holant.ChannelFlagLocalMoment

/-!
# Uniform local templates in large characteristic

The same bound works simultaneously for all weights and frames.
The labels determining the blocks can have empty fibers.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Local

open Matrix Finset
open scoped Classical ComplexConjugate

variable {K I D : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

variable {p : I → D → D}

def forbidden (w : I → D → ℝ) : Set (I → D) := {x | 0 < value w x}

theorem DualSafe.test {f d : Data K I D} (h : DualSafe p f d) {w : I → D → ℝ}
    (hw : Physical.Centered p w) {y : I → D} (hy : value w y < 0) :
    ¬ Test.Bad p (forbidden w) y f d := by
  rintro ⟨g,hg,hz,hn⟩
  have e := h g hg w hw (fun x hx => le_of_not_gt fun hl => hx (hz x hl)) y hn
  rw [dual_value] at e
  exact hy.not_ge (neg_nonpos.mp e)

theorem dualSafe_of_test {f d : Data K I D}
    (h : ∀ w, Physical.Centered p w → ∀ y, value w y < 0 →
      ¬ Test.Bad p (forbidden w) y f d) : DualSafe p f d := by
  intro g hg w hw hs y hy
  rw [dual_value,neg_nonpos]
  refine le_of_not_gt fun e => h w hw y e ⟨g,hg,?_,hy⟩
  intro x hx
  exact not_ne_iff.mp fun hn => (hs x hn).not_gt hx

variable {R : Type} [CommRing R] [IsDomain R] {ι : R →+* ℂ}
    {f d : Data R I D}

theorem DualSafe.large (halg : ∀ a : R, IsAlgebraic ℤ a) (hi : Function.Injective ι)
    (h : DualSafe p (ι ∘ f) (ι ∘ d)) :
    ∃ N : ℕ, ∀ (L : Type) [Field L] (φ : R →+* L), N < ringChar L →
      DualSafe p (φ ∘ f) (φ ∘ d) := by
  have each (t : Set (I → D) × (I → D)) :
      ∃ N : ℕ, ∀ (L : Type) [Field L] (φ : R →+* L), N < ringChar L →
        ¬ Test.Bad p t.1 t.2 (ι ∘ f) (ι ∘ d) → ¬ Test.Bad p t.1 t.2 (φ ∘ f) (φ ∘ d) := by
    by_cases e : Test.Bad p t.1 t.2 (ι ∘ f) (ι ∘ d)
    · exact ⟨0,fun _ _ _ _ hn => (hn e).elim⟩
    obtain ⟨N,hN⟩ := Extension.large ι (Test.system p t.1 t.2 f d) halg hi
      (mt (Test.witness_iff p t.1 t.2 f d ι).mp e)
    exact ⟨N,fun L _ φ hp _ => mt (Test.witness_iff p t.1 t.2 f d φ).mpr (hN L φ hp)⟩
  choose N hN using each
  refine ⟨∑ t, N t,fun L _ φ hp => dualSafe_of_test fun w hw y hy => ?_⟩
  exact hN (forbidden w,y) L φ ((single_le_sum (f := N) (fun _ _ => Nat.zero_le _)
    (mem_univ _)).trans_lt hp) (h.test hw hy)

def bond (f d : Data R I D) := ∑ x, d x * f x

omit [DecidableEq D] [IsDomain R] in
theorem map_bond (φ : R →+* K) (f d : Data R I D) :
    φ (bond f d) = pairing (φ ∘ f) (φ ∘ d) := by
  simp [bond,pairing]

theorem Anchor.large (halg : ∀ a : R, IsAlgebraic ℤ a) (hi : Function.Injective ι)
    (h : Anchor p (ι ∘ f) (ι ∘ d)) :
    ∃ N : ℕ, ∀ (L : Type) [Field L] (φ : R →+* L), N < ringChar L →
      Anchor p (φ ∘ f) (φ ∘ d) := by
  obtain ⟨N,hN⟩ := h.safe.large halg hi
  have hn : bond f d ≠ 0 := fun e => h.nz ((map_bond ι f d).symm.trans (by rw [e,map_zero]))
  obtain ⟨M,hM⟩ := Extension.nonzero_bound (halg _) hn
  refine ⟨max M N,fun L _ φ hp => ⟨?_,hN L φ (lt_of_le_of_lt (le_max_right _ _) hp)⟩⟩
  rw [← map_bond]
  exact hM L φ (lt_of_le_of_lt (le_max_left _ _) hp)

theorem Uniform.large (halg : ∀ a : R, IsAlgebraic ℤ a) (hi : Function.Injective ι)
    (h : Uniform p (ι ∘ f)) (hn : ι ∘ f ≠ 0) (hd : ι ∘ d = adj (ι ∘ f)) :
    ∃ N : ℕ, ∀ (L : Type) [Field L] (φ : R →+* L), N < ringChar L →
      Anchor p (φ ∘ f) (φ ∘ d) :=
  Anchor.large halg hi (by rw [hd]; exact h.anchor hn)


end Local
end Holant.Channel.Filtration