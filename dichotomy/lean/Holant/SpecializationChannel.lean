import Holant.SpecializationSupport

/-! Specializing a channel also preserves a failed idempotence equation. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Specialization
open Matrix Channel Filter
open scoped MatrixOrder ComplexOrder
variable {X Y K : Type} [Fintype X] [Fintype Y] [Fintype K]

theorem entry_positive [DecidableEq X] {R : Op X} (h : R.PosSemidef) :
    ∀ᶠ k in along, (entry k R).PosSemidef := by
  filter_upwards [entry_mul (root R) (root R)ᴴ,entry_adj (root R)] with k e f
  rw [root_star,root_sq h] at e
  rw [root_star] at f
  rw [e]
  simpa only [← f] using Matrix.posSemidef_self_mul_conjTranspose (entry k (root R))

theorem entry_root [DecidableEq X] {R : Op X} (h : R.PosSemidef) :
    ∀ᶠ k in along, entry k (root R) = root (entry k R) := by
  filter_upwards [entry_mul (root R) (root R),entry_positive (root_psd R)] with k e g
  rw [root_sq h] at e
  rw [e]
  exact (CFC.sqrt_mul_self _ g.nonneg).symm

theorem entry_gamma [DecidableEq X] {R : Op X} (h : R.PosSemidef) (A : Op X) :
    ∀ᶠ k in along, entry k (gamma R A) = gamma (entry k R) (entry k A) := by
  filter_upwards [entry_root h,entry_mul (root R) A,entry_mul (root R * A) (root R)] with k a b c
  rw [gamma,c,b,a,gamma]

theorem entry_apply (V : K → Matrix X Y ℂ) (A : Op Y) :
    ∀ᶠ k in along, entry k (applyK V A) = applyK (family k V) (entry k A) := by
  filter_upwards [entry_sum (fun i => V i * A * (V i)ᴴ),
    eventually_all.mpr (fun i => entry_mul (V i * A) (V i)ᴴ),
    eventually_all.mpr (fun i => entry_mul (V i) A),
    eventually_all.mpr (fun i => entry_adj (V i))] with k e a b c
  rw [applyK,e,applyK]
  exact Finset.sum_congr rfl (fun i _ => (a i).trans (by rw [b i,c i];rfl))

variable [DecidableEq X] [DecidableEq Y] {V : K → Matrix X Y ℂ}

theorem entry_phi (h : Supported V) (A : Op Y) :
    ∀ᶠ k in along, entry k (phi V A) = phi (family k V) (entry k A) := by
  filter_upwards [family_supported h, family_sigma V,entry_apply V A,
    entry_gamma h.target.posSemidef (phi V A)] with k g a b e
  rw [gamma_phi h,b,a] at e
  rw [← invGamma_gamma g.target (entry k (phi V A)),← e,phi_eq]

theorem entry_roundtrip (h : Supported V) (A : Op X) :
    ∀ᶠ k in along, entry k (S V A) = S (family k V) (entry k A) := by
  filter_upwards [entry_phi h.adjoint A,entry_phi h (phi (adj V) A),family_adj V] with k a b c
  rw [S_eq,b,a,c,S_eq]

theorem family_failure (h : Supported V) (hf : ¬ IsProjection V) :
    ∀ᶠ k in along, ¬ IsProjection (family k V) := by
  obtain ⟨A,ha⟩ := not_forall.mp hf
  obtain ⟨i,j,he⟩ : ∃ i j, S V (S V A) i j ≠ S V A i j := by
    by_contra! hh
    exact ha (Matrix.ext hh)
  filter_upwards [entry_roundtrip h (S V A),entry_roundtrip h A,sub_neq he] with k e f a
  intro hp
  apply a
  change entry k (S V (S V A)) i j = entry k (S V A) i j
  rw [e,f,hp]

end Holant.Specialization
