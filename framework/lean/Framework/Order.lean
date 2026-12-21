import Framework.Projective
import Mathlib.Analysis.Matrix.Spectrum
import Framework.Spectral
import Framework.Modes
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! Finite projective order over the complex numbers. The eigenvalue test
and the absence of nontrivial Jordan blocks are separate conditions. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Holant.Framework.Projective
open Module Polynomial Matrix
variable {D : Type} [Fintype D] [DecidableEq D] {T : Matrix D D ℂ}

def diag (T : Matrix D D ℂ) : Prop :=
  (⨆ a : ℂ, End.eigenspace T.toLin' a) = ⊤

theorem root {a : ℂ} :
    a ∈ T.charpoly.roots ↔ End.HasEigenvalue T.toLin' a := by
  rw [End.hasEigenvalue_iff_mem_spectrum,Matrix.spectrum_toLin',
    Matrix.mem_spectrum_iff_isRoot_charpoly,Polynomial.mem_roots T.charpoly_monic.ne_zero]

theorem root_ne (u : IsUnit T) {a : ℂ} (h : End.HasEigenvalue T.toLin' a) : a ≠ 0 := by
  rintro rfl
  rw [End.hasEigenvalue_iff_mem_spectrum,Matrix.spectrum_toLin'] at h
  exact (spectrum.zero_notMem_iff ℂ).mpr u h

theorem power_apply {a : ℂ} {x : D → ℂ} (h : x ∈ End.eigenspace T.toLin' a) (n : ℕ) :
    (T.toLin'^n) x = a^n • x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,End.mul_apply,End.mem_eigenspace_iff.mp h,map_smul,ih,
      smul_smul,← pow_succ']

theorem diag_of_order (h : FiniteOrder T) : diag T := by
  obtain ⟨n,hn,c,hc,e⟩ := h
  have sep := Polynomial.separable_X_pow_sub_C c (show (n:ℂ) ≠ 0 by exact_mod_cast hn.ne') hc
  apply End.IsSemisimple.iSup_eigenspace_eq_top
  apply End.isSemisimple_of_squarefree_aeval_eq_zero sep.squarefree
  rw [map_sub,map_pow,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,← Matrix.toLin'_pow,
    e,map_smul,Matrix.toLin'_one]
  exact sub_self _

theorem ratios_of_order (h : FiniteOrder T) : Spectral.Periodic T := by
  obtain ⟨n,hn,c,_,e⟩ := h
  have all (a : ℂ) (ha : a ∈ T.charpoly.roots) : a^n = c := by
    obtain ⟨x,hx⟩ := (root.mp ha).exists_hasEigenvector
    have eq := power_apply hx.1 n
    rw [← Matrix.toLin'_pow,e,map_smul,Matrix.toLin'_one,LinearMap.smul_apply,
      LinearMap.id_apply] at eq
    exact smul_left_injective ℂ hx.2 eq.symm
  intro x hx y hy _ ey
  exact ⟨n,hn,by rw [div_pow,all x hx,← all y hy,div_self (pow_ne_zero _ ey)]⟩

variable [Nonempty D]

theorem common (u : IsUnit T) (h : Spectral.Periodic T) :
    ∃ n : ℕ, 0 < n ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ a, End.HasEigenvalue T.toLin' a → a^n=c := by
  classical
  let S := Difference.modes T.toLin'
  obtain ⟨b,hb⟩ := End.exists_eigenvalue T.toLin'
  have eb := root_ne u hb
  have each (a : S) : ∃ n : ℕ, 0 < n ∧ (a.val/b)^n = 1 := by
    obtain ⟨ha,ea⟩ := (Difference.mem_modes T.toLin').mp a.property
    exact h _ (root.mpr ha) b (root.mpr hb) ea eb
  choose d hd eq using each
  let n := ∏ a, d a
  refine ⟨n,Finset.prod_pos (fun i _ => hd i),b^n,pow_ne_zero _ eb,fun a ha => ?_⟩
  let j : S := ⟨a,(Difference.mem_modes _).mpr ⟨ha,root_ne u ha⟩⟩
  obtain ⟨k,hk⟩ : d j ∣ n := Finset.dvd_prod_of_mem d (Finset.mem_univ _)
  apply (div_eq_one_iff_eq (pow_ne_zero n eb)).mp
  rw [← div_pow,hk,pow_mul,show (a/b)^d j = 1 from eq j,one_pow]

theorem criterion (u : IsUnit T) :
    FiniteOrder T ↔ diag T ∧ Spectral.Periodic T := by
  refine ⟨fun h => ⟨diag_of_order h,ratios_of_order h⟩,?_⟩
  rintro ⟨hd,h⟩
  obtain ⟨n,hn,c,hc,e⟩ := common u h
  refine ⟨n,hn,c,hc,Matrix.toLin'.injective ?_⟩
  rw [Matrix.toLin'_pow,map_smul,Matrix.toLin'_one]
  apply LinearMap.ext
  intro x
  let M : End ℂ (D → ℂ) := T.toLin'
  have hx : x ∈ ⨆ a, M.eigenspace a := by rw [show (⨆ a, M.eigenspace a) = ⊤ from hd]; trivial
  change (M^n) x = c • x
  refine Submodule.iSup_induction _ (motive := fun y => (M^n) y = c • y) hx ?_
    (by simp) (fun a b ha hb => by rw [map_add,ha,hb,smul_add])
  intro a y hy
  by_cases ey : y = 0
  · simp [ey]
  have ea : M.HasEigenvalue a := End.hasEigenvalue_iff.mpr
    (by intro z; rw [z,Submodule.mem_bot] at hy; exact ey hy)
  rw [← e a ea]
  exact power_apply hy n

end Holant.Framework.Projective
