import Holant.ClassicalFiniteMenu
import Holant.ClassicalFiniteLift
import Holant.ClassicalTravel
import Holant.ChannelFlagGaussUnits
import Holant.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! A normalized unregistered return has a trace in a fixed finite
algebraic menu, independently of the length of the physical cycle. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Pauli.FiniteForm
open Matrix Channel
open scoped Classical

/-- The factorial supplies a single multiple of every possible slot dimension. -/
def cycleTraceMenu (d : ℕ) {e : ℕ} (he : 0 < e) : Menu :=
  (Menu.phases (e * d.factorial) (Nat.mul_pos he (Nat.factorial_pos d))).sums d

variable {X : Type} [Fintype X] [DecidableEq X] {A : Op X}

theorem torsion_of_projective_det_one {e : ℕ} (hd : A.det = 1)
    {c : ℂ} (h : A ^ e = c • (1 : Op X)) : A ^ (e * Fintype.card X) = 1 := by
  have hc := congrArg Matrix.det h
  rw [Matrix.det_pow,hd,one_pow,Matrix.det_smul,Matrix.det_one,mul_one] at hc
  rw [pow_mul,h,smul_pow,one_pow,← hc,one_smul]

theorem trace_mem_torsion_menu {d m : ℕ} (hm : 0 < m) (hd : Fintype.card X ≤ d)
    (hA : A ^ m = 1) : A.trace ∈ ((Menu.phases m hm).sums d).values := by
  obtain ⟨x,hx,hroots⟩ := Spectrum.exists_traceSpectrum A
  have htrace : A.trace = ∑ i, x i := by simpa only [pow_one] using hx 1
  rw [htrace]
  refine Menu.sum (fun i => ?_) hd
  have hroot : x i ∈ A.charpoly.roots := by
    rw [hroots,Multiset.mem_map]
    exact ⟨i,Finset.mem_univ _,rfl⟩
  have hEigen : Module.End.HasEigenvalue A.toLin' (x i) := by
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    rw [Matrix.charpoly_toLin']
    exact Polynomial.isRoot_of_mem_roots hroot
  have hpow := hEigen.pow m
  rw [← Matrix.toLin'_pow,hA] at hpow
  obtain ⟨v,hv⟩ := hpow.exists_hasEigenvector
  have he : v = x i ^ m • v := by simpa using hv.apply_eq_smul
  have hphase : x i ^ m = 1 := by
    apply smul_left_injective ℂ hv.2
    change x i ^ m • v = (1 : ℂ) • v
    rw [one_smul]
    exact he.symm
  exact Set.mem_insert_of_mem _ ((Polynomial.mem_nthRootsFinset hm _).mpr hphase)

variable [Nonempty X]

theorem trace_mem_cycle_menu {d e : ℕ} (he : 0 < e) (hd : Fintype.card X ≤ d)
    (hA : A.det = 1) (hp : ∃ c : ℂ, A ^ e = c • (1 : Op X)) :
    A.trace ∈ (cycleTraceMenu d he).values := by
  obtain ⟨c,hc⟩ := hp
  have hT := torsion_of_projective_det_one hA hc
  obtain ⟨k,hk⟩ := Nat.dvd_factorial (Fintype.card_pos (α := X)) hd
  apply trace_mem_torsion_menu (Nat.mul_pos he (Nat.factorial_pos d)) hd
  rw [hk,← Nat.mul_assoc,pow_mul,hT,one_pow]

theorem trace_star_mem_cycle_menu {d e : ℕ} (he : 0 < e) (hd : Fintype.card X ≤ d)
    (hA : A.det = 1) (hp : ∃ c : ℂ, A ^ e = c • (1 : Op X)) :
    star A.trace ∈ (cycleTraceMenu d he).values := by
  rw [← Matrix.trace_conjTranspose]
  apply trace_mem_cycle_menu he hd
  · rw [Matrix.det_conjTranspose,hA,star_one]
  obtain ⟨c,hc⟩ := hp
  exact ⟨star c, by rw [← Matrix.conjTranspose_pow,hc,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one]⟩

theorem trace_mem_normalized_cycle {d e : ℕ} (he : 0 < e) (hd : Fintype.card X ≤ d)
    (ha : Aᴴ * A = 1) (hp : ∃ c : ℂ, A ^ e = c • (1 : Op X)) :
    ∃ c : ℂ, c ≠ 0 ∧ star c * c = 1 ∧ (c • A).det = 1 ∧
      trace (c • A) ∈ (cycleTraceMenu d he).values ∧
      star (trace (c • A)) ∈ (cycleTraceMenu d he).values := by
  obtain ⟨c,hc,hphase,hdet⟩ := System.normalized A ha
  obtain ⟨u,hu⟩ := hp
  have hpow : (c • A) ^ e = (c ^ e * u) • (1 : Op X) := by rw [smul_pow,hu,smul_smul]
  exact ⟨c,hc,hphase,hdet,trace_mem_cycle_menu he hd hdet ⟨_,hpow⟩,
    trace_star_mem_cycle_menu he hd hdet ⟨_,hpow⟩⟩

end Holant.Pauli.FiniteForm

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {x : W.Point} {M : Op (SpaceAt x)} {e : ℕ}

theorem Travel.cycle_trace_units (g : W.Travel f x x M)
    (hx : ¬ W.hit f x) (he : 0 < e) (hp : W.Period f e)
    (c : ℂ) (hc : (c • M).det = 1)
    {k : Type} [Field k] (ν : Descent.Place k)
    (hν : ν.Avoids (FiniteForm.cycleTraceMenu (Fintype.card D) he).values)
    (htrace : trace (c • M) ≠ 0) :
    ν.A.valuation (trace (c • M)) = 1 ∧ ν.A.valuation (star (trace (c • M))) = 1 := by
  have hd : Fintype.card (SpaceAt x) ≤ Fintype.card D :=
    (W.item x.1).L.slot_le x.2.1 x.2.2
  obtain ⟨s,hs⟩ := hp x hx M g
  have hpow : (c • M) ^ e = (c ^ e * s) • (1 : Op (SpaceAt x)) := by
    rw [smul_pow,hs,smul_smul]
  exact ⟨hν _ (FiniteForm.trace_mem_cycle_menu he hd hc ⟨_,hpow⟩) htrace,
    hν _ (FiniteForm.trace_star_mem_cycle_menu he hd hc ⟨_,hpow⟩) (star_ne_zero.mpr htrace)⟩

end Holant.Pauli.Sites.Selection
