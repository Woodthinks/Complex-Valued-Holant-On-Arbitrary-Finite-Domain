import Holant.ChannelFlagEmpiricalMenu
import Holant.ChannelFlagGaussMenus
import Holant.ChannelFlagLarge

/-! A finite coefficient palette and a fixed walk exponent give one
characteristic threshold and one avoidance set for the descent menus. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Descent Pauli Many.Restart
open Pauli.Sites.Selection

/-- Width of the sector-tagged tuple of physical line registers. -/
def sectorTupleWidth (d : ℕ) : ℕ := max 1 (d * (max 1 (d ^ 2)) ^ d)

/-- A common width covers the input labels, sector tuples, and the
four-box route prefix used by the compiled walk. -/
def sectorTupleRouteBound (d : ℕ) : ℕ :=
  let w := sectorTupleWidth d
  let c := max (d ^ 2) w
  max (d ^ 10) (max w (d ^ 2 * c ^ 4))

structure MenuPrimeConditions {k : Type} [Field k]
    (D : Type) [Fintype D] [DecidableEq D] (b : ℕ) (M : Finset ℂ)
    (extra : Set ℂ) {n : ℕ} (hn : 0 < n) (v : Place k) (p : ℕ) : Prop where
  admissible : Local.Admissible v M
  large : Large v D b M
  spectral : v.Avoids (Mass.scan (Sites.budget (Fintype.card D) b) (spectra D b))
  bound : max (Fintype.card D) (Compressed.bound (Fintype.card D) hn) < p
  extraUnits : v.Avoids extra
  scanBound : max (Sites.budget (Fintype.card D) b)
    (max (Fintype.card D ^ 2) (2 * Fintype.card D)) < p
  routeBound : Fintype.card D ^ 10 < p
  tupleRouteBound : sectorTupleRouteBound (Fintype.card D) < p

/-- One place can make all the required nonzero complex coefficients units.
The bound applies uniformly to every graph of the given format. -/
theorem exists_bounded_menu_prime_conditions (D : Type) [Fintype D] [DecidableEq D]
    (b periodBound : ℕ) (M : Finset ℂ) {extra : Set ℂ} (hextra : extra.Finite) :
    ∃ (E : Set ℂ) (hE : E.Finite) (N : ℕ),
      (prolong_avoiding hE).choose ≤ N ∧
      ∀ (k : Type) [Field k] (v : Place k) {p : ℕ} [CharP k p],
        N < p → v.Avoids E → ∀ {n : ℕ} (hn : 0 < n), n ≤ periodBound →
          MenuPrimeConditions D b M extra hn v p := by
  obtain ⟨R, hR, hlarge⟩ := large_avoiding D b M
  let coeffs := (M : Set ℂ) ∪ star '' (M : Set ℂ)
  let spectral := Mass.scan (Sites.budget (Fintype.card D) b) (spectra D b)
  let E := ((R ∪ coeffs) ∪ spectral) ∪ extra
  have hE : E.Finite :=
    ((hR.union (M.finite_toSet.union (M.finite_toSet.image star))).union
      (scan_exclusions_finite D b)).union hextra
  let periods := Finset.Icc 1 periodBound
  have positive (i : periods) : 0 < i.val := (Finset.mem_Icc.mp i.property).1
  let periodCut := periods.attach.sup (fun i => Compressed.bound (Fintype.card D) (positive i))
  let m := max (coverSize D b) (max (Fintype.card D) periodCut)
  let scanCut := max (Sites.budget (Fintype.card D) b)
    (max (Fintype.card D ^ 2) (2 * Fintype.card D))
  let routeCut := sectorTupleRouteBound (Fintype.card D)
  let N := max (prolong_avoiding hE).choose (max m (max scanCut routeCut))
  refine ⟨E, hE, N, le_max_left _ _, fun k _ v p _ hp hAvoid n hn hperiod => ?_⟩
  have cut : max m (max scanCut routeCut) < p := (le_max_right _ _).trans_lt hp
  have hm : m < p := (max_lt_iff.mp cut).1
  have hcover : coverSize D b < ringChar k := by
    rw [ringChar.eq k p]
    exact (max_lt_iff.mp hm).1
  have hc (z : ℂ) (hz : z ∈ coeffs) : z ∈ v.A := by
    by_cases hz0 : z = 0
    · exact hz0.symm ▸ v.A.zero_mem
    · exact (v.A.valuation_le_one_iff z).mp
        (hAvoid z (Or.inl (Or.inl (Or.inr hz))) hz0).le
  let i : periods := ⟨n, Finset.mem_Icc.mpr ⟨hn, hperiod⟩⟩
  have hi : Compressed.bound (Fintype.card D) hn ≤ periodCut :=
    Finset.le_sup (f := fun j => Compressed.bound (Fintype.card D) (positive j))
      (Finset.mem_attach periods i)
  exact
    ⟨fun z hz => ⟨hc z (Or.inl hz), hc (star z) (Or.inr ⟨z, hz, rfl⟩)⟩,
      hlarge k v (fun z hz => hAvoid z (Or.inl (Or.inl (Or.inl hz)))) hcover,
      fun z hz => hAvoid z (Or.inl (Or.inr hz)),
      (max_le_max le_rfl hi).trans_lt (max_lt_iff.mp hm).2,
      (fun z hz => hAvoid z (Or.inr hz)),
      (max_lt_iff.mp (max_lt_iff.mp cut).2).1,
      (le_max_left _ _).trans_lt (max_lt_iff.mp (max_lt_iff.mp cut).2).2,
      (max_lt_iff.mp (max_lt_iff.mp cut).2).2⟩

/-- A common fixed period is a special case of the bounded-period estimate. -/
theorem exists_menu_prime_conditions (D : Type) [Fintype D] [DecidableEq D]
    (b : ℕ) (M : Finset ℂ) {extra : Set ℂ} (hextra : extra.Finite)
    {n : ℕ} (hn : 0 < n) :
    ∃ (E : Set ℂ) (hE : E.Finite) (N : ℕ),
      (prolong_avoiding hE).choose ≤ N ∧
      ∀ (k : Type) [Field k] (v : Place k) {p : ℕ} [CharP k p],
        N < p → v.Avoids E → MenuPrimeConditions D b M extra hn v p := by
  obtain ⟨E, hE, N, hN, hcond⟩ := exists_bounded_menu_prime_conditions D b n M hextra
  exact ⟨E, hE, N, hN, fun k _ v _ _ hlt havoid => hcond k v hlt havoid hn le_rfl⟩

end Holant.Channel.Filtration

namespace Holant.Many.Restart.EmpiricalScan.Placed

open Pauli Cook.Directed Channel.Filtration
open Channel.Filtration.Physical (Input)

variable {C D W k : Type} [Field k] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype W] [DecidableEq W] {I : W → Type}
  [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {v : Descent.Place k} {pin : (Σ u, I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {b : ℕ} {s : EmpiricalScan d b} {M : FiniteForm.Menu}
  (P : Placed s M) {L : Finset ℂ} (t : ∀ u, Local.Directions (s.r.localDirections u))
  {p n : ℕ} [CharP k p] (hp : p.Prime) (hv : v.Rational p)

theorem integral_menu_of_prime_conditions
    (c : W → ℂ) (hc : ∀ w, c w ≠ 0) (hprod : ∏ w, c w = d.form.scale)
    (hphase : ∀ w, Local.UnitPalette v L (s.r.labelsAt pin w) (P.table t w))
    (hperiod : s.Selection.Period (s.r.updated s.adjusted t) n) (hn : 0 < n)
    {extra : Set ℂ} (hprime : MenuPrimeConditions D b L extra hn v p)
    {normal : Input k D I → Prop}
    (hout : normal ((P.fitted t c hc hprod hphase).entry hp hv hprime.admissible).answer) :
    Nonempty (Menu p normal d) :=
  P.integral_menu t hp hv hprime.admissible c hc hprod hphase hperiod hn hprime.bound
    hprime.large hprime.spectral hout

end Holant.Many.Restart.EmpiricalScan.Placed
