import Holant.SheetAverage
import Holant.ClosedBase
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Two consequences of the permutation span. Closed cover values separate
balanced tensors up to the independent unitary actions. Cutting one sheet
out of all coverings of a balanced tensor spans its dual adjoint. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Invariant

open _root_.Holant.Directed Gauge Moments MeasureTheory

variable {D : Type} [Fintype D] [DecidableEq D] {T U : Four D}

omit [DecidableEq D] in
theorem close_eq_of_value_eq (hv : ∀ c : Cover, c.value T = c.value U)
    {n : ℕ} (σ : Bool → Equiv.Perm (Fin n)) :
    close σ (fun _ => T) = close σ (fun _ => U) := by
  let c : Cover := ⟨n,σ false,σ true⟩
  have e : c.perm = σ := by funext i; cases i <;> rfl
  rw [close_uniform,close_uniform,← e,← Cover.value_eq_sum,← Cover.value_eq_sum,hv]

theorem recover_smaller (ht : Balanced T) (h : energy U ≤ energy T)
    (hv : ∀ c : Cover, c.value T = c.value U) : ∃ u, rotate u U = T := by
  let : CompactSpace (Rot D) := compact_rot
  let : MeasurableSpace (K D) := borel _
  let : BorelSpace (K D) := ⟨rfl⟩
  let μ := (Measure.haar : Measure (K D))
  apply moments_recover (μ := μ) ht h
  intro n
  have e := averaged_eq μ (fun _ : Fin n => T) (fun _ => U) (close_eq_of_value_eq hv)
  have he (V : Four D) : moment μ (overlap T V) (fun _ => 1) n =
      ∫ g, ∏ _ : Fin n, overlap T V g ∂μ := by
    simp [moment]
  rw [he,he,integrated_overlap μ (r := fun _ : Fin n => T) (t := fun _ => T),
    integrated_overlap μ (r := fun _ : Fin n => T) (t := fun _ => U), e]

theorem covers_separate (ht : Balanced T) (hu : Balanced U) :
    (∀ c : Cover, c.value T = c.value U) ↔ ∃ u, rotate u T = U := by
  constructor
  · intro hv
    rcases le_total (energy T) (energy U) with he|he
    · exact recover_smaller hu he (fun c => (hv c).symm)
    obtain ⟨u,e⟩ := recover_smaller ht he hv
    exact ⟨u⁻¹,by rw [← e,rot_inv]⟩
  · rintro ⟨u,rfl⟩ c
    exact (value_invariant _ _ c).symm

theorem covers_iff_minimizers (T U : Four D) :
    (∀ c : Cover, c.value T = c.value U) ↔ ∃ u, rotate u (minimizer T) = minimizer U := by
  rw [← covers_separate (minimizer_balanced T) (minimizer_balanced U)]
  simp only [closure_invariant (minimizer_mem T),closure_invariant (minimizer_mem U)]

theorem passes_of_values (hv : ∀ c : Cover, c.value T = c.value U) :
    PassesBase T ↔ PassesBase U := by
  obtain ⟨u,he⟩ := (covers_iff_minimizers T U).mp hv
  rw [passes_minimizer T, passes_minimizer U, ← he,rotate_zero_iff,ordinary_rotate_iff]

theorem vanishing_iff (T : Four D) :
    (∀ c : Cover, 0 < c.n → c.value T = 0) ↔ 0 ∈ closure (orbit T) := by
  constructor
  · intro hv
    have he : ∀ c : Cover, c.value T = c.value (0 : Four D) := by
      intro c
      by_cases hn : c.n = 0
      · have : IsEmpty (Fin c.n) := Fin.isEmpty_iff.mpr hn
        simp [Cover.value]
      · rw [hv c (Nat.pos_of_ne_zero hn)]
        simp [Cover.value,hn]
    obtain ⟨u,hu⟩ := (covers_iff_minimizers _ _).mp he
    have hz : minimizer (0 : Four D) = 0 := by
      rw [← energy_eq_zero_iff]
      exact le_antisymm ((minimizer_le _ _ (mem_closure _)).trans
          ((energy_eq_zero_iff _).mpr rfl).le) (energy_nonneg _)
    rw [hz,rotate_zero_iff] at hu
    exact hu ▸ minimizer_mem T
  · intro hv c hn
    rw [← closure_invariant hv]
    simp [Cover.value, Nat.ne_of_gt hn]

abbrev CutIndex := (n : ℕ) × (Bool → Equiv.Perm (Option (Fin n)))

def marked {n : ℕ} (T R : Four D) : Option (Fin n) → Four D
  | none => R
  | some _ => T

omit [DecidableEq D] in
theorem close_marked (T R : Four D) {n : ℕ} (σ : Bool → Equiv.Perm (Option (Fin n))) :
    close σ (marked T R) =
      ∑ x : Words (Option (Fin n)) D,
        R (merge (x none) (shuffle σ x none)) *
          ∏ i, T (merge (x (some i)) (shuffle σ x (some i))) := by
  simp only [close,body,stack,op,Matrix.of_apply,Fintype.prod_option,marked]

def cut (T : Four D) (s : CutIndex) : Module.Dual ℂ (Four D) where
  toFun R := close s.2 (marked T R)
  map_add' R S := by simp only [close_marked,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c R := by
    simp only [close_marked,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_assoc]

def adjoint (T : Four D) : Module.Dual ℂ (Four D) where
  toFun := hsPair T
  map_add' R S := by simp only [hsPair,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c R := pair_smul T R c

theorem marked_zero (ht : Balanced T) (R : Four D) (h : ∀ i, cut T i R = 0) :
    adjoint T R = 0 := by
  let : CompactSpace (Rot D) := compact_rot
  let : MeasurableSpace (K D) := borel _
  let : BorelSpace (K D) := ⟨rfl⟩
  let μ := (Measure.haar : Measure (K D))
  apply marked_moments (μ := μ) ht
  intro n
  have hz := averaged_zero μ (marked (n := n) T R) (fun σ => h ⟨n,σ⟩)
  have e := integrated_overlap μ (fun _ => T) (marked (n := n) T R)
  rw [hz] at e
  simpa only [moment,Fintype.prod_option,marked,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,Matrix.zero_apply,zero_mul,mul_zero,Finset.sum_const_zero,mul_comm] using e

theorem adjoint_span (ht : Balanced T) :
    adjoint T ∈ Submodule.span ℂ (Set.range (cut T)) := by
  let W := Submodule.span ℂ (Set.range (cut T))
  change adjoint T ∈ W
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W),
    Submodule.mem_dualAnnihilator]
  intro R hR
  exact marked_zero ht R (fun i => (Submodule.mem_dualCoannihilator R).mp hR (cut T i)
    (Submodule.subset_span (Set.mem_range_self _)))

end Holant.Invariant
