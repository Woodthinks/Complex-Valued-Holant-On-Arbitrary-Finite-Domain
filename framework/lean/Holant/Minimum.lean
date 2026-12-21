import Holant.Criterion

/-!
# Minimum energy in a two-loop orbit closure

The energy is the squared Euclidean norm of the four-tensor. Each sublevel
set lies in a product of compact disks, one for each table entry. This gives
existence of a minimizer on the orbit closure, including the zero case.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Gauge

variable {D : Type}

def loopArgs (a : Bool) : (D × D × D × D) ≃ (Port → D) where
  toFun p :=
    if a then Cover.args p.2.2.1 p.2.2.2 p.1 p.2.1
    else Cover.args p.1 p.2.1 p.2.2.1 p.2.2.2
  invFun x :=
    if a then (x (true,false), x (true,true), x (false,false), x (false,true))
    else (x (false,false), x (false,true), x (true,false), x (true,true))
  left_inv := by
    rintro ⟨i,j,k,l⟩
    cases a <;> rfl
  right_inv := by
    intro x
    funext p
    rcases p with ⟨_|_, _|_⟩ <;> cases a <;> rfl

variable [Fintype D]

def energy (T : Four D) : ℝ := ∑ x : Port → D, Complex.normSq (T x)

theorem energy_loop (T : Four D) (a : Bool) :
    energy T = ∑ i, ∑ j, ∑ k, ∑ l, Complex.normSq (Directed.loop T a i j k l) := by
  unfold energy
  rw [← (loopArgs a).sum_comp (fun x => Complex.normSq (T x))]
  simp only [Fintype.sum_prod_type]
  cases a <;> rfl

theorem energy_continuous : Continuous (energy (D := D)) := by
  unfold energy
  apply continuous_finsetSum
  intro x _
  exact Complex.continuous_normSq.comp (continuous_apply x)

theorem entry_le_energy (T : Four D) (x : Port → D) :
    Complex.normSq (T x) ≤ energy T :=
  Finset.single_le_sum (f := fun y => Complex.normSq (T y))
    (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ x)

theorem energy_nonneg (T : Four D) : 0 ≤ energy T :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem energy_eq_zero_iff (T : Four D) : energy T = 0 ↔ T = 0 := by
  constructor
  · intro h
    funext x
    exact Complex.normSq_eq_zero.mp (le_antisymm ((entry_le_energy T x).trans h.le)
      (Complex.normSq_nonneg _))
  · rintro rfl
    simp [energy]

theorem energy_sublevel_compact (c : ℝ) : IsCompact {U : Four D | energy U ≤ c} := by
  let disks : (Port → D) → Set ℂ := fun _ => Metric.closedBall 0 (Real.sqrt c)
  have hK : IsCompact (Set.univ.pi disks) :=
    isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  refine hK.of_isClosed_subset (isClosed_le energy_continuous continuous_const) ?_
  intro U hU x _
  apply Metric.mem_closedBall.mpr
  rw [dist_zero_right]
  apply Real.le_sqrt_of_sq_le
  rw [← Complex.normSq_eq_norm_sq]
  exact (entry_le_energy U x).trans hU

variable [DecidableEq D]

/-- The initial tensor provides a finite cutoff. Every point outside that
sublevel has higher energy than the minimizer inside it. -/
theorem minimum_exists (T : Four D) :
    ∃ U ∈ closure (orbit T), ∀ V ∈ closure (orbit T), energy U ≤ energy V := by
  let S := closure (orbit T) ∩ {U : Four D | energy U ≤ energy T}
  have hS : IsCompact S := (energy_sublevel_compact (energy T)).inter_left isClosed_closure
  have hT : T ∈ S := ⟨mem_closure T, show energy T ≤ energy T from le_rfl⟩
  obtain ⟨U, hU, hmin⟩ := hS.exists_isMinOn ⟨T, hT⟩ energy_continuous.continuousOn
  refine ⟨U, hU.1, ?_⟩
  intro V hV
  rcases le_total (energy V) (energy T) with hv | hv
  · exact hmin (show V ∈ S from ⟨hV, hv⟩)
  · exact le_trans hU.2 hv

/-- Attaining zero is equivalent to the null orbit-closure case. -/
theorem minimum_zero_iff {T U : Four D} (hU : U ∈ closure (orbit T))
    (hmin : ∀ V ∈ closure (orbit T), energy U ≤ energy V) :
    U = 0 ↔ 0 ∈ closure (orbit T) := by
  constructor
  · intro h
    exact h ▸ hU
  · intro h
    apply (energy_eq_zero_iff U).mp
    exact le_antisymm ((hmin 0 h).trans ((energy_eq_zero_iff 0).mpr rfl).le)
      (energy_nonneg U)

end Holant.Gauge
