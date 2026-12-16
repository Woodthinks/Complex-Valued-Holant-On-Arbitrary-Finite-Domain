import Holant.AngleDeficit
import Holant.MomentSeparation

/-! Haar moments of balanced tensors, with or without one marked tensor.
Both assertions hold for the whole state space, before restricting to
the active marginal supports. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Gauge
open Filter Topology MeasureTheory _root_.Holant.Directed Moments

private theorem near_zero {X : Type} [TopologicalSpace X] [CompactSpace X]
    {q : X → ℝ} (hc : Continuous q) (hn : ∀ x, 0 ≤ q x) {P : X → Prop}
    (hp : ∀ x, q x = 0 → ∀ᶠ y in 𝓝 x, P y) : ∃ δ : ℝ, 0 < δ ∧ ∀ x, q x < δ → P x := by
  let C := (interior {x | P x})ᶜ
  have hC : IsCompact C := isOpen_interior.isClosed_compl.isCompact
  by_cases h : C.Nonempty
  · obtain ⟨u,hu,hmin⟩ := hC.exists_isMinOn h hc.continuousOn
    have hz : q u ≠ 0 := fun e => hu (mem_interior_iff_mem_nhds.mpr (hp u e))
    refine ⟨q u,lt_of_le_of_ne (hn u) hz.symm,fun x hx => ?_⟩
    exact interior_subset (s := {z | P z}) (Classical.byContradiction fun he => hx.not_ge (hmin he))
  · exact ⟨1,one_pos,fun x _ => interior_subset (s := {z | P z})
      (Classical.byContradiction fun he => h ⟨x,he⟩)⟩

variable {D : Type} [Fintype D] [DecidableEq D]

theorem tangent_overlap {T : Four D} (h : Balanced T) (R : Four D) :
    Moments.Tangent (energy T) (overlap T T) (overlap T R) (hsPair T R) := by
  let : CompactSpace (Rot D) := compact_rot
  intro ε hε
  refine near_zero (gap_cont T) (gap_nonneg T) ?_
  intro u hu
  have e := (gap_zero T u).mp hu
  have f : rotate u⁻¹ T = T := (congrArg (rotate u⁻¹) e).symm.trans (rot_inv u T)
  have h₀ : overlap T R u = hsPair T R := by rw [overlap,pair_move,f]
  have hc := (overlap_cont T R).tendsto u
  rw [h₀] at hc
  have ht : Tendsto (fun w => u⁻¹ * w) (𝓝 u) (𝓝 (1 : K D)) := by
    have hct : Continuous (fun w : K D => u⁻¹ * w) := continuous_const.mul continuous_id
    rw [← inv_mul_cancel u]
    exact hct.tendsto u
  filter_upwards [ht.eventually (local_control h ε hε), Metric.tendsto_nhds.mp hc ε hε]
    with w hw hr
  have h₁ : overlap T T (u⁻¹ * w) = overlap T T w := by
    rw [overlap,rot_mul,pair_move,inv_inv,e,overlap]
  rw [gap,h₁] at hw
  exact ⟨hw,by simpa only [dist_eq_norm] using hr.le⟩

def axis (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

theorem axis_energy (z w : ℂ) : ∑ b, (axis b z - axis b w)^2 = Complex.normSq (z-w) := by
  simp only [Fintype.sum_bool,axis,ite_true,Bool.false_eq_true,ite_false,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im]
  ring

def orbit_grid (T : Four D) : Grid (gap T) ((Port → D) × Bool) where
  chart g p := axis p.2 (rotate g T p.1) + (energy T + 1)
  side := ⌈2 * (energy T + 1)⌉₊ + 1
  positive := Nat.succ_pos _
  bound := by
    rintro g ⟨x,b⟩
    have hl := entry_le_energy (rotate g T) x
    rw [rotate_energy, Complex.normSq_eq_norm_sq] at hl
    have h : ‖rotate g T x‖ ≤ energy T + 1 := by nlinarith [sq_nonneg (‖rotate g T x‖ - 1)]
    have he : |axis b (rotate g T x)| ≤ energy T + 1 := by
      cases b
      · exact (Complex.abs_re_le_norm _).trans h
      · exact (Complex.abs_im_le_norm _).trans h
    obtain ⟨ha,hb⟩ := abs_le.mp he
    simp only [Nat.cast_add,Nat.cast_one]
    constructor <;> linarith [Nat.le_ceil (2 * (energy T+1))]
  compare := by
    intro g h
    rw [Fintype.sum_prod_type]
    simp only [add_sub_add_right_eq_sub,axis_energy]
    have he := gap_eq T g h
    have hn := gap_nonneg T (h⁻¹*g)
    change gap T _ ≤ energy (rotate g T - rotate h T)
    linarith

end Holant.Gauge
