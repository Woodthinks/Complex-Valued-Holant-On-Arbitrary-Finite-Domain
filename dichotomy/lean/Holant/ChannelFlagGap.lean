import Holant.ChannelFlagSlice
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Pairing by gaps of a filtration

The contribution of an early subspace is minus its volume times the gap
above it. Nonnegative gaps turn the restricted volume inequality into
concavity on every apartment. This argument works over the residue field.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset

variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]

theorem gaps (s : Finset ℝ) (t : ℝ) (h : ∀ z ∈ s, z ≤ t) :
    ∃ f : ℝ → ℝ, (∀ z, 0 ≤ f z) ∧
      ∀ z ∈ s, t - z = ∑ u ∈ s, if z ≤ u then f u else 0 := by
  induction s using Finset.induction_on_max generalizing t with
  | empty => exact ⟨fun _ => 0,fun _ => le_rfl,by simp⟩
  | insert a s ha ih =>
    obtain ⟨g,gp,gh⟩ := ih a (fun u hu => (ha u hu).le)
    let f := fun u => if u = a then t-a else g u
    have fa : f a = t-a := ite_eq_left rfl
    have na : a ∉ s := fun e => (ha a e).false
    have fs (u : ℝ) (hu : u ∈ s) : f u = g u := ite_eq_right (ha u hu).ne
    refine ⟨f,fun z => ?_,fun z hz => ?_⟩
    · by_cases e : z = a
      · rw [e,fa]
        exact sub_nonneg.mpr (h a (by simp))
      · rw [show f z = g z from ite_eq_right e]
        exact gp z
    · rw [sum_insert na,fa]
      rcases mem_insert.mp hz with h|h
      · subst z
        rw [ite_eq_left le_rfl,Finset.sum_eq_zero (fun u hu => ite_eq_right (ha u hu).not_ge),add_zero]
      · rw [ite_eq_left (ha z h).le,show t-z = (t-a) + (a-z) by ring,gh z h]
        congr 1
        exact Finset.sum_congr rfl (fun u hu => by rw [fs u hu])

def below (y : Flag K V) (u : ℝ) : Submodule K V := level y (max u (-2)) (le_max_right _ _)

variable [Finite V] [FiniteDimensional K V]

theorem gap_pairing (y : Flag K V) :
    ∃ (s : Finset ℝ) (f : ℝ → ℝ), (∀ u, 0 ≤ f u) ∧
      ∀ x : Flag K V, pairing x y = volume x - ∑ u ∈ s, f u * volume (restrict x (below y u)) := by
  classical
  let _ := Fintype.ofFinite V
  let s := univ.image y.ht
  obtain ⟨f,fp,fg⟩ := gaps s 1 (by
    intro z hz
    obtain ⟨v,_,rfl⟩ := mem_image.mp hz
    exact y.upper v)
  refine ⟨s,f,fp,fun x => ?_⟩
  let b := common x y
  have hx : Adapted x b := first_common x y
  have hy : Adapted y b := second_common x y
  have eq (u : ℝ) (hu : u ∈ s) :
      f u * volume (restrict x (below y u)) =
        ∑ i, x.ht (b i) * (if y.ht (b i) ≤ u then f u else 0) := by
    have lb : -2 ≤ u := by
      obtain ⟨v,_,rfl⟩ := mem_image.mp hu
      exact y.zero.symm.trans_le (y.zero_le _)
    rw [below,volume_slice hx hy,Finset.sum_filter,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [max_eq_left lb]
    split <;> simp [mul_comm]
  rw [Finset.sum_congr rfl eq,Finset.sum_comm,volume_eq hx,pairing_eq hx hy,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum,← fg _ (mem_image_of_mem _ (mem_univ (b i)))]
  ring

variable {x y z : Flag K V}

theorem pairing_concave {a d : ℝ} (h : ∀ v, z.ht v ≤ a*x.ht v + d*y.ht v)
    (e : volume z = a*volume x + d*volume y) (w : Flag K V) :
    a*pairing x w + d*pairing y w ≤ pairing z w := by
  obtain ⟨s,f,fp,fg⟩ := gap_pairing w
  rw [fg x,fg y,fg z,e]
  have hle : (∑ u ∈ s, f u * volume (restrict z (below w u))) ≤
      a * ∑ u ∈ s, f u * volume (restrict x (below w u)) +
      d * ∑ u ∈ s, f u * volume (restrict y (below w u)) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => (mul_le_mul_of_nonneg_left
      (mixed_slice h (below w u)) (fp u)).trans ?_
    exact le_of_eq (by ring)
  linarith

end Holant.Channel.Filtration
