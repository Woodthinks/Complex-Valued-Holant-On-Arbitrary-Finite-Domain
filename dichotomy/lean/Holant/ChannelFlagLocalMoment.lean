import Holant.ChannelFlagQR
import Holant.ChannelFlagLocalAct

/-!
# Uniform marginals and the first-moment identity

Uniformity on a weight space is expressed by the vanishing of the
expectation of every operator traceless on each coordinate block.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Local

open Matrix Finset
open scoped Classical ComplexConjugate

variable {K I D : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]


def Traceless (p : D → D) (A : Matrix D D ℂ) :=
  ∀ t, ∑ j ∈ univ.filter (fun j => p j = t), A j j = 0

def axis (i : I) (A : Matrix D D ℂ) : Family ℂ I D := fun j => if j = i then A else 1

def Uniform (p : I → D → D) (f : Data ℂ I D) : Prop :=
  ∀ i Z, Traceless (p i) Z → pairing (action (axis i Z) f) (adj f) = 0

omit [DecidableEq I] [Fintype I] in
theorem Traceless.transport {p : D → D} {A : Matrix D D ℂ} (h : Traceless p A)
    {U : (Matrix D D ℂ)ˣ} (hu : Fiber.Preserves p U) :
    Traceless p (U.inv * A * U.val) := by
  intro t
  let P := diagonal (fun j => if p j = t then (1 : ℂ) else 0)
  have e : P * U.inv = U.inv * P := by
    ext i j
    rw [diagonal_mul,mul_diagonal]
    by_cases he : U.inv i j = 0
    · simp [he]
    rw [(hu.2 i j he),mul_comm]
  have hc (Z : Matrix D D ℂ) : (∑ j ∈ univ.filter (fun j => p j = t), Z j j) =
      trace (P * Z) := by
    simp [P,Matrix.trace,sum_filter]
  rw [hc,← mul_assoc,← mul_assoc,e,mul_assoc,Matrix.trace_mul_comm,← mul_assoc,
    mul_assoc A U.val U.inv,U.val_inv,mul_one,Matrix.trace_mul_comm]
  exact (hc A).symm.trans (h t)

variable {p : I → D → D} {f : Data ℂ I D} {g : Physical.Group ℂ I D}

theorem Uniform.transport (h : Uniform p f) (hb : Physical.Respects p g)
    (hu : ∀ i, Triangular.dot (g i) = 1) : Uniform p (action (plain g) f) := by
  intro i Z hz
  have hm : axis i Z * plain g = plain g * axis i ((g i).inv * Z * (g i).val) := by
    funext j
    by_cases he : j = i
    · subst j
      simp only [axis,plain,Pi.mul_apply,ite_true,← mul_assoc,(g i).val_inv,one_mul]
    · simp [axis,he]
  rw [← adj_action hu,← action_mul,hm,action_mul,invariant]
  exact h i _ (hz.transport (hb i))

def realDiag (w : D → ℝ) : Matrix D D ℂ := diagonal (fun j => (w j : ℂ))

theorem axis_real (i : I) (w : D → ℝ) (f : Data ℂ I D) (x : I → D) :
    action (axis i (realDiag w)) f x = (w (x i) : ℂ) * f x := by
  rw [action,sum_eq_single_of_mem x (mem_univ _)]
  · rw [kernel,prod_eq_single_of_mem i (mem_univ _)]
    · simp [axis,realDiag]
    · intro j _ h
      simp [axis,h]
  intro y _ hn
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
  apply mul_eq_zero_of_left
  apply prod_eq_zero (mem_univ j)
  by_cases h : j = i
  · subst j; simp [axis,realDiag,Ne.symm hj]
  · simp [axis,h,Ne.symm hj]

theorem Uniform.first_moment (h : Uniform p f) {w : I → D → ℝ} (hw : Physical.Centered p w) :
    ∑ x, value w x * Complex.normSq (f x) = 0 := by
  have e (i : I) : ∑ x, w i (x i) * Complex.normSq (f x) = 0 := by
    have hz : Traceless (p i) (realDiag (w i)) := by
      intro t
      simp [realDiag,← Complex.ofReal_sum,hw i t]
    have m := h i _ hz
    apply Complex.ofReal_injective
    refine Eq.trans ?_ (m.trans (map_zero Complex.ofRealHom).symm)
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.normSq_eq_conj_mul_self,
      pairing,axis_real,adj,Complex.star_def]
    exact sum_congr rfl fun x _ => by ring
  simp only [value,sum_mul]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => e i

theorem Uniform.fixed (h : Uniform p f) {w : I → D → ℝ} (hw : Physical.Centered p w)
    (hs : Safe f w) : Fixed f w := by
  have hn (x : I → D) : value w x * Complex.normSq (f x) ≤ 0 := by
    by_cases e : f x = 0
    · simp [e]
    exact mul_nonpos_of_nonpos_of_nonneg (hs x e) (Complex.normSq_nonneg _)
  intro x hx
  have e := (sum_eq_zero_iff_of_nonpos (fun x _ => hn x)).mp (h.first_moment hw) x (mem_univ x)
  exact (mul_eq_zero.mp e).resolve_right (Complex.normSq_pos.mpr hx).ne'

/-!
# Local splitting over the complex numbers

An admissible blockwise determinant-one filtration of an array with
uniform marginals admits a triangular correction that fixes both
the array and its conjugate in their respective representations.
-/



theorem Uniform.split (h : Uniform p f) {g : Physical.Group ℂ I D}
    (hg : Physical.Respects p g) {w : I → D → ℝ} (hw : Physical.Centered p w)
    (hs : Safe (action (plain g) f) w) :
    ∃ a : Physical.Group ℂ I D, Physical.Respects p a ∧ Packed.Filtered w w a ∧
      Fixed (action (plain a) (action (plain g) f)) w ∧
      Fixed (action (opposite a) (action (opposite g) (adj f))) (-w) := by
  choose a ha hd hu using fun i => Triangular.qr (p i) (w i) (g i) (hg i)
  have hb : Physical.Respects p (a*g) :=
    fun i => Triangular.block_mul (ha i) (hg i)
  have hf : Safe (action (plain (a*g)) f) w := by
    rw [action_plain]
    exact action_safe hs (fun i => (hd i).1)
  have he := (h.transport hb hu).fixed hw hf
  refine ⟨a,ha,hd,?_,?_⟩
  · rwa [← action_plain]
  rw [← action_opp,adj_action (g := a*g) hu]
  intro x hx
  rw [dual_value,he x (fun e => hx (by simp [adj,e])),neg_zero]

theorem Uniform.dualSafe (h : Uniform p f) : DualSafe p f (adj f) := by
  intro g hg w hw hs
  obtain ⟨a,_,ha,_,hd⟩ := h.split hg hw hs
  have hf := safe_opp (u := w) (fun x hx => (hd x hx).le) ha.inv
  rw [← action_opp a⁻¹ a,inv_mul_cancel] at hf
  have h₁ : opposite (1 : Physical.Group ℂ I D) = 1 := by
    funext i
    exact Matrix.transpose_one
  rwa [h₁,action_one] at hf

theorem Uniform.anchor (h : Uniform p f) (hn : f ≠ 0) : Anchor p f (adj f) :=
  ⟨adj_nz hn,h.dualSafe⟩


end Local
end Holant.Channel.Filtration