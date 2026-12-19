import Holant.ChannelFlagQRStep
import Holant.ChannelFlagCenter

/-!
# Local arrays and their duals

The incidence orientation is absorbed into the corresponding basis
change. In particular the dual array always sees the inverse transpose.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Local

open Matrix Finset
open scoped Classical ComplexConjugate

variable {K I D : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]

abbrev Data (K I D : Type) := (I → D) → K
abbrev Family (K I D : Type) := I → Matrix D D K

variable {R : Type}

def kernel [CommRing R] (A : Family R I D) (x y : I → D) := ∏ i, A i (x i) (y i)

def action [CommRing R] (A : Family R I D) (f : Data R I D) (x : I → D) :=
  ∑ y, kernel A x y * f y

def plain (g : Physical.Group K I D) : Family K I D := fun i => (g i).val

def opposite (g : Physical.Group K I D) : Family K I D := fun i => (g i).invᵀ

def value (w : I → D → ℝ) (x : I → D) := ∑ i, w i (x i)

def Safe (f : Data K I D) (w : I → D → ℝ) := ∀ x, f x ≠ 0 → value w x ≤ 0

def Fixed (f : Data K I D) (w : I → D → ℝ) := ∀ x, f x ≠ 0 → value w x = 0

variable {f : Data K I D} {g h : Physical.Group K I D} {u v : I → D → ℝ}

omit [DecidableEq D] in
theorem kernel_mul (A B : Family K I D) (x y : I → D) :
    kernel (A*B) x y = ∑ z, kernel A x z * kernel B z y := by
  simp only [kernel,Pi.mul_apply,Matrix.mul_apply,← prod_mul_distrib]
  exact Fintype.prod_sum (κ := fun _ => D) (fun i j => A i (x i) j * B i j (y i))

omit [DecidableEq D] in
theorem action_mul (A B : Family K I D) (f : Data K I D) :
    action (A*B) f = action A (action B f) := by
  funext x
  simp only [action,kernel_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem action_one (f : Data K I D) : action 1 f = f := by
  funext x
  rw [action,sum_eq_single_of_mem x (mem_univ _)]
  · simp [kernel]
  · intro y _ hn
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    apply mul_eq_zero_of_left
    apply prod_eq_zero (mem_univ i)
    exact one_apply_ne (Ne.symm hi)

theorem action_plain (g h : Physical.Group K I D) (f : Data K I D) :
    action (plain (g*h)) f = action (plain g) (action (plain h) f) :=
  action_mul _ _ _

theorem action_opp (g h : Physical.Group K I D) (f : Data K I D) :
    action (opposite (g*h)) f = action (opposite g) (action (opposite h) f) := by
  rw [← action_mul]
  refine congrArg (fun a => action a f) (funext fun i => ?_)
  exact transpose_mul _ _

omit [DecidableEq D] in
theorem action_safe {A : Family K I D} (hu : Safe f u)
    (ha : ∀ i, Triangular.Down (u i) (v i) (A i)) : Safe (action A f) v := by
  intro x h
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero h
  refine le_trans (sum_le_sum (fun i _ => ha i (x i) (y i) ?_))
    (hu y (right_ne_zero_of_mul hy))
  exact fun e => hy (mul_eq_zero_of_left (prod_eq_zero (mem_univ i) e) _)

theorem safe_opp (hu : Safe f (-u)) (hg : Packed.Filtered u v g) :
    Safe (action (opposite g) f) (-v) := by
  apply action_safe hu
  exact fun i j k h => neg_le_neg ((hg i).2 k j h)

omit [DecidableEq I] [DecidableEq D] [Fintype D] in
theorem dual_value (u : I → D → ℝ) (x : I → D) : value (-u) x = - value u x := by
  simp [value]

/-!
# Local first moments and dual vectors

The bilinear pairing is preserved when the second tensor transforms
by inverse transposes. A unitary frame takes the coordinatewise
complex conjugate into the new complex conjugate.
-/


def pairing (f d : Data K I D) := ∑ x, d x * f x

omit [DecidableEq D] in
theorem pair_action (A : Family K I D) (f d : Data K I D) :
    pairing (action A f) d = pairing f (action (fun i => (A i)ᵀ) d) := by
  simp only [pairing,action,kernel,Finset.mul_sum,Finset.sum_mul,transpose_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem invariant (g : Physical.Group K I D) (f d : Data K I D) :
    pairing (action (plain g) f) (action (opposite g) d) = pairing f d := by
  rw [pair_action,← action_mul]
  have h : (fun i => (plain g i)ᵀ) * opposite g = 1 := by
    funext i
    change (g i).valᵀ * (g i).invᵀ = 1
    rw [← transpose_mul,(g i).inv_val,transpose_one]
  rw [h,action_one]

variable {p : I → D → D}

def DualSafe (p : I → D → D) (f d : Data K I D) : Prop :=
  ∀ g : Physical.Group K I D, Physical.Respects p g →
    ∀ w, Physical.Centered p w → Safe (action (plain g) f) w →
      Safe (action (opposite g) d) (-w)

structure Anchor (p : I → D → D) (f d : Data K I D) : Prop where
  nz : pairing f d ≠ 0
  safe : DualSafe p f d

theorem Anchor.feasible {f d : Data K I D} (h : Anchor p f d)
    {g : Physical.Group K I D} (hg : Physical.Respects p g)
    {w : I → D → ℝ} (hw : Physical.Centered p w) :
    ∃ x, action (plain g) f x ≠ 0 ∧ 0 ≤ value w x := by
  by_contra! hn
  have hc : Safe (action (plain g) f) w := fun x hx => (hn x hx).le
  have hz := h.safe g hg w hw hc
  have he := (invariant g f d).trans_ne h.nz
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero he
  have h₀ := hz x (left_ne_zero_of_mul hx)
  rw [dual_value] at h₀
  exact (hn x (right_ne_zero_of_mul hx)).not_ge (neg_nonpos.mp h₀)

def adj (f : Data ℂ I D) : Data ℂ I D := fun x => star (f x)

theorem adj_action {g : Physical.Group ℂ I D} (hu : ∀ i, Triangular.dot (g i) = 1)
    (f : Data ℂ I D) :
    action (opposite g) (adj f) = adj (action (plain g) f) := by
  have he (i : I) : (g i).inv = (g i).valᴴ := by
    calc
      _ = (g i).inv * Triangular.dot (g i) := by rw [hu,mul_one]
      _ = _ := by rw [Triangular.dot,← mul_assoc,(g i).inv_val,one_mul]
  funext x
  simp only [opposite,plain,adj,action,kernel,he,transpose_apply,conjTranspose_apply,
    Complex.star_def,map_sum,map_mul,map_prod]

omit [DecidableEq D] in
theorem adj_nz {f : Data ℂ I D} (hf : f ≠ 0) : pairing f (adj f) ≠ 0 := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hf
  have he : pairing f (adj f) = ((∑ x, Complex.normSq (f x) : ℝ) : ℂ) := by
    simp [pairing,adj,Complex.normSq_eq_conj_mul_self]
  rw [he,Complex.ofReal_ne_zero]
  exact (sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨x,mem_univ x,Complex.normSq_pos.mpr hx⟩).ne'


end Local
end Holant.Channel.Filtration