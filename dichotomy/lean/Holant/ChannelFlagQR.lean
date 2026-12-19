import Holant.ChannelFlagQRPivot
import Holant.ChannelFlagSmithUnits

/-!
# A unitary representative in any weighted block frame

This is the triangular reduction used in the local characteristic
zero argument. All weights are real and may have repetitions.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Triangular

open Matrix Finset Fiber
open scoped Classical ComplexConjugate

variable {D : Type} [Fintype D] [DecidableEq D] {p : D → D} {w : D → ℝ}

theorem orthogonalize (p : D → D) (w : D → ℝ) (s : Finset D)
    (A : (Matrix D D ℂ)ˣ) (ha : Preserves p A) (hr : Ready A s) :
    ∃ B : (Matrix D D ℂ)ˣ, Preserves p B ∧ Iso w w B ∧ Ready (B*A) ∅ := by
  induction s using Finset.strongInductionOn generalizing A with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e | he
    · subst s
      refine ⟨1,block_one,Iso.one _,?_⟩
      rwa [one_mul]
    obtain ⟨i,hi,h⟩ := exists_max_image s w he
    have hb := pivot_blocks ha i
    obtain ⟨B,h₁,h₂,h₃⟩ := ih (s.erase i) (erase_ssubset hi)
      (pivot A i*A) (block_mul hb ha) (pivot_ready hr)
    refine ⟨B*pivot A i,block_mul h₁ hb,h₂.mul (pivot_filtered hr h),?_⟩
    rwa [mul_assoc]

def normalize (A : (Matrix D D ℂ)ˣ) (i : D) : ℂˣ :=
  (Units.mk0 ((Real.sqrt (squareSize A i) : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (squareSize_pos A i)).ne'))⁻¹

theorem scale_dot (A : (Matrix D D ℂ)ˣ) (i : D) :
    ((normalize A i) : ℂ) * dot A i i * star ((normalize A i) : ℂ) = 1 := by
  have hp := squareSize_pos A i
  let t : ℂ := (Real.sqrt (squareSize A i) : ℂ)
  have hn : t ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have h : t * t = (squareSize A i : ℂ) := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt hp.le]
  have hs : star t = t := Complex.conj_ofReal _
  change t⁻¹ * dot A i i * star (t⁻¹) = 1
  rw [star_inv₀,hs,dot_diag,← h,← mul_assoc,inv_mul_cancel₀ hn,one_mul,mul_inv_cancel₀ hn]

theorem normed (A : (Matrix D D ℂ)ˣ) (hr : Ready A ∅) :
    dot (Smith.diagUnit (normalize A) * A) = 1 := by
  let x := fun i => (normalize A i : ℂ)
  change (diagonal x * A.val) * (diagonal x * A.val)ᴴ = 1
  rw [conjTranspose_mul,mul_assoc,← mul_assoc A.val,← mul_assoc,diagonal_conjTranspose]
  ext i j
  rw [mul_diagonal,diagonal_mul]
  by_cases e : i = j
  · subst j
    rw [one_apply_eq]
    exact scale_dot A i
  · rw [one_apply_ne e,show (A.val * A.valᴴ) i j = 0 from hr i (notMem_empty _) j e,mul_zero,zero_mul]

theorem qr (p : D → D) (w : D → ℝ) (A : (Matrix D D ℂ)ˣ) (ha : Preserves p A) :
    ∃ B : (Matrix D D ℂ)ˣ, Preserves p B ∧ Iso w w B ∧ dot (B*A) = 1 := by
  obtain ⟨B,hb,hw,hr⟩ := orthogonalize p w univ A ha (fun i hi => (hi (mem_univ i)).elim)
  let H := Smith.diagUnit (normalize (B*A))
  have hu : Preserves p H ∧ Iso w w H := by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> intro i j h <;> by_cases e : i = j
    all_goals first | rw [e] | simp [H,Smith.diagUnit,e] at h
  refine ⟨H*B,block_mul hu.1 hb,hu.2.mul hw,?_⟩
  rw [mul_assoc]
  exact normed _ hr


end Triangular
end Holant.Channel.Filtration