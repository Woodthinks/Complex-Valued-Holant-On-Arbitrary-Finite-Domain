import Holant.ChannelFlagQRStep

/-!
# Orthogonal rows by block-triangular changes
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Triangular

open Matrix Finset Fiber
open scoped Classical ComplexConjugate

variable {D : Type} [Fintype D] [DecidableEq D] {p : D → D} {w : D → ℝ}

variable {A : (Matrix D D ℂ)ˣ}

theorem pivot_blocks (h : Preserves p A) (i : D) : Preserves p (pivot A i) := by
  have he (j : D) (hne : p j ≠ p i) : factor A i j = 0 := by
    have hn := not_ne_iff.mp fun e => hne (dot_blocks h j i e)
    simp [factor,hn]
  constructor <;> intro j k z <;> by_contra hn
  · change ((1 : Matrix D D ℂ) - shear i (factor A i)) k j ≠ 0 at z
    have hne : k ≠ j := fun e => hn (congrArg p e.symm)
    by_cases e : k = i
    · subst k; simp [hne,shear,he j hn] at z
    · simp [hne,shear,e] at z
  · change ((1 : Matrix D D ℂ) + shear i (factor A i)) k j ≠ 0 at z
    have hne : k ≠ j := fun e => hn (congrArg p e.symm)
    by_cases e : k = i
    · subst k; simp [hne,shear,he j hn] at z
    · simp [hne,shear,e] at z

def Ready (A : (Matrix D D ℂ)ˣ) (s : Finset D) : Prop :=
  ∀ j ∉ s, ∀ k, j ≠ k → dot A j k = 0

theorem pivot_filtered {s : Finset D} {i : D} (hr : Ready A s)
    (h : ∀ j ∈ s, w j ≤ w i) : Iso w w (pivot A i) := by
  apply down_iso
  intro j k z
  change ((1 : Matrix D D ℂ) - shear i (factor A i)) k j ≠ 0 at z
  by_cases e : k = j
  · rw [e]
  by_cases hk : k = i
  · subst k
    by_cases hj : j ∈ s
    · exact h j hj
    simp [e,shear,factor,hr j hj i (Ne.symm e)] at z
  simp [e,shear,hk] at z

theorem after_pivot (A : (Matrix D D ℂ)ˣ) (i j k : D) :
    dot (pivot A i * A) j k = dot A j k - factor A i j * dot A i k -
      (dot A j i - factor A i j * dot A i i) * star (factor A i k) := by
  change ((pivot A i).val * A.val * ((pivot A i).val * A.val)ᴴ) j k = _
  rw [conjTranspose_mul,mul_assoc,← mul_assoc A.val,← mul_assoc]
  change (((pivot A i).val * dot A) * ((1 : Matrix D D ℂ) - shear i (factor A i))ᵀᴴ) j k = _
  have he : ((1 : Matrix D D ℂ) - shear i (factor A i))ᵀᴴ =
      1 - shear i (fun l => star (factor A i l)) := by
    rw [transpose_sub,transpose_one,conjTranspose_sub,conjTranspose_one]
    congr 1
    ext l m
    by_cases e : l = i <;> simp [shear,e]
  rw [he,mul_sub,mul_one,Matrix.sub_apply,mul_shear,pivot_dot,pivot_dot]

theorem pivot_ready {s : Finset D} {i : D} (hr : Ready A s) :
    Ready (pivot A i * A) (s.erase i) := by
  intro j hj k hne
  by_cases e : j = i
  · subst j
    rw [dot_symm,after_pivot]
    simp [factor,hne.symm,div_mul_cancel₀ _ (dot_nz A i)]
  have hn : j ∉ s := fun h => hj (mem_erase.mpr ⟨e,h⟩)
  rw [after_pivot,hr j hn k hne,hr j hn i e]
  simp [factor,hr j hn i e]


end Triangular
end Holant.Channel.Filtration