import Holant.ChannelPowers
import Holant.ChannelVariation

/-!
# Finite spectral interpolation in a possibly nonunital algebra

If a subspace is closed under products and contains a matrix in unitary
diagonal form, it contains the result of every function on that finite
spectrum which fixes zero. When the identity is present, zero may be
sent to any value.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

open Gauge Corners

variable [DecidableEq X] [Fintype X] {T : Submodule ℂ (Op X)}
variable {U : Rot X} {p q : X → ℂ}

theorem rotate_add (U : Rot X) (p q : X → ℂ) :
    rotateDiagonal U (p+q) = rotateDiagonal U p + rotateDiagonal U q := by
  unfold rotateDiagonal
  rw [← map_add,Matrix.diagonal_add]
  rfl

def Multiplicative (T : Submodule ℂ (Op X)) := ∀ A ∈ T, ∀ B ∈ T, A * B ∈ T

theorem spectral_selector (hm : Multiplicative T) (hp : rotateDiagonal U p ∈ T)
    {z : ℂ} (hz : z ≠ 0 ∨ 1 ∈ T) (s : Finset ℂ) :
    ∃ w : X → ℂ, rotateDiagonal U w ∈ T ∧
      (∀ i, p i = z → w i = 1) ∧ (∀ i, p i ≠ z → p i ∈ s → w i = 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rcases hz with h|h
    · exact ⟨z⁻¹ • p,by rw [rotateDiagonal_smul]; exact T.smul_mem _ hp,
        fun i hi => by simp [hi,h],by simp⟩
    · exact ⟨1,by rw [rotateDiagonal_one]; exact h,fun _ _ => rfl,by simp⟩
  | @insert d s _ ih =>
    obtain ⟨w,hw,ht,hv⟩ := ih
    by_cases he : z = d
    · exact ⟨w,hw,ht,fun i hi hs => hv i hi ((Finset.mem_insert.mp hs).resolve_left (he ▸ hi))⟩
    refine ⟨(z-d)⁻¹ • (w*p - d • w),?_,?_,?_⟩
    · rw [rotateDiagonal_smul,rotateDiagonal_sub,← rotateDiagonal_mul,rotateDiagonal_smul]
      exact T.smul_mem _ (T.sub_mem (hm _ hw _ hp) (T.smul_mem d hw))
    · intro i hi
      simp [ht i hi,hi,sub_ne_zero.mpr he]
    · intro i hi hs
      rcases Finset.mem_insert.mp hs with he'|he'
      · simp [he',mul_comm]
      · simp [hv i hi he']

theorem spectral_substitution (hm : Multiplicative T) (hp : rotateDiagonal U p ∈ T)
    (he : ∀ i j, p i = p j → q i = q j)
    (hz : (∀ i, p i = 0 → q i = 0) ∨ 1 ∈ T) : rotateDiagonal U q ∈ T := by
  classical
  have restricted (s : Finset ℂ) :
      rotateDiagonal U (fun i => if p i ∈ s then q i else 0) ∈ T := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty,↓reduceIte]
      exact (rotateDiagonal_zero U).symm ▸ T.zero_mem
    | @insert d s hd ih =>
      by_cases h : ∃ i, p i = d ∧ q i ≠ 0
      · obtain ⟨i,hi,hq⟩ := h
        have h0 : d ≠ 0 ∨ 1 ∈ T := hz.imp (fun h1 h2 => hq (h1 i (hi.trans h2))) id
        obtain ⟨w,hw,h1,h2⟩ := spectral_selector hm hp h0 (Finset.univ.image p)
        have hw' : (fun j => if p j ∈ insert d s then q j else 0) =
            (fun j => if p j ∈ s then q j else 0) + q i • w := by
          funext j
          by_cases hj : p j = d
          · have hq' := he j i (hj.trans hi.symm)
            simp [hj,hd,hq',h1 j hj]
          · simp [hj,h2 j hj (Finset.mem_image_of_mem p (Finset.mem_univ j))]
        rw [hw',rotate_add,rotateDiagonal_smul]
        exact T.add_mem ih (T.smul_mem _ hw)
      · have hw' : (fun j => if p j ∈ insert d s then q j else 0) =
            (fun j => if p j ∈ s then q j else 0) := by
          funext j
          by_cases hj : p j = d
          · have hq : q j = 0  := Classical.byContradiction fun hq => h ⟨j,hj,hq⟩
            simp [hq]
          · simp [hj]
        rw [hw']
        exact ih
  have he' : (fun i => if p i ∈ Finset.univ.image p then q i else 0) = q := by
    funext i
    simp [Finset.mem_image_of_mem p (Finset.mem_univ i)]
  simpa only [he'] using restricted (Finset.univ.image p)

theorem support_mem (hm : Multiplicative T) {M : Op X} (h : M.PosSemidef) (ha : M ∈ T) :
    powerAt h 0 ∈ T := by
  let p : X → ℂ := fun i => h.isHermitian.eigenvalues i
  have hs : rotateDiagonal h.isHermitian.eigenvectorUnitary p = M :=
    h.isHermitian.spectral_theorem.symm
  have hp : rotateDiagonal h.isHermitian.eigenvectorUnitary p ∈ T := by rw [hs]; exact ha
  unfold powerAt
  refine spectral_substitution hm hp ?_ (Or.inl ?_)
  · intro i j he
    have hj := Complex.ofReal_injective he
    simp [hj]
  · intro i hi
    have hj := Complex.ofReal_eq_zero.mp hi
    simp [hj]

omit [DecidableEq X] in
theorem copies_multiplicative {S : Set (Op X)}
    (h : ∀ M ∈ S, ∀ N ∈ S, M * N ∈ S) (n : ℕ) :
    Multiplicative (copies S n) := fun _ ha _ hb => copies_mul h ha hb

end Holant.Channel.Mixing