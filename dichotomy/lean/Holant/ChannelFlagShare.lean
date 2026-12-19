import Holant.ChannelFlagMixture
import Holant.ChannelFlagLicensed
import Holant.ClassicalGridSpectra

/-!
# The same faithful marginal in each active branch

A mixed positive Gram test makes every pair of projected densities
orthogonal or proportional. Every density meeting the selected sector
therefore contributes on one common positive ray.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Channel.Filtration
namespace Positive

open Matrix Finset Holant.Pauli Holant.Pauli.Conditional Holant.Pauli.Change
open Holant.Pauli.Slot Holant.Pauli.Slot.Array
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {H : Type} [Fintype H] [DecidableEq H]
  {B J : H → Type} [∀ t, Fintype (B t)] [∀ t, Fintype (J t)]
  {E : ∀ t, J t → Op (B t)} (L : ∀ t, Grid (E t))
  (f : Config B → ℂ) (a : Config J) (t : H) (i : (L t).I)

section Compare

variable {X Y Z I : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype I]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq I]
  {R : I → Op Z} {M : I → Op X} {V : Matrix X Y ℂ}

theorem compressed_ray (he : Sectors R) (hp : ∀ b, (M b).PosSemidef)
    (hg : Reader.Pass (Reader.controlled R R (fun b c => trace (M b * M c))))
    (hi : Vᴴ * V = 1) {u : I} (hu : powerAt (hp u) 0 = V * Vᴴ) (b : I) :
    ∃ c : ℂ, Vᴴ * M b * V = c • (Vᴴ * M u * V) := by
  by_cases ht : trace (M u * M b) = 0
  · have hz := disjoint_positive (hp u) (hp b) ht
    have hk : V * Vᴴ * M b = 0 := by
      rw [← hu,← neg_add_cancel (1 : ℝ),← powerAt_mul,powerAt_one,
        Matrix.mul_assoc,hz,Matrix.mul_zero]
    refine ⟨0,?_⟩
    have hw := congrArg (fun A => Vᴴ * A) hk
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hi,Matrix.one_mul,Matrix.mul_zero] at hw
    rw [hw,Matrix.zero_mul,zero_smul]
  obtain ⟨c,_,e⟩ := projective_gram he hp hg ht
  exact ⟨c,by rw [e,Matrix.mul_smul,Matrix.smul_mul]⟩

omit [DecidableEq I] [DecidableEq Y] [Fintype Y] in
theorem sum_ray [Nonempty Y] (N : I → Op Y) (hp : ∀ b, (N b).PosSemidef) {u : I}
    (hu : (N u).PosDef) (h : ∀ b, ∃ c : ℂ, N b = c • N u) :
    ∃ c : ℂ, 0 < c ∧ ∑ b, N b = c • N u := by
  choose c hc using h
  have he : ∑ b, N b = (∑ b, c b) • N u := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun b _ => hc b
  refine ⟨_,?_,he⟩
  let y := Classical.arbitrary Y
  have ht : 0 < (∑ b, N b) y y := by
    rw [Matrix.sum_apply]
    exact Finset.sum_pos' (fun b _ => (hp b).diag_nonneg) ⟨u,mem_univ _,hu.diag_pos⟩
  rw [he,Matrix.smul_apply,smul_eq_mul] at ht
  have hy : 0 < N u y y := hu.diag_pos
  simpa only [mul_assoc,mul_inv_cancel₀ hy.ne',mul_one] using mul_pos ht (inv_pos.mpr hy)

end Compare

open Holant.Cook.Directed Holant.Pauli.Assembly Holant.Pauli.Replay

variable [∀ t, Nonempty (B t)] [∀ t, DecidableEq (B t)] [∀ t, DecidableEq (J t)]
  {α C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {P : ∀ t, Placement C D (B t)} {K : ∀ t, Op (B t)}
  {A : Audience α D} {R : ∀ t, Placement α D (B t)} {f}

variable (Hphys : Pauli.Physical S) (hf : Available P S f)
    (h : ∀ t, Licensed A (R t) S (P t) (K t) (E t))
    (hs : ∀ t, SupportOf (reduced f (Change.Bundle.one B t)) (K t))
    (hr : ∀ b, A.single (R t) (powerAt (reduced_psd (project E f b) (Change.Bundle.one B t)) 0))
    (hn : localKet L f a ≠ 0)

include Hphys hf h hs hr hn in
theorem licensed_scale :
    ∃ c : ℂ, 0 < c ∧
      ((L t).V (a t))ᴴ * reduced f (Change.Bundle.one B t) * (L t).V (a t) =
        c • reduced (groupedKet L f a) (Change.Bundle.one (Grouped L a) t) := by
  let V := (L t).V (a t)
  let M := fun b => reduced (project E f b) (Change.Bundle.one B t)
  have hp (b : Config J) : (M b).PosSemidef := reduced_psd _ _
  have he (j : H) := (h j).sectors
  have hg := (projected Hphys he (fun j => (h j).gate) hf).marginal (single P t)
  have hu := licensed_project L a t Hphys hf h hs hr hn
  rw [← (L t).supp] at hu
  let N := fun b => Vᴴ * M b * V
  have e : N a = reduced (groupedKet L f a) (Change.Bundle.one (Grouped L a) t) := by
    have heq : M a = expand V (reduced (groupedKet L f a) (Change.Bundle.one (Grouped L a) t)) :=
      project_reduced E f a (K := Grouped L a) (fun u => (L u).V (a u))
        (fun u => (L u).iso _) (fun u => (L u).supp _) t
    have hi : Vᴴ * V = 1 := (L t).iso _
    unfold N
    rw [heq,expand,← Matrix.mul_assoc,← Matrix.mul_assoc,hi,Matrix.one_mul,
      Matrix.mul_assoc,hi,Matrix.mul_one]
  have hn' : (N a).PosDef := e.symm ▸ licensed_group L a t Hphys hf h hs hr hn
  obtain ⟨c,hc,eq⟩ := sum_ray N (fun b => (hp b).conjTranspose_mul_mul_same V) hn'
    (compressed_ray (family_sectors he) hp (compare_test Hphys hg hg) ((L t).iso _) hu)
  refine ⟨c,hc,?_⟩
  rw [mixture f t he ((L t).iso _) ((L t).supp _) (fun u => by rw [(h u).total]; exact (hs u).fixed),
    ← e]
  exact eq

end Positive
end Holant.Channel.Filtration