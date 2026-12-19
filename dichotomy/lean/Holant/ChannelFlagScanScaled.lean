import Holant.ChannelFlagScanGrow
import Holant.ClassicalFinest

/-!
# Spectral alphabets under scalar changes and trace normalization
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Spectra

open Matrix Finset Holant.Pauli
open scoped Classical ComplexOrder MatrixOrder Kronecker

variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [DecidableEq X] [DecidableEq Y] [DecidableEq I] [DecidableEq J]
    {L H : Set ℂ} {n : ℕ}

open Conditional Center
variable {B : Type} [Fintype B] [DecidableEq B] {E : I → Channel.Op B}
    {R : I → Channel.Op (X × Y)} {c : ℂ}

theorem HasFrame {A : Channel.Op X} (ha : A.PosSemidef) :
    ∃ (F : Frame X X) (w : X → ℂ), A = F.diagonal w := by
  let U := ha.isHermitian.eigenvectorUnitary
  let p := fun i => (ha.isHermitian.eigenvalues i : ℂ)
  exact ⟨Frame.columns U,p,ha.isHermitian.spectral_theorem.trans
    (Frame.columns_diagonal U p).symm⟩

theorem entries (F : Frame X I) {w : I → ℂ} (h : In L (F.diagonal w)) :
    ∀ i, w i ∈ insert 0 L := by
  intro i
  by_cases e : w i = 0
  · exact Or.inl e
  exact Or.inr (h _ (ReplayOp.frame_spectrum F _ i) e)

theorem In.scaled {A : Channel.Op X} (ha : A.PosSemidef)
    (hs : In L A) (hc : c ∈ H) : In (Set.image2 (· * ·) H (insert 0 L)) (c • A) := by
  obtain ⟨F,w,rfl⟩ := HasFrame ha
  have e : c • F.diagonal w = F.diagonal (fun i => c * w i) := by
    simp only [Frame.diagonal,smul_sum,smul_smul]
  rw [e]
  exact in_frame _ _ fun i => Set.mem_image2_of_mem hc (entries F hs i)

theorem In.trace_mem {A : Channel.Op X} (ha : A.PosSemidef)
    (hs : In L A) (hx : Fintype.card X ≤ n) : trace A ∈ sums n (insert 0 L) := by
  obtain ⟨F,w,rfl⟩ := HasFrame ha
  rw [Frame.diagonal_trace]
  exact sum_mem (entries F hs) hx

def multipliers (n : ℕ) (L : Set ℂ) := (fun z => z⁻¹) '' (sums n (insert 0 L))

theorem multipliers_finite (h : L.Finite) (n : ℕ) : (multipliers n L).Finite :=
  (sums_finite (h.insert 0) n).image _

theorem normalized {A : Channel.Op X} (ha : A.PosSemidef) (hs : In L A)
    (hx : Fintype.card X ≤ n) (hc : trace (c • A) = 1) : c ∈ multipliers n L := by
  rw [Matrix.trace_smul,smul_eq_mul] at hc
  exact ⟨_,hs.trace_mem ha hx,(eq_inv_of_mul_eq_one_left hc).symm⟩

def ranks (n : ℕ) := (fun k : ℕ => (k : ℂ)) '' Set.Iic n

theorem ranks_finite (n : ℕ) : (ranks n).Finite := (Set.finite_Iic n).image _

omit [Fintype I] [DecidableEq I] in
theorem trace_rank (he : Sectors E) (hb : Fintype.card B ≤ n) (i : I) :
    trace (E i) ∈ ranks n := by
  have hh : Corners.Projection ⊤ (E i) := ⟨trivial,he.adj i,he.idem i⟩
  exact ⟨(E i).rank,(Matrix.rank_le_card_width _).trans hb,hh.trace_eq_rank.symm⟩

def mixtures (n : ℕ) (L : Set ℂ) :=
  sums n (Set.image2 (· * ·) (ranks n) (insert 0 L))

theorem mixtures_finite (h : L.Finite) (n : ℕ) : (mixtures n L).Finite :=
  sums_finite (Set.Finite.image2 _ (ranks_finite n) (h.insert 0)) n

end Spectra
end Holant.Channel.Filtration