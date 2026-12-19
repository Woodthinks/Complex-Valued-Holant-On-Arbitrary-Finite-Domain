import Holant.ChannelFlagScanRetain

/-!
# One finite exclusion set for a retained cut

All scalar data are inferred from the branch marginals and the
dimension bound. In particular the normalization chosen by the cut
is forced by its trace and is not a new arbitrary field element.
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

def normalizers (n : ℕ) (L : Set ℂ) := multipliers n (mixtures n L)

def fields (n : ℕ) (L : Set ℂ) :=
  Set.image2 (· * ·) (normalizers n L) (insert 0 (mixtures n L ∪ L))

def tests (n : ℕ) (L : Set ℂ) := normalizers n L ∪ grow n (fields n L)

theorem tests_finite (h : L.Finite) (n : ℕ) : (tests n L).Finite := by
  have h₁ : (normalizers n L).Finite := multipliers_finite (mixtures_finite h n) n
  have h₂ : (fields n L).Finite := Set.Finite.image2 _ h₁ (((mixtures_finite h n).union h).insert 0)
  exact h₁.union (grow_finite h₂ n)

structure Family (n : ℕ) (L : Set ℂ) (E : I → Channel.Op B)
    (R : I → Channel.Op (X × Y)) : Prop where
  live : Sectors E
  pos : ∀ i, (R i).PosSemidef
  first : ∀ i, In L (Channel.left (R i))
  last : ∀ i, In L (Channel.right (R i))
  shared : ∃ (F : Frame X X) (w : I → X → ℂ), ∀ i, Channel.left (R i) = F.diagonal (w i)
  width : Fintype.card X ≤ n
  register : Fintype.card B ≤ n
  other : Fintype.card (B × Y) ≤ n

variable {M : Blocks X (B × Y)}

omit [DecidableEq I] in
theorem Family.bounded (h : Family n L E R) (hc : M.rho = c • retain E R) :
    c ∈ normalizers n L ∧ In (fields n L) (Channel.left M.rho) ∧
      In (fields n L) (Channel.right M.rho) := by
  have hh := positive_retain h.live h.pos
  have hl := retained_left h.live h.register h.first h.shared
  have hr : In L (Channel.right (retain E R)) := by
    rw [retained_right]
    exact control_spectrum h.live (fun i => right_pos (h.pos i)) h.last
  have hn : c ∈ normalizers n L := by
    apply normalized (left_pos hh) hl h.width
    rw [← left_smul,← hc,left_trace,M.rho_trace]
  rw [hc,left_smul,right_smul]
  exact ⟨hn,(hl.mono Set.subset_union_left).scaled (left_pos hh) hn,
    (hr.mono Set.subset_union_right).scaled (right_pos hh) hn⟩

omit [DecidableEq I] in
theorem Family.cut {G : ℂ → Prop} (h : Family n L E R) (hg : Good G (tests n L))
    (hn : c ≠ 0) (hc : M.rho = c • retain E R) :
    G c ∧ Replay.cut G M := by
  obtain ⟨hs,hl,hr⟩ := h.bounded hc
  exact ⟨hg _ (Or.inl hs) hn,matched_cut (fun _ a => hg _ (Or.inr a)) h.width h.other hl hr⟩

end Spectra
end Holant.Channel.Filtration