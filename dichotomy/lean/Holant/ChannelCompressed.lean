import Holant.ChannelSlotOrder
import Holant.ChannelSectorEmbed
import Holant.RankRule

/-!
# From a physical joint marginal to a selected obstruction

Three tags suffice: output, reversed output and input. The latter two
carry conjugate inclusions. Thus the typed argument produces its final
control and transfer on two copies of the original output support.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Register

open Matrix Interpolation Cook.Directed Mixing
open scoped Kronecker

variable {C D X Y Z U : Type} {A : Bundle C}

open Rank
open scoped ComplexOrder MatrixOrder

variable {L K : Type} {P : Placement C D X} {Q : Placement C D Y}
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
variable [Fintype Z] [DecidableEq Z] [Fintype L] [DecidableEq L]
variable {i : Matrix X Z ℂ} {j : Matrix Y L ℂ}

inductive Leg | output | reversed | input

abbrev space (Z L : Type) : Leg → Type
  | .output => Z
  | .reversed => Z
  | .input => L

def slots (P : Placement C D X) (Q : Placement C D Y)
    (i : Matrix X Z ℂ) (j : Matrix Y L ℂ) : ∀ a, Slot C D (space Z L a)
  | .output => ⟨X,P,inferInstance,inferInstance,inferInstance,i⟩
  | .reversed => ⟨X,P.dual,inferInstance,inferInstance,inferInstance,(iᴴ)ᵀ⟩
  | .input => ⟨Y,Q,inferInstance,inferInstance,inferInstance,(jᴴ)ᵀ⟩

variable [Fintype C] [DecidableEq C] [Fintype D] {S : Set (Gate A D)}
variable [Fintype K] {V : K → Matrix X Y ℂ} {W : K → Matrix Z L ℂ}

omit [DecidableEq X] in
theorem conjugate_slot (hi : iᴴ * i = 1) (hp : P.Allows S (i * iᴴ)ᵀ) :
    (⟨X,P,inferInstance,inferInstance,inferInstance,(iᴴ)ᵀ⟩ : Slot C D Z).Valid S := by
  have he : ((iᴴ)ᵀ)ᴴ = iᵀ := by ext; simp
  change ((iᴴ)ᵀ)ᴴ * (iᴴ)ᵀ = 1 ∧ P.Allows S ((iᴴ)ᵀ * ((iᴴ)ᵀ)ᴴ)
  rw [he,← Matrix.transpose_mul,← Matrix.transpose_mul,hi,Matrix.transpose_one]
  exact ⟨rfl,hp⟩

theorem slots_valid (c : Compression V W i j) (hv : (P.pair Q).Allows S (choi V)) :
    ∀ a, (slots P Q i j a).Valid S
  | .output => ⟨c.first,c.first_allows hv⟩
  | .reversed => conjugate_slot (Z := Z) c.first (allows_dual (c.first_allows hv))
  | .input => conjugate_slot (Z := L) c.second (c.second_allows hv)

abbrev output (Z L : Type) : Tag (space Z L) Z := Tag.atom (B := space Z L) Leg.output
abbrev reversed (Z L : Type) : Tag (space Z L) Z := Tag.atom (B := space Z L) Leg.reversed
abbrev input (Z L : Type) : Tag (space Z L) L := Tag.atom (B := space Z L) Leg.input

def activeReturns (c : Compression V W i j) (ha : ∀ T ∈ S, OpenCone S A Tᴴ)
    (hv : (P.pair Q).Allows S (choi V)) :=
  Slot.returns (slots P Q i j) (slots_valid c hv) ha

theorem activeLoop (c : Compression V W i j) (ha : ∀ T ∈ S, OpenCone S A Tᴴ)
    (hv : (P.pair Q).Allows S (choi V)) :
    Loop (activeReturns c ha hv) (output Z L) (reversed Z L) W := by
  refine loop_of_choi (b := input Z L) c.active (Slot.returns_closed _ _ _) ?_ ?_ ?_
  · intro M hm
    change (P.pair P.dual).Allows S (expand (paired i i) M) at hm
    change (P.pair P).Allows S (expand (i ⊗ₖ i) (shuffle M))
    rw [← shuffle_expand]
    exact hm.turn
  · intro M hm
    change (P.pair P).Allows S (expand (i ⊗ₖ i) M) at hm
    change (P.pair P.dual).Allows S (expand (i ⊗ₖ (iᴴ)ᵀ) (reverseLast M))
    rw [← reverse_expand]
    exact hm.reverse
  · change (P.pair Q).Allows S (expand (i ⊗ₖ (jᴴ)ᵀ) (choi W))
    rw [expand_choi,c.restore]
    exact hv

variable {R : Submonoid (Op (Z × Z))}

theorem compressed_obstruction (c : Compression V W i j) (ha : ∀ T ∈ S, OpenCone S A Tᴴ)
    (hv : (P.pair Q).Allows S (choi V)) (hf : ¬ IsProjection W)
    (hs : Common (Carr R))
    (he : ∀ M, (P.pair P).Allows S (Cook.TwoWire.embed i iᴴ M) ↔ Seen R M) :
    ∃ (I : Type) (_ : Fintype I) (F : I → Op Z),
      Resolution F ∧ (BlockGraph R F ∨ Obstruction R F) := by
  have hd : Displays R (activeReturns c ha hv) ((output Z L).pair (output Z L)) := by
    intro M
    change (P.pair P).Allows S (expand (i ⊗ₖ i) M) ↔ Seen R M
    rw [expand,Matrix.conjTranspose_kronecker]
    exact he M
  obtain ⟨k,_,hk⟩ := hs
  obtain ⟨J,⟨T⟩⟩ := chart_exists c.active
  exact ⟨J.Index,inferInstance,T.central,central_resolution T,
    (activeLoop c ha hv).endpoint T k (Rank.over hk) hd hf⟩

end Holant.Channel.Register
