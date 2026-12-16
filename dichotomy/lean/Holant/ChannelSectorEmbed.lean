import Holant.ChannelSynchronized
import Holant.CookEmbed

/-!
# Transporting both controlled gates through a physical wire

All sector coordinates use the same injection and retraction. Hence one
solver on the ambient bundle suffices for both the synchronized identity
and the synchronized transfer.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Register

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

variable {I : Type} [Fintype I] [DecidableEq I]

variable {ι : Type} {β : ι → Type}
variable {a : Mixing.Tag β X} {b : Mixing.Tag β Y}
variable {Γ : Mixing.TypedReturns β}


open Cook

variable [Fintype X] [DecidableEq X] {F : I → Op X} {U : Op (X × X)}
variable {B : I → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
variable {A : ∀ i, Matrix X (B i) ℂ} {V : ∀ i, Op (B i × B i)}

variable (h : Synchronized F A V U)

omit [DecidableEq I] in
theorem Synchronized.nonempty (h : Synchronized F A V U) (i : I) : Nonempty (B i) := by
  by_contra! he
  apply h.sectors.nz i
  rw [← h.image i]
  ext x y
  simp [Matrix.mul_apply]

omit [DecidableEq I] in
theorem Synchronized.embedded (h : Synchronized F A V U) (k : Bool) :
    (if k then U else control F F) =
      ∑ i, TwoWire.embed (A i) (A i)ᴴ (TwoWire.withId (V i) k) := by
  have he (W : ∀ i, Op (B i × B i)) :
      simultaneous A W = ∑ i, TwoWire.embed (A i) (A i)ᴴ (W i) := by
    simp only [simultaneous,expand,Matrix.conjTranspose_kronecker,TwoWire.embed]
  cases k
  · exact h.identity.symm.trans (he (fun _ => 1))
  · exact h.decomposition.trans (he V)

variable [Fintype Y] (E : Matrix Y X ℂ) (D : Matrix X Y ℂ)

omit [DecidableEq I] [Fintype Y] in
theorem Synchronized.ambient (h : Synchronized F A V U) (k : Bool) :
    TwoWire.embed E D (if k then U else control F F) =
      ∑ i, TwoWire.embed (E * A i) ((A i)ᴴ * D) (TwoWire.withId (V i) k) := by
  rw [h.embedded k]
  simp only [TwoWire.embed,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_kronecker_mul,
    Matrix.mul_assoc]

include h

omit [DecidableEq I] in
theorem Synchronized.ambient_iso (he : D * E = 1) (i : I) :
    (A i)ᴴ * D * (E * A i) = 1 := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc D,he,Matrix.one_mul,h.isometry]

omit [DecidableEq I] in
theorem Synchronized.ambient_orth (he : D * E = 1) (i j : I) (hne : i ≠ j) :
    (A i)ᴴ * D * (E * A j) = 0 := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc D,he,Matrix.one_mul,h.disjoint hne]

end Holant.Channel.Register