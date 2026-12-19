import Holant.ClassicalPeriodAverage
import Holant.ClassicalPeriodInverse

/-!
# A simultaneous bounded power in the physical cone

Only the actual single-period display, sector tests and the two
projections of its support are required. An arbitrary extra factor
can be imposed before choosing the common trace multiplier.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition

def length (d : ℕ) := (2 ^ (d*d)).factorial
def exponent (d : ℕ) := (d^4+1).factorial * (2 * length d)

theorem length_pos (d : ℕ) : 0 < length d := Nat.factorial_pos _

theorem large (d : ℕ) : 2 ≤ exponent d := by
  have hh := Nat.le_mul_of_pos_left (2 * length d) (Nat.factorial_pos (d^4+1))
  exact le_trans (Nat.le_mul_of_pos_right 2 (length_pos d)) hh

variable {X α D J : Type} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  [Fintype D] [DecidableEq D] [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  {U : Placement α D X} {P : J → Op X} {r : J → J → Map X X → Prop}
  [Fintype J] [DecidableEq J]

structure Periodic (S : Set (Gate G D)) (U : Placement α D X) (P : J → Op X)
    (r : J → J → Map X X → Prop) (scale : ℕ) where
  reference : J → Map X X
  closed : ∀ x, walk r (length (Fintype.card X)) x x (reference x)
  block : ∀ x, Choice (P x) (reference x)
  k : ℕ
  pos : 0 < k
  bound : k ≤ Fintype.card X ^ Fintype.card X
  z : J → ℂ
  live : ∀ x, z x ≠ 0
  gate : U.Allows S
    (∑ x, z x • ((block x).inverse ^ (exponent (Fintype.card X) * scale * k)))

namespace Periodic

variable {scale : ℕ} (W : Periodic S U P r scale)

abbrev power := exponent (Fintype.card X) * scale * W.k
def direct := ∑ x, W.z x • ((W.block x).inverse ^ W.power)
def opposite := ∑ x, (W.z x)⁻¹ • ((W.block x).forward ^ W.power)

omit [DecidableEq D] [Nonempty D] [DecidableEq J] in
theorem positive (hs : 0 < scale) : 0 < W.power :=
  Nat.mul_pos (Nat.mul_pos (lt_of_lt_of_le (by decide) (large _)) hs) W.pos

omit [DecidableEq D] [Nonempty D] [DecidableEq J] in
theorem inverse (hs : 0 < scale) (h : Sectors P) :
    Pure (∑ x, P x) (∑ x, P x) W.direct W.opposite := by
  apply weighted_inverse h _ W.live
  intro x
  have hu := Choice.pure_power (W.block x).pure (W.positive hs)
  exact ⟨hu.left,hu.right,hu.onQ,hu.onP⟩

end Periodic

namespace Rows

variable [Nonempty X] (L : Rows S U P r) (H : Physical S) (h : Sectors P)
  (hf : ∀ x, ∃ y A, r x y A) (hb : ∀ y, ∃ x A, r x y A)

include L H h hf hb

omit [Nonempty X] in
theorem duplicate :
    (L.cut H h hf hb).R (length (Fintype.card X) + length (Fintype.card X)) =
      (L.cut H h hf hb).R (length (Fintype.card X)) :=
  (L.cut H h hf hb).powers.duplicate
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul h.bound h.bound))

theorem periodic {scale : ℕ} (hs : 0 < scale) : Nonempty (Periodic S U P r scale) := by
  let d := Fintype.card X
  let q := length d
  have hq := length_pos d
  have he := (L.cut H h hf hb).powers.equivalent hq (L.duplicate H h hf hb)
  have hv (x : J) : ∃ A, walk r q x x A := he.refl x
  choose M hm using hv
  obtain ⟨K⟩ := L.paths H h hq
  have hc (x : J) : Nonempty (Choice (P x) (M x)) := by
    obtain ⟨_,_,ht⟩ := K.transfer (hm x)
    exact Choice.exists_of_step ht
  let c := fun x => Classical.choice (hc x)
  have h₂ := (large d).trans (Nat.le_mul_of_pos_right (exponent d) hs)
  have hd : (d^4+1).factorial ∣ exponent d * scale :=
    dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨k,hk,hb,z,hz,hg⟩ := K.gate H h hm c (Nat.succ_pos _) (Nat.le_succ _) h₂ hd
  exact ⟨⟨M,hm,c,k,hk,hb.trans (Nat.pow_le_pow_right Fintype.card_pos h.bound),z,hz,hg⟩⟩

end Rows

end Route

end Holant.Pauli

