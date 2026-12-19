import Holant.ClassicalPhysicalSpread

/-!
# Local replay of projected arrays

Each step uses only the normalized local ket, previously obtained
single projectors and double exchanges, copied identity wires
and contractions. No information at other vertices enters.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Replay.System

open Change Conditional Assembly

variable {C D X Y I : Type} [Fintype I] [DecidableEq I] {B : I → Type}
  {P : ∀ i, Placement C D (B i)}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, DecidableEq (B i)]
  (T : Replay.System C D)

omit [∀ i, Fintype (B i)] in
theorem singleton (U : ∀ i, Op (B i)) (i : I)
    (h : T.Has (P i) (U i)) : T.Has (arena P) (kron (select U {i})) := by
  let A := Change.Bundle.one B i
  let B' := Change.Bundle.view B ({i}ᶜ)
  let t := A.split B' rfl
  have he : kron (select U {i}) = (U i ⊗ₖ (1 : Op (Slice B ({i}ᶜ)))).submatrix t t := by
    ext x y
    rw [select_one]
    change _ = U i (x i) (y i) * (1 : Op (Slice B ({i}ᶜ))) (B'.read x) (B'.read y)
    rw [Matrix.one_apply]
    split <;> simp
  rw [he]
  exact T.move ((single P i).split_order (view P _)) (T.pair h (T.one _))

theorem product (U : ∀ i, Op (B i)) (h : ∀ i, T.Has (P i) (U i)) :
    T.Has (arena P) (kron U) := by
  have ha (s : Finset I) : T.Has (arena P) (kron (select U s)) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : select U ∅ = fun i => 1 := by funext i; simp [select]
      rw [he,kron_one]
      exact T.one _
    | @insert i s hi ih =>
      rw [adjoin U hi]
      exact T.mul (T.singleton U i (h i)) ih
  have hu : select U Finset.univ = U := by funext i; simp [select]
  exact hu ▸ ha Finset.univ

omit [∀ i, Nonempty (B i)] [∀ i, DecidableEq (B i)] in
theorem projection {f : Config B → ℂ} (M : Op (Config B)) (hm : Mᴴ = M)
    (h : T.Has (arena P) M) (hf : T.Has (arena P) (vecMulVec f (star f))) :
    T.Has (arena P) (vecMulVec (M *ᵥ f) (star (M *ᵥ f))) := by
  have he := T.mul (T.mul h hf) h
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul] at he
  rw [Matrix.star_mulVec,hm]
  exact he

omit [∀ i, DecidableEq (B i)] in
theorem reduce {s : Finset I} [Fintype X] {R : Change.Bundle B s X} {Q : Placement C D X}
    {f : Config B → ℂ} (hf : T.Has (arena P) (vecMulVec f (star f)))
    (L : Layout P R Q) : T.Has Q (reduced f R) := by
  let N := Change.Bundle.view B sᶜ
  let e := R.split N rfl
  have he : Channel.left ((vecMulVec f (star f)).submatrix e.symm e.symm) = reduced f R := by
    ext x y
    rw [reduced_entry _ R N rfl]
    rfl
  rw [← he]
  exact T.left (T.move (L.split_order (view P _)).inverse hf)

end Replay.System

end Holant.Pauli

