import Holant.SixPad
import Holant.SixTangent
import Holant.SharedApplied

/-! The six-copy test on the full boundary saturates every compressed
one-wire return algebra, including oppositely oriented ports. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Channel Cook.Directed Matrix Interpolation
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {C D X Y : Type} [Fintype C] [DecidableEq C] [Fintype D]
    {A B : Bundle C} {S : Set (Gate A D)}

open Pauli.Assembly

variable [DecidableEq D] [Nonempty D]

theorem Complete.at_port (h : Complete S) (H : Pauli.Physical S)
    {P : Placement C D X} (hb : ∀ c, Fintype.card (P.bundle.port c) ≤ Fintype.card (A.port c))
    {M : Op X} (hm : Has {N | P.Allows S N} M) : P.Allows S M := by
  let L : Op X →ₗ[ℂ] Gate P.bundle D :=
    { toFun := P.encode
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact h.pad H hb (hm.linear L (fun _ g => has g))

theorem Complete.admits (h : Complete S) (H : Pauli.Physical S)
    [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {P : Placement C D X} (hb : ∀ c, Fintype.card (P.bundle.port c) ≤ Fintype.card (A.port c))
    {U : Matrix X Y ℂ} (hu : Uᴴ * U = 1) (hg : P.Allows S (U * Uᴴ)) :
    Admits (returns P S U) := by
  refine ⟨returns.one hg,fun _ g _ k => returns.mul hu g k,fun _ g => returns.closed g,?_⟩
  intro M hm
  let L : Op Y →ₗ[ℂ] Op X :=
    { toFun := Channel.expand U
      map_add' := by intros; simp only [Channel.expand,Matrix.mul_add,Matrix.add_mul]
      map_smul' := by intros; simp only [Channel.expand,Matrix.mul_smul,Matrix.smul_mul,
        RingHom.id_apply] }
  exact h.at_port H hb (hm.linear L (fun _ g => has g))

end Holant.Six
