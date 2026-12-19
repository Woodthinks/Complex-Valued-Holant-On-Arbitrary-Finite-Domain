import Holant.MachineStackPush
import Holant.ClassicalExtraction

/-!
# Pauli line controls on the computed register

The second push is taken through the stacked trace projector. Its
matrix units are precisely those of the matched register after the
induced change of frame. The block projections therefore give the
same lines used in the physical Pauli test.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Transport

open Matrix Channel Oracle.Chart Cook.Directed
open scoped Kronecker ComplexOrder MatrixOrder

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

theorem direct (N : Blocks X Y) (hn : (left N.rho).PosDef) (D : Op X) :
    D ∈ space N ↔ Pushed N.rho D := by
  rw [equivalent N,total,MatchedSpace.block_sum N hn,Matrix.mul_one,and_iff_right rfl]
  constructor
  · rintro ⟨E,hE⟩
    exact ⟨Eᵀ,hE⟩
  · rintro ⟨E,hE⟩
    exact ⟨Eᵀ,by rwa [Push,Matrix.transpose_transpose]⟩

variable {N : Blocks (X × X) (Y × Y)} {U V : Op X} {S T : Op Y}
  {W : Op ((X × X) × (Y × Y))}

theorem on_stack (hn : (left N.rho).PosDef)
    (uv : U * V = 1) (vu : V * U = 1) (st : S * T = 1) (ts : T * S = 1)
    (along : ∀ D, Stack.vector D ∈ LinearMap.range N.rho.mulVecLin ↔
      Stack.vector ((U ⊗ₖ S) * D * (V ⊗ₖ T)) ∈ LinearMap.range W.mulVecLin)
    (D : Op (X × X)) :
    D ∈ Space (Pieces.entries
      (Pieces.relocate N.shared (Stack.action U V) (Stack.action V U))) ↔ Pushed W D := by
  have ij := Stack.inv uv
  have ji := Stack.inv vu
  rw [Pieces.move_space ij ji]
  let E := Stack.action V U * D * Stack.action U V
  change E ∈ space N ↔ _
  have z : Stack.action U V * E * Stack.action V U = D := by
    dsimp only [E]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,
      ij,Matrix.one_mul,Matrix.mul_assoc,ij,Matrix.mul_one]
  rw [direct _ hn,← Stack.related uv vu st ts along,z]

open MatchedSpace
variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] {A : Bundle C} {S₀ : Set (Gate A D)}
  {P : Placement C D X} {Q : Placement C D Y}

theorem registered [Nonempty X] [Nonempty Y]
    (H : Physical S₀) (hl : (left N.rho).PosDef)
    (hg : ((Physical.matrices P).pair (Physical.matrices P)).Allows S₀
      (Register.control (block N) (block N)))
    (he : Contains N.rho (flatten (1 : Op X)) (flatten (1 : Op Y)))
    (hu : UniqueLeft N.rho (flatten (1 : Op X)) (flatten (1 : Op Y))) :
    ∃ (_ : AddCommGroup (Fin N.n)) (B : Projective X (Fin N.n)),
      block N = B.lineProjector ∧
      ((Physical.matrices P).pair (Physical.matrices P)).Allows S₀
        (Register.control B.lineProjector B.lineProjector) := by
  have hx : flatten (1 : Op X) ≠ 0 := flatten.map_ne_zero_iff.mpr one_ne_zero
  have hy : flatten (1 : Op Y) ≠ 0 := flatten.map_ne_zero_iff.mpr one_ne_zero
  obtain ⟨i,s,c,hi,hc⟩ := singleton_block N he hu hx hy
  let _ : Zero (Fin N.n) := ⟨i⟩
  have href (M : Op X) : matrixProject (block N 0) M =
      (trace M / (Fintype.card X : ℂ)) • (1 : Op X) := by
    change matrixProject (block N i) M = _
    rw [hi]
    exact projected_identity N.L s hc M
  let L := MatchedSpace.split N hl href
  obtain ⟨G,B,hB⟩ := H.basis P (block N) (Reader.ofBlocks N hl)
    (Reader.ofBlocksResolved N hl) L (fun _ => rfl) hg
  have z : block N = B.lineProjector := funext hB
  exact ⟨G,B,z,by rwa [z] at hg⟩

end Holant.Pauli.Transport
