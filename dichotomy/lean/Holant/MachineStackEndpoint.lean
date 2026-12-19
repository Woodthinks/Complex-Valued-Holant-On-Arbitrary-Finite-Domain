import Holant.MachineStackWindow

/-!
# Recovery of Pauli lines in an arbitrary physical frame

The only objects on which the algorithm operates are the transformed
ket, the solution space of the first push and its stacked trace
projector. The certificate identifies the resulting matrix-unit
systems and every final block idempotent, including its exact gauge.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Transport
open Matrix Channel Oracle.Chart Cook.Directed MatchedSpace
open scoped Kronecker ComplexOrder MatrixOrder

variable {X Y Z T : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq T]
  {R : Op ((X × Y) × Z)} {F : Matrix ((X × Y) × Z) T ℂ}
  {U V : Op X} {S L : Op Y} {W W' : Op Z} {A A' : Op T}
  {c : ℂ} {B : Blocks (X × Y) Z} {N : Blocks (X × X) (Y × Y)}

theorem first_test (hc : c ≠ 0) (h : B.rho = c • R) (hl : (left B.rho).PosDef)
    (hr : R = F * Fᴴ)
    (uv : U * V = 1) (vu : V * U = 1) (sl : S * L = 1) (ls : L * S = 1)
    (ww : W * W' = 1) (ww' : W' * W = 1) (aa : A * A' = 1) (D : Op (X × Y)) :
    D ∈ Space (Pieces.entries (Pieces.relocate B.shared (U ⊗ₖ S) (V ⊗ₖ L))) ↔
      Pushed (((U ⊗ₖ S) ⊗ₖ W) * F * A) D := by
  have i : (U ⊗ₖ S) * (V ⊗ₖ L) = 1 := by
    rw [← Matrix.mul_kronecker_mul,uv,sl,Matrix.one_kronecker_one]
  have j : (V ⊗ₖ L) * (U ⊗ₖ S) = 1 := by
    rw [← Matrix.mul_kronecker_mul,vu,ls,Matrix.one_kronecker_one]
  rw [Pieces.move_space i j]
  let E := (V ⊗ₖ L) * D * (U ⊗ₖ S)
  change E ∈ space B ↔ _
  have z : (U ⊗ₖ S) * E * (V ⊗ₖ L) = D := by
    dsimp only [E]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,i,Matrix.one_mul,Matrix.mul_assoc,i,Matrix.mul_one]
  rw [ket_space hc h hl hr,← Pushed.equivalent i j ww ww' aa,z]

theorem next_test (hc : c ≠ 0) (h : B.rho = c • R) (hl : (left B.rho).PosDef)
    (hr : R = F * Fᴴ) (hn : (left N.rho).PosDef)
    {D : Op X} {E : Op Y} (hd : D.PosDef) (he : E.PosDef)
    (hp : left R = D ⊗ₖ E)
    (flat : D = (Fintype.card X : ℂ)⁻¹ • (1 : Op X))
    (hj : Change.Communicates R (root D) (root E) N.rho)
    (uv : U * V = 1) (vu : V * U = 1) (sl : S * L = 1) (ls : L * S = 1)
    (ww : W * W' = 1) (ww' : W' * W = 1) (aa : A * A' = 1)
    {Q : Op ((X × Y) × (X × Y))}
    (hq : Projection (fun M => Pushed (((U ⊗ₖ S) ⊗ₖ W) * F * A) M) Q)
    (M : Op (X × X)) :
    M ∈ Space (Pieces.entries
      (Pieces.relocate N.shared (Stack.action U V) (Stack.action V U))) ↔
      Pushed (Stack.stack Q) M := by
  have hp' : left R = (root D * root D) ⊗ₖ (root E * root E) := by
    rw [root_sq hd.posSemidef,root_sq he.posSemidef,hp]
  obtain ⟨a,ha⟩ := root_scalar hd flat
  have dh := Matrix.nonsing_inv_mul _ (root_det hd)
  have eh := Matrix.nonsing_inv_mul _ (root_det he)
  have align := stacked hc h hl hr hp' dh eh hj uv vu sl ls ww ww' aa hq
  have i : U * root D * ((root D)⁻¹ * V) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (root D),
      Matrix.mul_nonsing_inv _ (root_det hd),Matrix.one_mul,uv]
  have j : (root D)⁻¹ * V * (U * root D) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc V,vu,Matrix.one_mul,dh]
  have p : S * root E * ((root E)⁻¹ * L) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (root E),
      Matrix.mul_nonsing_inv _ (root_det he),Matrix.one_mul,sl]
  have q : (root E)⁻¹ * L * (S * root E) = 1 := by
    rw [Matrix.mul_assoc,← Matrix.mul_assoc L,ls,Matrix.one_mul,eh]
  have key := on_stack hn i j p q align M
  rwa [scalar_left dh ha,scalar_right dh ha] at key

end Holant.Pauli.Transport
