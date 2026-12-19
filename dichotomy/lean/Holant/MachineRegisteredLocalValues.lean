import Holant.MachineTerminalJointProduction
import Holant.ScalarRegisteredResidue

/-! The line coefficient of a generated block is the product of its
vertex readings. An invalid common label contributes zero at every
vertex, so it is handled by the same local support conditions. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Quadratic.Mixed.Frame
open WeylNetwork
open scoped Classical
attribute [local instance] portFinite portGroup portDecidable

variable {L K : Type} [Field K] [DecidableEq K] {d b : ℕ} (F : Frame L K d b)

def vertexLine (label : L) (v : Fin F.v) : K :=
  match F.decode label with
  | none => 0
  | some z =>
    (F.C v).readLine (F.ket v) (shift F.p z v) (frequency F.p z v) (F.views v)

theorem line_eq_vertex_product (positive : 0 < F.v) (label : L) :
    F.line label = ∏ v, F.vertexLine label v := by
  unfold Frame.line vertexLine
  cases eq : F.decode label with
  | none =>
    simp only
    exact (Finset.prod_eq_zero (Finset.mem_univ (⟨0,positive⟩ : Fin F.v)) rfl).symm
  | some z =>
    rfl

theorem line_nonzero_vertex (positive : 0 < F.v) (label : L) :
    F.line label ≠ 0 ↔ ∀ v,F.vertexLine label v ≠ 0 := by
  rw [F.line_eq_vertex_product positive,Finset.prod_ne_zero_iff]
  simp

end Holant.Quadratic.Mixed.Frame

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
open ClassicalSum
open scoped Classical

variable {K L Ω : Type} [Field K] [Field L] [DecidableEq L] [Field Ω]
  [Algebra K L] [Algebra K Ω] {p d w b : ℕ} [CharP L p]
  {B : Fibre K} {c : B.Valid d w Ω} {θ : L →ₐ[K] Ω} {hp : d < p} (F : Placed c θ hp)
  {J : Type} (N : F.A.register.Naming J d b)

def vertexLine (label : J) (v : Fin F.A.register.v) : L :=
  (F.A.register.assemble N).vertexLine label v

theorem block_lines_eq_product (positive : 0 < F.A.register.v) (label : J) :
    Block.lines (some (F.block N)) label = ∏ v,F.vertexLine N label v :=
  (F.A.register.assemble N).line_eq_vertex_product positive label

theorem block_lines_nonzero (positive : 0 < F.A.register.v) (label : J) :
    Block.lines (some (F.block N)) label ≠ 0 ↔
      ∀ v,F.vertexLine N label v ≠ 0 := by
  rw [F.block_lines_eq_product N positive,Finset.prod_ne_zero_iff]
  simp

theorem block_lines_residue {σ I O : Type} {T : σ → Type} [∀ t,Fintype (T t)]
    [Fintype I] [CommRing O] {s : I → σ} (C : Family T)
    (φ : O →+* ℂ) (ρ : O →+* L) (positive : 0 < F.A.register.v)
    (row : Tuple T s → J)
    (localResidue : ∀ v,C.residue φ ρ s (fun x => F.vertexLine N (row x) v)) :
    C.residue φ ρ s (fun x => Block.lines (some (F.block N)) (row x)) := by
  have product := C.residue_prod φ ρ (fun v x => F.vertexLine N (row x) v) localResidue
  exact (funext fun x => (F.block_lines_eq_product N positive (row x)).symm) ▸ product

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
