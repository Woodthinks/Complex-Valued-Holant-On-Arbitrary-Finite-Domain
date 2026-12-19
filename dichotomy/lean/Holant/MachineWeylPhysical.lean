import Holant.ClassicalWeyl
import Holant.ClassicalExtraction
import Holant.MachineWeylBasis
import Holant.MachineWeylProgram
import Holant.MachineWeylSound

/-!
# Physical Pauli systems satisfy the chart equations

The character coordinates built from complementary isotropic planes
supply a geometric witness in every physical frame. In the other
direction, a matrix fixed by a line projector is a scalar multiple of
the corresponding physical operator.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Projective
open Channel Matrix Quadratic Oracle.Chart

variable {X I : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype I] [AddCommGroup I] (T : Projective X I)

theorem fixes (g : I) :
    T.lineProjector g *ᵥ Oracle.Chart.Weyl.flat (T.U g) =
      Oracle.Chart.Weyl.flat (T.U g) := by
  apply Channel.pack.symm.injective
  change Channel.action _ (T.U g) = T.U g
  rw [lineProjector,action_smul,action_outer,T.unit,Matrix.trace_one,smul_smul,
    inv_mul_cancel₀ (Splitting.card_ne (X := X)),one_smul]

omit [Nonempty X] in
theorem supports {x y : X → ℂ} (h : ∀ i, Follows x y (T.U i)) :
    Oracle.Chart.Weyl.Sound T.lineProjector x y := by
  intro i M hm
  have e : Channel.action (T.lineProjector i) M = M :=
    congrArg Channel.pack.symm hm
  rw [lineProjector,action_smul,action_outer] at e
  rw [← e]
  exact ((h i).scaled _).scaled _

namespace Weyl
variable {T} {M : Planes T.chars} (W : T.Weyl M)
  [Fintype M.T] [DecidableEq M.T]

theorem transported (a : M.T) (b : M.L) :
    W.mat * M.chars.action a b * W.matᴴ = W.line a b := by
  have k : W.matᴴ * W.line a b * W.mat = M.chars.action a b := by
    ext z x
    exact W.entries a b z x
  rw [← k,← Matrix.mul_assoc,← Matrix.mul_assoc,W.rows,Matrix.one_mul,
    Matrix.mul_assoc,W.rows,Matrix.mul_one]

theorem fitted : Oracle.Chart.Weyl.Coordinates T.lineProjector W.mat W.matᴴ M.chars := by
  refine ⟨W.rows,W.columns,fun a b => ?_⟩
  obtain ⟨c,_,eq⟩ := W.representative a b
  exact ⟨a.val + b.val,Oracle.Chart.Weyl.flat_scale _ _ c _ (T.fixes _) ((W.transported a b).trans eq)⟩

theorem gauge {U V : Op X} (uv : U * V = 1) (vu : V * U = 1) :
    Oracle.Chart.Weyl.Coordinates
      (fun i => Stack.action U V * T.lineProjector i * Stack.action V U)
      (U * W.mat) (W.matᴴ * V) M.chars := W.fitted.move uv vu

end Weyl
end Holant.Pauli.Projective
