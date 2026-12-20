import Holant.ResidueBookedHitCenters
import Holant.ResidueRegisteredReachability
import Holant.ChannelFlagEmpiricalPeriod

/-! The physical registration closure supplies the actual direct codes for
the final set of reached points on every wire. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1150000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical ComplexOrder MatrixOrder
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := L) (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D


open Data.TerminalLineAlphabet

open Pauli.UniformCenter

variable (x : X)

local notation "Z" => (model x).model
local notation "W" => (model x).model.scan.Selection
local notation "f" => ((model x).model.scan.r.updated (model x).model.scan.adjusted (model x).model.phase)

omit [(x : X) → Fintype (J x)] in
theorem directCodes_physical : heads.DirectCodes x :=
  heads.directCodes_of_realized x
    ((W).realize_hit f (Z).restart.valid ((Z).scan.flat (Z).phase) ((Z).scan.phased_supports (Z).phase))

end Holant.Oracle.Modular.TerminalProjectors
