import Holant.MachineRegisteredMaskPhysicalPoint
import Holant.ResidueTerminalGaugeSpec
import Holant.ResidueTerminalPortRouteFrames

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Oracle.Transfer Descent Many.Restart Pauli Pauli.Sites.Selection Change UniformNormalMenus
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := bookPalette D b M N) (E := bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace VisitBranch
variable [∀ x,Algebra (J x) (Ω x)] [∀ x,IsScalarTower (K x) (J x) (Ω x)]
  (large : ∀ x,(Fintype.card D) ^ 2 < p x) (small : ∀ x,(Fintype.card D) < p x)
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (first : Input heads joint t)

variable {heads joint large t} (visit : PureInput heads joint t)

local notation "request" => visit.val.val.val.val
local notation "root" => (request).origin
local notation "site" => (((S root).formalIncidence (request).start).1)
local notation "W" => (model root).model.scan.Selection

set_option maxHeartbeats 60000 in
abbrev PhysicalGaugeSpec.gauge_at {row : (W).LabelsAt site}
    {labels : (heads.visitPhysicalRows (request) row).val = (request).labels}
    {U Uinv : ∀ k : Axis (D := D) t, Matrix (Letter (D := D) t k) (Letter (D := D) t k) (Ω root)}
    (g : PhysicalGaugeSpec heads joint large t visit row labels U Uinv)
    (small₀ : d < p root) (u : (W).Positions site)
    {k : Axis (D := D) t} (same : physicalAxis heads joint t visit.val u.1 u.2 = k)
    (letter : (W).Row site row u ≃ Letter (D := D) t k)
    (letter_eq : letter = (physicalAxisLetter heads joint t visit.val row labels (large root) u).trans
      (Equiv.cast (congrArg (Letter (D := D) t) same))) :=
  let x := root
  let v := site
  let r := u.1
  let t₀ := u.2
  let rest := Exists.choose_spec g
  let A := rest.choose
  let last := rest.choose_spec
  let B := last.choose
  let data := last.choose_spec
  let e₀ := physicalAxisLetter heads joint t visit.val row labels (large x) u
  heads.gauge_from_physical_uv joint x v row r t₀ (large x) small₀
    (Letter (D := D) t) U Uinv same e₀ letter letter_eq
    (A r t₀) (B r t₀) (data.2.1 r t₀) (data.2.2.1 r t₀)
    (data.2.2.2.2.2.1 r t₀) (data.2.2.2.2.2.2.1 r t₀) (data.2.2.2.2.2.2.2 r t₀)

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
