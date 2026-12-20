import Holant.MachineFibreSeedWord

/-! The ordinal of the marked incidence is constant across a source branch. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Physical Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc
local notation "src" => (fun q : heads.LiveVisit => code q.val)
local notation "node" => (fun q : heads.LiveVisit => ((S q.val.origin).formalIncidence q.val.start).1)
local notation "ports" => (fun q : heads.LiveVisit => (S q.val.origin).pos (node q))
local notation "length" => (fun q : heads.LiveVisit => (ports q).entries.length)
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
  heads.P heads.guardedSlot)

namespace SeedBranch
open VisitBranch (Axis Letter Config slotShape)

variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ))
local notation "Y" => (Input heads joint t)
local notation "q" => (fun y : Y => y.val.val.val)
local notation "pb" => (fun y : Y => (S (q y).origin).pos (((S (q y).origin).formalIncidence (q y).start).1))

def sourceAxis (y : Y) : Axis (D := D) t :=
  (portIndex heads joint t y (heads.seedSourcePort y.val),
    (S (q y).origin).formalSlot (q y).start)

omit [(x : X) → Fintype (J x)] in
theorem sourceAxis_constant (y z : Y) : sourceAxis heads joint t y = sourceAxis heads joint t z := by
  apply Prod.ext <;> apply Fin.ext
  · have hy := congrArg (fun s => s.2.1) y.property
    have hz := congrArg (fun s => s.2.1) z.property
    simpa [seedFullShape,seedEndpointShape,sourceAxis,portIndex_val] using hy.trans hz.symm
  · have hy := congrArg (fun s => s.2.2.2.1) y.property
    have hz := congrArg (fun s => s.2.2.2.1) z.property
    simpa [seedFullShape,seedEndpointShape,sourceAxis] using hy.trans hz.symm

end SeedBranch
end Holant.Oracle.Modular.TerminalProjectors
