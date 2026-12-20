import Holant.ResidueTerminalPortSlotInjective
import Holant.ResidueTerminalVisitPhysicalTarget
import Holant.ResidueTerminalVisitPhysicalPorts

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Tour Oracle.Book
  Descent Many.Restart Pauli Pauli.Sites.Selection Change
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

omit [(x : X) → Fintype (J x)] in
theorem physical_incidence_injective (heads : TerminalProjectors (l := l) model scan θ) (x : X) (v : Fin (G x).vertices) {A : Type}
    (g : Holant.Oracle.Modular.ports (G x) v → A) (inj : Function.Injective g) :
    Function.Injective (fun r : (model x).model.scan.Selection.Positions v =>
      (g r.1,slotNumber (model := model) (localHead (T := T) (ρ := ρ) (e := e)
        (i₀ := i₀) (z := z) (G := G) x v r.1)
        (((model x).model.placement.viewed.rename ⟨v,r.1⟩).axis r.2))) := by
  rintro ⟨i,r⟩ ⟨j,s⟩ h
  have ij : i = j := inj (congrArg Prod.fst h)
  subst j
  exact congrArg (Sigma.mk i) (heads.physicalSlotName_injective x v i (congrArg Prod.snd h))

namespace VisitBranch
variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (q : Input heads joint t)
local notation "request" => q.val.val.val
local notation "root" => (request).origin
local notation "v" => (((S root).formalIncidence (request).start).1)
local notation "W" => (model root).model.scan.Selection
local notation "B" => (model root).model.placement.viewed

set_option maxHeartbeats 650000 in
omit [(x : X) → Fintype (J x)] in
/-- The map from real physical slots to branch axes is injective,
including when two ports belong to the same physical loop. -/
theorem physicalAxis_injective : Function.Injective (fun r : (W).Positions v =>
    physicalAxis heads joint t q r.1 r.2) := by
  apply heads.physical_incidence_injective root v (portIndex heads joint t q)
  intro a b eq
  apply (portEquiv heads joint t q).injective
  exact (portEquiv_apply heads joint t q a).trans (eq.trans (portEquiv_apply heads joint t q b).symm)

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
