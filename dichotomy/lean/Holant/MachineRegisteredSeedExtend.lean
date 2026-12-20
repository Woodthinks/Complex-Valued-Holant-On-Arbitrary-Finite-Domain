import Holant.MachineRegisteredSeedJoint
import Holant.ResidueTerminalExtend

/-! The guarded matrices and both joint frames of the terminal heads
can be taken over the intermediate coordinate field. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Oracle.Chart Oracle.Chart.Transfer
open Descent Many.Restart Pauli Pauli.Sites.Scan
open Channel.Filtration.ReplayOp
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J Q : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  [∀ x,Field (Q x)] [∀ x,Fintype (Q x)] [∀ x,Algebra (K x) (Q x)] [∀ x,Algebra (J x) (Q x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J} {q : Index Q}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "Head" => Data.HeadRequest S
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (extension : Extension.Indexed enc l q)
  (η : ∀ x,Q x →ₐ[K x] Ω x)
  (agrees : ∀ x a,η x (algebraMap (J x) (Q x) a) = θ x a)
  (tower : ∀ x a,algebraMap (J x) (Q x) (algebraMap (K x) (J x) a) = algebraMap (K x) (Q x) a)


open Oracle.Chart.JointFrame

omit [(x : X) → Fintype (Q x)] in
theorem extend_seed_joint
    (joint : Aligned d ((Data.wireIndex S).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot) :
    ∃ next : Aligned d ((Data.wireIndex S).inspect enc) (q.pull Sigma.fst)
      (heads.extend extension η agrees tower).P (heads.extend extension η agrees tower).guardedSlot,
      next.FixedOver (fun w => Fintype.card (J w.1)) := by
  have slot : (heads.extend extension η agrees tower).guardedSlot =
      (fun w j i => (heads.guardedSlot w j i).map (algebraMap (J w.1) (Q w.1))) :=
    funext fun w => funext fun j => funext fun i => heads.extend_guardedSlot extension η agrees tower w j i
  rw [slot]
  let ext := extension.read Sigma.fst (Data.wireIndex S).origin
  exact ⟨joint.baseChange ext,joint.baseChange_fixed ext⟩

end Holant.Oracle.Modular.TerminalProjectors
