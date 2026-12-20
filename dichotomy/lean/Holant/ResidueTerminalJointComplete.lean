import Holant.ResidueTerminalJointFrame
import Holant.ResidueTerminalJointRecovery

/-! The scan's characteristic bound supplies the common joint frame
required by the executable extension search. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Chart.JointFrame Many.Restart Pauli
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J Q : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)] [∀ x,IsAlgClosed (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  [∀ x,Field (Q x)] [∀ x,Fintype (Q x)] [∀ x,Algebra (K x) (Q x)] [∀ x,Algebra (J x) (Q x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J} {q : Index Q}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "Head" => Data.HeadRequest S
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := UniformNormalMenus.bookPalette D b M N) (E := UniformNormalMenus.bookExclusions D b M N E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (extension : Extension.Indexed enc l q)
  (η : ∀ x,Q x →ₐ[K x] Ω x)
  (agrees : ∀ x a,η x (algebraMap (J x) (Q x) a) = θ x a)
  (tower : ∀ x a,algebraMap (J x) (Q x) (algebraMap (K x) (J x) a) = algebraMap (K x) (Q x) a)

theorem recover_joint_alignment_complete (n : ℕ)
    (shapes : TerminalDegree (D := D) (I := Fin d) θ d n)
    (degree : ∀ x,n ∣ Module.finrank (J x) (Q x)) :
    Nonempty (Aligned d ((Data.wireIndex S).inspect enc) (q.pull Sigma.fst)
      (heads.extend extension η agrees tower).P (heads.extend extension η agrees tower).guardedSlot) := by
  apply heads.recover_joint_alignment extension η agrees tower n shapes degree
  intro w j live
  let m := fun x => (model x).model
  let _ (x : X) : CharP (Ω x) (m x).p := (m x).characteristic
  have large : d ^ 2 < (m w.1).p := (max_lt_iff.mp (max_lt_iff.mp (m w.1).conditions.scanBound).2).1
  let used : Cut.Used (heads.P w) := ⟨j,live⟩
  exact ⟨heads.geometricShape w used,heads.supported w used large⟩

end Holant.Oracle.Modular.TerminalProjectors
