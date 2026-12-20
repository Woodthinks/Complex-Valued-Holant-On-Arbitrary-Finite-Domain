import Holant.MachineTerminalJointAlignment
import Holant.ResidueTerminalExtend
import Holant.ResidueBookedExtension

/-! Recover all joint sector frames in the same computed field extension,
using the terminal heads and guarded slots read by the ordered scan. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame

variable {X Y D I : Type} [Fintype D] [Fintype I] [DecidableEq I]
  {J Ω : X → Type} [∀ x,Field (J x)] [∀ x,Fintype (J x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (J x) (Ω x)] {d n : ℕ}

theorem SufficientShapes.read (h : SufficientShapes D J Ω I d n) (r : Y → X) :
    SufficientShapes D (fun y => J (r y)) (fun y => Ω (r y)) I d n :=
  fun s y => h s (r y)

end Holant.Oracle.Chart.JointFrame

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

omit [∀ (x : X), IsAlgClosed (Ω x)] in
theorem recover_joint_alignment (n : ℕ)
    (shapes : TerminalDegree (D := D) (I := Fin d) θ d n)
    (degree : ∀ x,n ∣ Module.finrank (J x) (Q x))
    (supported : ∀ w : Head,∀ j,heads.P w j ≠ 0 → ∃ s,
      JointFrame.Supported d (Ω w.1) ((heads.P w j).map (θ w.1).toRingHom)
        (fun i => (heads.guardedSlot w j i).map (θ w.1).toRingHom) s) :
    Nonempty (JointFrame.Aligned d ((Data.wireIndex S).inspect enc) (q.pull Sigma.fst)
      (heads.extend extension η agrees tower).P (heads.extend extension η agrees tower).guardedSlot) := by
  let _ (x : X) : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra
  have suffice : SufficientShapes D J Ω (Fin d) d n := shapes.1
  have ext := extension.read Sigma.fst (Data.wireIndex S).origin
  have found := JointFrame.Aligned.recover_extension (suffice.read Sigma.fst) ext (fun w => degree w.1)
    heads.pRead (heads.guardedSlot_read extension.ground) supported
  have hp : (heads.extend extension η agrees tower).P =
      (fun w j => (heads.P w j).map (algebraMap (J w.1) (Q w.1))) := rfl
  have hq : (heads.extend extension η agrees tower).guardedSlot =
      (fun w j i => (heads.guardedSlot w j i).map (algebraMap (J w.1) (Q w.1))) :=
    funext fun w => funext fun j => funext fun i => heads.extend_guardedSlot extension η agrees tower w j i
  rw [hp,hq]
  exact found

end Holant.Oracle.Modular.TerminalProjectors
