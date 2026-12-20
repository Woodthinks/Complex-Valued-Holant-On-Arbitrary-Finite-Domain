import Holant.ResidueTerminalJointComplete

/-! Select the bounded extension and the joint terminal frames before
invoking the registered-line and route compiler. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Chart.JointFrame Many.Restart Pauli
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)] [∀ x,IsAlgClosed (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,Fact (p x).Prime] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := UniformNormalMenus.bookPalette D b M N) (E := UniformNormalMenus.bookExclusions D b M N E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

omit [(x : X) → DecidableEq (J x)] in
theorem evaluate_with_joint (ops : l.RingOps false (fun _ => True) enc)
    (large : ∀ x,d < p x)
    (compile : ∀ (Q : X → Type) [∀ x,Field (Q x)] [∀ x,Fintype (Q x)] [∀ x,DecidableEq (Q x)]
      [∀ x,Algebra (J x) (Q x)] [∀ x,Algebra (K x) (Q x)] [∀ x,IsScalarTower (K x) (J x) (Q x)]
      [∀ x,CharP (Q x) (p x)] (q : Index Q) (ext : Extension.Indexed enc l q)
      (η : ∀ x,Q x →ₐ[K x] Ω x)
      (agrees : ∀ x a,η x (algebraMap (J x) (Q x) a) = θ x a)
      (joint : Aligned d ((Data.wireIndex S).inspect enc) (q.pull Sigma.fst)
        (heads.extend ext η agrees (fun x a => (IsScalarTower.algebraMap_apply (K x) (J x) (Q x) a).symm)).P
        (heads.extend ext η agrees (fun x a => (IsScalarTower.algebraMap_apply (K x) (J x) (Q x) a).symm)).guardedSlot),
      Nonempty (TerminalContraction
        (heads.extend ext η agrees (fun x a => (IsScalarTower.algebraMap_apply (K x) (J x) (Q x) a).symm))
        p joint.sectors)) :
    l.Val enc (fun x => algebraMap (K x) (J x) ((S x).value)) := by
  obtain ⟨n,positive,shapes⟩ := terminal_degree_of_embeddings (D := D) (I := Fin d) θ d
  apply heads.evaluate_in_extension ops n positive large
  intro Q field finite decidable algebra ground tower characteristic q ext degree η agrees
  let compatible := fun x a => (IsScalarTower.algebraMap_apply (K x) (J x) (Q x) a).symm
  obtain ⟨joint⟩ := heads.recover_joint_alignment_complete ext η agrees compatible n shapes
    (fun x => (degree x) ▸ dvd_refl n)
  exact ⟨joint.sectors,compile Q q ext η agrees joint⟩

end Holant.Oracle.Modular.TerminalProjectors
