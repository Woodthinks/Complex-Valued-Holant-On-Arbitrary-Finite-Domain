import Holant.ResidueBookedMachine
import Holant.ResidueTerminalExtend
import Holant.MachineTerminalJointSystem
import Holant.MachineWeylDegree

/-! A joint frame may be selected in a second finite extension. Its
computed scalar descends through both extension presentations. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalContraction
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J Q : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
  [∀ x,Field (Q x)] [∀ x,Fintype (Q x)] [∀ x,DecidableEq (Q x)]
  [∀ x,Algebra (K x) (Q x)] [∀ x,Algebra (J x) (Q x)]
  [∀ x,IsScalarTower (K x) (J x) (Q x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J} {q : Index Q}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ} {p : X → ℕ} [∀ x,CharP (Q x) (p x)]

local notation "S" => (terminalData T G ρ e i₀ z)

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := UniformNormalMenus.bookPalette D b M N) (E := UniformNormalMenus.bookExclusions D b M N E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (extension : Extension.Indexed enc l q)
  (η : ∀ x,Q x →ₐ[K x] Ω x)
  (agrees : ∀ x a,η x (algebraMap (J x) (Q x) a) = θ x a)

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] [(x : X) → Fintype (Q x)] [(x : X) → DecidableEq (Q x)] [∀ (x : X), CharP (Q x) (p x)] in
theorem value_before_extension
    (frames : SectorFrames ((Data.wireIndex S).inspect enc) (q.pull Sigma.fst)
      (heads.extend extension η agrees (fun x a => (IsScalarTower.algebraMap_apply (K x) (J x) (Q x) a).symm)).P)
    (C : TerminalContraction
      (heads.extend extension η agrees (fun x a => (IsScalarTower.algebraMap_apply (K x) (J x) (Q x) a).symm)) p frames)
    (large : ∀ x,Fintype.card D < p x) :
    l.Val enc (fun x => algebraMap (K x) (J x) ((S x).value)) := by
  apply extension.down
  exact (TerminalContraction.value _ _ _ C large).cong fun x =>
    (IsScalarTower.algebraMap_apply (K x) (J x) (Q x) ((S x).value))

end Holant.Oracle.Modular.TerminalContraction

namespace Holant.Oracle.Chart
open JointFrame Weyl

variable {X D I : Type} [Fintype D] [Fintype I] [DecidableEq I]
  (J Ω : X → Type) [∀ x,Field (J x)] [∀ x,Fintype (J x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (J x) (Ω x)] [∀ x,IsAlgClosed (Ω x)]

/-- One graph-independent extension degree supplies the simultaneous
terminal slots and the subsequent Weyl register charts. -/
theorem terminal_degree (d : ℕ) :
    ∃ n : ℕ,0 < n ∧ SufficientShapes D J Ω I d n ∧ Adequate d J Ω n := by
  obtain ⟨u,positiveU,shapes⟩ := shape_degree (D := D) J Ω (I := I) (d := d)
  obtain ⟨v,positiveV,registers⟩ := adequate d J Ω
  refine ⟨u * v,Nat.mul_pos positiveU positiveV,?_ ,?_⟩
  · intro s x a solv L _ _ _ degree
    exact shapes s x a solv L (dvd_trans (dvd_mul_right u v) degree)
  · intro j s x a solv L _ _ _ degree
    exact registers j s x a solv L (dvd_trans (dvd_mul_left v u) degree)

end Holant.Oracle.Chart

namespace Holant.Oracle.Modular
open Oracle.Chart JointFrame Weyl

variable {X D I : Type} [Fintype D] [Fintype I] [DecidableEq I]
  {K J Ω : X → Type} [∀ x,Field (K x)] [∀ x,Field (J x)] [∀ x,Fintype (J x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (J x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,IsAlgClosed (Ω x)]

def TerminalDegree (θ : ∀ x,J x →ₐ[K x] Ω x) (d n : ℕ) : Prop :=
  let _ (x : X) : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra
  SufficientShapes D J Ω I d n ∧ Adequate d J Ω n

/-- The degree is chosen after the common embeddings and before any
input-dependent terminal shape is inspected. -/
theorem terminal_degree_of_embeddings (θ : ∀ x,J x →ₐ[K x] Ω x) (d : ℕ) :
    ∃ n,0 < n ∧ TerminalDegree (D := D) (I := I) θ d n := by
  let _ (x : X) : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra
  exact terminal_degree (D := D) J Ω (I := I) d

end Holant.Oracle.Modular

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Many.Restart Pauli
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

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := UniformNormalMenus.bookPalette D b M N) (E := UniformNormalMenus.bookExclusions D b M N E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

omit [(x : X) → DecidableEq (J x)] in
/-- One fixed degree covers all joint-frame and register searches. The
supplied terminal program is invoked on that computed extension. -/
theorem evaluate_in_extension (ops : l.RingOps false (fun _ => True) enc)
    (n : ℕ) (positive : 0 < n) (large : ∀ x,Fintype.card D < p x)
    (compile : ∀ (Q : X → Type) [∀ x,Field (Q x)] [∀ x,Fintype (Q x)] [∀ x,DecidableEq (Q x)]
      [∀ x,Algebra (J x) (Q x)] [∀ x,Algebra (K x) (Q x)] [∀ x,IsScalarTower (K x) (J x) (Q x)]
      [∀ x,CharP (Q x) (p x)] (q : Index Q) (ext : Extension.Indexed enc l q),
      (∀ x,Module.finrank (J x) (Q x) = n) →
      ∀ (η : ∀ x,Q x →ₐ[K x] Ω x)
        (agrees : ∀ x a,η x (algebraMap (J x) (Q x) a) = θ x a),
      ∃ frame : SectorFrames ((Data.wireIndex S).inspect enc) (q.pull Sigma.fst)
        (heads.extend ext η agrees (fun x a => (IsScalarTower.algebraMap_apply (K x) (J x) (Q x) a).symm)).P,
        Nonempty (TerminalContraction
          (heads.extend ext η agrees (fun x a => (IsScalarTower.algebraMap_apply (K x) (J x) (Q x) a).symm)) p frame)) :
    l.Val enc (fun x => algebraMap (K x) (J x) ((S x).value)) := by
  apply Extension.enlarge p ops n positive
  intro Q field finite decidable algebra characteristic q ext degree
  let _ (x : X) : Algebra (K x) (Q x) :=
    ((algebraMap (J x) (Q x)).comp (algebraMap (K x) (J x))).toAlgebra
  let _ (x : X) : IsScalarTower (K x) (J x) (Q x) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨η,agrees⟩ := lift_terminal_extension (Q := Q) θ
  obtain ⟨frame,⟨C⟩⟩ := compile Q q ext degree η agrees
  exact (TerminalContraction.value _ _ _ C large).cong fun x =>
    IsScalarTower.algebraMap_apply (K x) (J x) (Q x) ((S x).value)

end Holant.Oracle.Modular.TerminalProjectors
