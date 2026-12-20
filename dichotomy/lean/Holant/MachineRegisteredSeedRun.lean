import Holant.MachineRegisteredSeedExtend
import Holant.ResidueBookedJoint

/-! Recover a common coordinate field first. Then split the intrinsic
projectors in one further extension, of degree bounded in terms of d.
This keeps the source tensor and its coordinate matrices Frobenius fixed. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus
open Channel.Filtration Integral Pauli Oracle.Chart
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Integral.Model F} {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}

local notation "d" => Fintype.card D

def CompilesSeedJoint : Prop :=
  ∀ {X : Type} {enc : X → Word} {G : X → Instance F} (p : X → ℕ)
    {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
    [∀ x,Fact (p x).Prime] [∀ x,CharP (K x) (p x)]
    [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)] [∀ x,IsAlgClosed (Ω x)] [∀ x,CharP (Ω x) (p x)]
    [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
    [∀ x,CharP (J x) (p x)]
    {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
    {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
    (m : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
      (L := bookPalette D b M N) (E := bookExclusions D b M N E) (z x).2)
    (_book : ∀ x,NormalBook (m x).model)
    (_orbit : ∀ x,(m x).BookOrbit)
    (scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) m)
    {θ : ∀ x,J x →ₐ[K x] Ω x}
    (heads : TerminalProjectors (l := l) m scan θ),
    let S := fun x => (start T (ρ x) (e.slot x) i₀ (G x)).loadState (z x)
    ∀ joint : JointFrame.Aligned d ((Data.wireIndex S).inspect enc)
        (l.pull Sigma.fst) heads.P heads.guardedSlot,
      Data.InputData enc S → Extension.Indexed enc e l →
      Computes enc (fun x => Encoding.input (G x)) → Counts enc p →
      (∀ x,(S x).live) → (∀ x,¬(S x).PortProduct) →
      ∀ (J₀ : X → Type) [∀ x,Field (J₀ x)] [∀ x,Fintype (J₀ x)] [∀ x,CharP (J₀ x) (p x)]
        [∀ x,Algebra (K x) (J₀ x)] [∀ x,Algebra (J₀ x) (J x)]
        [∀ x,IsScalarTower (K x) (J₀ x) (J x)] [∀ x,Algebra (J₀ x) (Ω x)],
      (∀ x,(d ^ 2).factorial ∣ Module.finrank (J₀ x) (J x)) →
      joint.FixedOver (fun w => Fintype.card (J₀ w.1)) →
      Nonempty (WeightedTerminalContraction heads p joint.sectors)

theorem CompilesSeedJoint.aligned
    (h : CompilesSeedJoint (T := T) (b := b) (M := M) (N := N) (E := E)) :
  ∀ {X : Type} {enc : X → Word} {G : X → Instance F} (p : X → ℕ)
    {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
    [∀ x,Fact (p x).Prime] [∀ x,CharP (K x) (p x)]
    [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)] [∀ x,IsAlgClosed (Ω x)] [∀ x,CharP (Ω x) (p x)]
    [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
    [∀ x,CharP (J x) (p x)]
    {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
    {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
    (m : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
      (L := bookPalette D b M N) (E := bookExclusions D b M N E) (z x).2)
    (_book : ∀ x,NormalBook (m x).model)
    (_orbit : ∀ x,(m x).BookOrbit)
    (scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) m)
    {θ : ∀ x,J x →ₐ[K x] Ω x}
    (heads : TerminalProjectors (l := l) m scan θ),
    let S := fun x => (start T (ρ x) (e.slot x) i₀ (G x)).loadState (z x)
    ∀ _joint : JointFrame.Aligned d ((Data.wireIndex S).inspect enc)
        (l.pull Sigma.fst) heads.P heads.guardedSlot,
      Data.InputData enc S → Extension.Indexed enc e l →
      Computes enc (fun x => Encoding.input (G x)) → Counts enc p →
      (∀ x,(S x).live) → (∀ x,¬(S x).PortProduct) →
      l.Val enc (fun x => algebraMap (K x) (J x) ((S x).value)) := by
  intro X enc G p K Ω J k fk prime ck o alg closed co j fj dec kj cj ρ e i₀ l z
    m book orbit scan θ heads _S joint data extension input counts live nonprod
  have large (x : X) : d < p x :=
    (Nat.le_self_pow (by decide : 10 ≠ 0) d).trans_lt
      (EvaluationModel.route_large (model := m) (p x) x)
  apply Extension.enlarge p extension.field ((d ^ 2).factorial) (Nat.factorial_pos _)
  intro Q field finite equality jq cq q ext degree
  let _ (x : X) : Algebra (K x) (Q x) :=
    ((algebraMap (J x) (Q x)).comp (algebraMap (K x) (J x))).toAlgebra
  let _ (x : X) : IsScalarTower (K x) (J x) (Q x) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ (x : X) : Algebra (J x) (Ω x) := (θ x).toRingHom.toAlgebra
  obtain ⟨η,agrees⟩ := lift_terminal_extension (Q := Q) θ
  let compatible := fun x a => (IsScalarTower.algebraMap_apply (K x) (J x) (Q x) a).symm
  obtain ⟨next,fixed⟩ := heads.extend_seed_joint ext η agrees compatible joint
  obtain ⟨C⟩ := h (G := G) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (l := q)
    p m book orbit scan (heads.extend ext η agrees compatible) next data (extension.trans ext)
    input counts live nonprod J (fun x => (degree x) ▸ dvd_refl _) fixed
  exact (WeightedTerminalContraction.value _ _ _ C large).cong fun x =>
    IsScalarTower.algebraMap_apply (K x) (J x) (Q x) ((_S x).value)

theorem CompilesSeedJoint.run
    (h : CompilesSeedJoint (T := T) (b := b) (M := M) (N := N) (E := E)) :
    RunsBookedTerminal (T := T) (b := b) (M := M) (N := N) (E := E) := by
  intro X enc G p K Ω J k fk prime ck o alg closed co j fj dec kj cj ρ e i₀ l z
    m book orbit scan θ heads _S _frames data extension input counts live nonprod
  obtain ⟨n,positive,shapes,_⟩ := terminal_degree_with_packets (D := D) θ d
  apply Extension.enlarge p extension.field n positive
  intro Q field finite equality jq cq q ext degree
  let _ (x : X) : Algebra (K x) (Q x) :=
    ((algebraMap (J x) (Q x)).comp (algebraMap (K x) (J x))).toAlgebra
  let _ (x : X) : IsScalarTower (K x) (J x) (Q x) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨η,agrees⟩ := lift_terminal_extension (Q := Q) θ
  let compatible := fun x a => (IsScalarTower.algebraMap_apply (K x) (J x) (Q x) a).symm
  obtain ⟨joint⟩ := heads.recover_joint_alignment_complete ext η agrees compatible n shapes
    (fun x => (degree x) ▸ dvd_refl n)
  have evaluated := h.aligned (G := G) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (l := q)
    p m book orbit scan (heads.extend ext η agrees compatible) joint data (extension.trans ext)
    input counts live nonprod
  exact evaluated.cong fun x =>
    IsScalarTower.algebraMap_apply (K x) (J x) (Q x) ((_S x).value)

end Holant.Oracle.Modular.UniformNormalMenus
