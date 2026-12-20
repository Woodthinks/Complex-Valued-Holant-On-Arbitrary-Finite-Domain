import Holant.ResidueTerminalWeightedContraction

/-! Recover all terminal slot coordinates in a single indexed extension.
The multiplicity needed for packet splitting is measured over the
original residue field, independently of the intermediate enumeration. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus
open Channel.Filtration Integral Pauli Oracle.Chart
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Integral.Model F} {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}

local notation "d" => Fintype.card D

/-- All local readers, contractions and path tests use the same searched
frame. The normal book and the orbit identify its meaning. -/
def CompilesBookedJoint : Prop :=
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
      (∀ x,(d ^ 2).factorial ∣ Module.finrank (K x) (J x)) →
      Nonempty (WeightedTerminalContraction heads p joint.sectors)

theorem CompilesBookedJoint.run
    (h : CompilesBookedJoint (T := T) (b := b) (M := M) (N := N) (E := E)) :
    RunsBookedTerminal (T := T) (b := b) (M := M) (N := N) (E := E) := by
  intro X enc G p K Ω J k fk prime ck o alg closed co j fj dec kj cj ρ e i₀ l z
    m book orbit scan θ heads _S _frames data extension input counts live nonprod
  have large (x : X) : d < p x :=
    (Nat.le_self_pow (by decide : 10 ≠ 0) d).trans_lt
      (EvaluationModel.route_large (model := m) (p x) x)
  apply heads.evaluate_with_weighted_joint extension.field large
  intro Q field finite equality jq kq tower cq q ext η agrees degree joint
  let compatible := fun x a => (IsScalarTower.algebraMap_apply (K x) (J x) (Q x) a).symm
  refine h (G := G) (ρ := ρ) (e := e) (i₀ := i₀) (z := z) (l := q)
    p m book orbit scan (heads.extend ext η agrees compatible)
    joint data (extension.trans ext) input counts live nonprod ?_
  intro x
  rw [← Module.finrank_mul_finrank (K x) (J x) (Q x)]
  exact dvd_mul_of_dvd_right (degree x) _

end Holant.Oracle.Modular.UniformNormalMenus
