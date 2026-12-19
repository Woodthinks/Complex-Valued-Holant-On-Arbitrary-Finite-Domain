import Holant.MachineFibre
import Holant.MachineResidue

/-!
# Evaluation over variable residue fields

A solver may take the field as a table of operations. It only has to
evaluate the fixed integral network along one embedding into this field.
The solver below handles all components, reassembles their values in
the fixed order, and reads the required coefficients.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Modular
open Integral Residues Encoding

variable {D X : Type} [DecidableEq D] [Fintype D] {F : Alphabet D}
variable (T : Model F) (good : Instance F → ℕ → Prop)

def network {K : Type} [CommRing K] (ρ : AdjoinRoot T.poly →+* K) (G : Instance F) : K :=
  G.graph.eval (fun i x => ρ (T.table i x)) Empty.elim

/-- The entire solver obligation over a single finite field. -/
def Uniform : Prop :=
  ∀ {X : Type} (enc : X → Word) (G : X → Instance F) (p : X → ℕ) (K : X → Type)
    [∀ x, Fact (p x).Prime] [∀ x, Field (K x)] [∀ x, Fintype (K x)]
    [∀ x, DecidableEq (K x)] [∀ x, CharP (K x) (p x)]
    (ρ : ∀ x, AdjoinRoot T.poly →+* K x) (e : Index K),
    Computes enc (fun x => input (G x)) → Unary false (fun _ => True) enc p →
    e.RingOps false (fun _ => True) enc →
    (∀ a : AdjoinRoot T.poly, e.Item false (fun _ => True) enc (fun x => ρ x a)) →
    (∀ x, 0 < (G x).vertices) → (∀ x, good (G x) (p x)) →
    e.Item false (fun _ => True) enc (fun x => network T (ρ x) (G x))

variable {T good} {enc : X → Word} {G : X → Instance F} {p : X → ℕ} [∀ x, Fact (p x).Prime]

theorem component (u : Uniform T good) (s : ∀ x, Squarefree (reduced T (p x)))
    (q : ∀ x, Factor (K := ZMod (p x)) (reduced T (p x)))
    (read : Computes enc (fun x => input (G x))) (hp : Unary false (fun _ => True) enc p)
    (hq : (algebra T p).Item false (fun _ => True) enc (fun x => embed (s x) (q x) 1))
    (pos : ∀ x, 0 < (G x).vertices) (ok : ∀ x, good (G x) (p x)) :
    (algebra T p).Item false (fun _ => True) enc
      (fun x => embed (s x) (q x) (fieldValue T (G x) (q x))) := by
  classical
  let K := fun x => AdjoinRoot (q x).val
  let : ∀ x, Fact (Irreducible (q x).val) := fun x => ⟨factor_irreducible (q x)⟩
  let : ∀ x, Fintype (K x) := fun x => by
    let : Finite (K x) := factor_finite (q x)
    exact Fintype.ofFinite _
  let : ∀ x, CharP (K x) (p x) := fun x =>
    charP_of_injective_algebraMap (algebraMap (ZMod (p x)) (K x)).injective _
  let ρ : ∀ x, AdjoinRoot T.poly →+* K x := fun x => (project (q x)).comp (reduce T (p x))
  have r := algebra_ops T hp
  apply (segment_item s r hq id (.identity _) _).mp
  exact u enc G p K ρ _ read hp (segment_ops s r hq)
    (fun a => segment_read s r hq (algebra_fixed T hp a)) pos ok

set_option maxHeartbeats 1000000 in
theorem solve (u : Uniform T good) (s : ∀ x, Squarefree (reduced T (p x)))
    (read : Computes enc (fun x => input (G x))) (hp : Unary false (fun _ => True) enc p)
    (pos : ∀ x, 0 < (G x).vertices) (ok : ∀ x, good (G x) (p x)) :
    (algebra T p).Item false (fun _ => True) enc (fun x => T.residue (G x) (p x)) := by
  let d := components (algebra T p) s
  have r := algebra_ops T hp
  let v := fun x (q : Factor (K := ZMod (p x)) (reduced T (p x))) =>
    embed (s x) q (fieldValue T (G x) q)
  have t := d.origin (ε := false) (ok := fun _ => True) (enc := enc)
  have h := (components_item s r Sigma.fst t (fun y => y.2)).mp d.element
  refine (r.sum (d := d) (f := v) (components_clock s r) ?_).cong (fun x => ?_)
  · exact component (enc := d.inspect enc) (G := fun y => G y.1) (p := fun y => p y.1)
      u (fun y => s y.1) (fun y => y.2) (read.read Sigma.fst t)
      (hp.read Sigma.fst t) h (fun y => pos y.1) (fun y => ok y.1)
  · simp only [v,← project_residue]
    exact reassemble (s x) _

theorem coefficient (u : Uniform T good) (s : ∀ x, Squarefree (reduced T (p x)))
    (read : Computes enc (fun x => input (G x))) (hp : Unary false (fun _ => True) enc p)
    (pos : ∀ x, 0 < (G x).vertices) (ok : ∀ x, good (G x) (p x)) (i : T.Index) :
    Unary false (fun _ => True) enc (fun x => T.coefficient (T.residue (G x)) i (p x)) := by
  apply (((algebra_item T hp _).mp (solve (G := G) (p := p) u s read hp pos ok)) i).ordinal.cong
  intro x
  exact congrArg ZMod.val (read_coord T _ i)

end Holant.Oracle.Modular
