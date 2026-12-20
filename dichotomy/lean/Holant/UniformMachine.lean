import Holant.UniformWord
import Holant.UniformMatchedLift

/-! One machine for all finite fields of sufficiently large characteristic.
We index a small family by observable input, output and size. The index
is used only in the proof of uniformity. The machine reads the input alone. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Oracle.Modular.UniformResidue
open Channel.Filtration Encoding
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {k N : ℕ}

/-- The graph is labelled by degrees. Names for elements of K are
arbitrary dense indices, with no distinguished ordering. -/
def encode {K : Type} [Field K] {q : ℕ} (a : K ≃ Fin q)
    (G : Instance (shape D k)) (t : Physical.Input K D (ports G)) : Word :=
  word (fun _ : Unit => G) (K := fun _ => K) ⟨fun _ => q,fun _ => a⟩ (fun _ => t) ()

private structure Request (D : Type) [Fintype D] [DecidableEq D] (k N : ℕ) where
  K : Type
  [field : Field K]
  q : ℕ
  slot : K ≃ Fin q
  p : ℕ
  prime : p.Prime
  [char : CharP K p]
  large : N < p
  graph : Instance (shape D k)
  vertices : 0 < graph.vertices
  table : Physical.Input K D (ports graph)
  promise : Admissible graph p table

attribute [local instance] Request.field Request.char

private def view (r : Request D k N) : Word × Word × ℕ :=
  (encode r.slot r.graph r.table,
    unary (r.slot (Packed.contract (Physical.pack (Many.ends r.graph) r.table))).val,
    r.graph.vertices + r.q)

private def Works (A : Machine false) (P : Bound) (v : Word × Word × ℕ) : Prop :=
  A.Within blank v.1 [] v.2.1 (P.eval v.2.2)

private theorem one_machine (prog : Program (model D k) N) :
    ∃ (A : Machine false) (P : Bound), ∀ r : Request D k N, Works A P (view r) := by
  let X := Set.range (view (D := D) (k := k) (N := N))
  let r : X → Request D k N := fun x => x.property.choose
  let G := fun x => (r x).graph
  let K := fun x => (r x).K
  let p := fun x => (r x).p
  let e : Index K := ⟨fun x => (r x).q,fun x => (r x).slot⟩
  let _ : ∀ x, Fintype (K x) := fun x => Fintype.ofEquiv _ (e.slot x).symm
  let _ : ∀ x, Fact (p x).Prime := fun x => ⟨(r x).prime⟩
  obtain ⟨A,P,h⟩ := family_machine G e (fun x => (r x).table) p prog
    (fun x => (r x).vertices) (fun x => (r x).large) (fun x => (r x).promise)
  refine ⟨A,P,fun s => ?_⟩
  let x : X := ⟨view s,s,rfl⟩
  have eq : view (r x) = view s := x.property.choose_spec
  rw [← eq]
  exact h x

/-- Explicit uniform quantifiers. The polynomial is evaluated at n+|K|.
Graphs and local entries may vary together, even at the same arity. -/
def UniformEvaluation (D : Type) [Fintype D] [DecidableEq D] (k : ℕ) : Prop :=
  ∃ (N : ℕ) (A : Machine false) (P : Bound),
    ∀ {K : Type} [Field K] {q p : ℕ} [CharP K p] (a : K ≃ Fin q), p.Prime → N < p →
    ∀ {F : Alphabet D} (G : Instance F) (b : ∀ v, F.degree (G.graph.label v) ≤ k)
      (t : Physical.Input K D (ports G)), 0 < G.vertices → Admissible G p t →
      A.Within blank (encode a (reshape G b) (inputsEquiv G b K t)) []
        (unary (a (∑ x : Fin G.edges → D, ∏ v, t v (G.graph.port x Empty.elim v))).val)
        (P.eval (G.vertices + q))

theorem evaluation (solver : LP.Solver) (D : Type) [Fintype D] [DecidableEq D]
    [Nonempty D] (k : ℕ) : UniformEvaluation D k := by
  obtain ⟨N,prog⟩ := uniform_program solver (model D k)
  obtain ⟨A,P,run⟩ := one_machine prog
  refine ⟨N,A,P,?_⟩
  intro K field q p char a prime large F G b t positive good
  let s : Request D k N := {
    K := K
    q := q
    slot := a
    p := p
    prime := prime
    large := large
    graph := reshape G b
    vertices := positive
    table := inputsEquiv G b K t
    promise := good }
  rw [← contract_reshape_sum G b t]
  exact run s

end Holant.Oracle.Modular.UniformResidue
