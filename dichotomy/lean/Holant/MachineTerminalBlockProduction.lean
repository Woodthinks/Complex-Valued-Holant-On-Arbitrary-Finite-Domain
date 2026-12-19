import Holant.PackedTerminalFibreRead
import Holant.MachineTerminalFibreValidity
import Holant.MachineBlockFibres

/-! Feed the numerically read terminal fibres and their paired-chart
certificates to the production solver. Inactive queries return zero. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre.Access
open Oracle

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {K : X → Type}
  [∀ x,Field (K x)] {e : Index K} {B : ∀ x,Fibre (K x)}

theorem read (h : Access enc e B) (r : Y → X) (hr : Computes code (fun y => enc (r y))) :
    Access code (e.pull r) (fun y => B (r y)) where
  wires := h.wires.read r hr
  gates := h.gates.read r hr
  width t i ht hi := h.width (r ∘ t) i (hr.read t ht) hi
  arity t i ht hi := h.arity (r ∘ t) i (hr.read t ht) hi
  endAt t i j ht hi hj := h.endAt (r ∘ t) i j (hr.read t ht) hi hj
  length := h.length.read r hr
  spins t i ht hi := h.spins (r ∘ t) i (hr.read t ht) hi
  pairs t i ht hi := h.pairs (r ∘ t) i (hr.read t ht) hi
  source t i s ht hi hj hs := h.source (r ∘ t) i s (hr.read t ht) hi hj hs
  target t i ht hi hs := h.target (r ∘ t) i (hr.read t ht) hi hs
  data t i z ht hi hp hs ht' := h.data (r ∘ t) i z (hr.read t ht) hi hp hs ht'

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.Access

namespace Holant.Oracle.Blocks
open ClassicalSum Quadratic.Mixed.WeylNetwork Chart Chart.Weyl
open scoped Classical
attribute [local instance] tupleSort Holant.ClassicalSum.Family.tupleEq

variable {X : Type} {enc : X → Word} {σ : X → Type} {D : ∀ x, σ x → Type}
  [∀ x i,Fintype (D x i)] [∀ x i,DecidableEq (D x i)]
  {U V : ∀ x,Sorted (D x)} {K L Ω : X → Type}
  [∀ x,Field (K x)] [∀ x,Field (L x)] [∀ x,Field (Ω x)] [∀ x,Fintype (L x)]
  [∀ x,Algebra (K x) (L x)] [∀ x,Algebra (K x) (Ω x)]
  {e : Index K} {f : Index L} {p : X → ℕ} [∀ x,CharP (L x) (p x)] {d w b n : ℕ}
  {R : ∀ q : Query U,Fibre (K q.1)}

variable (bounds : ∀ q,(R q).Bounded d w)
  (packets : ∀ a : Active U (occupied R),∀ i,Source.EdgeCertificate (R a.val).reg (Ω a.val.1) i)
  (tiles : ∀ a : Active U (occupied R),∀ v,Fibre.TerminalComparison (R a.val) (Ω a.val.1) v)

abbrev terminalValid (a : Active U (occupied R)) : (R a.val).Valid d w (Ω a.val.1) :=
  Fibre.valid_of_terminal_comparisons (bounds a.val) (packets a) (tiles a)

/-- Construct the chart and cycle program from the same local coefficient
and packet reads that passed the terminal numerical comparisons. -/
theorem generateTerminal
    (access : Fibre.Access (queryCode U enc) (e.pull Sigma.fst) R)
    (observed : Source.Observed (activeCode U (occupied R) enc) (e.pull (origin U (occupied R)))
      (fun a => (R a.val).reg))
    (adequate : Adequate d K Ω n) (extension : Extension.Indexed enc e f)
    (degree : ∀ x,n ∣ Module.finrank (K x) (L x)) (large : ∀ x,d < p x)
    (θ : ∀ x,L x →ₐ[K x] Ω x) :
    ∃ P : ∀ a : Active U (occupied R), Fibre.Placed (terminalValid bounds packets tiles a) (θ a.val.1) (large a.val.1),
      Fibre.Generated (activeCode U (occupied R) enc) (f.pull (origin U (occupied R))) P ∧
      Tests (queryCode U enc) (occupied R) := by
  let η := origin U (occupied R)
  have toBase : Computes (activeCode U (occupied R) enc) (fun a => enc (η a)) := .first _ _
  have toQuery : Computes (queryCode U enc) (fun q => enc q.1) := .first _ _
  have all := access.active bounds (extension.ground.read Sigma.fst toQuery)
  have live : Fibre.Access (activeCode U (occupied R) enc) (e.pull η) (fun a => R a.val) :=
    access.read Subtype.val (.identity _)
  obtain ⟨P,data⟩ := live.generate (terminalValid bounds packets tiles) observed
    (adequate.read η) (extension.read η toBase) (fun a => degree (η a)) (fun a => large (η a))
    (fun a => θ (η a))
  exact ⟨P,data,all⟩

/-- The returned block machine shares one chart for scalar and line
queries. The line names are selected after the chart is generated. -/
theorem ofTerminal
    (access : Fibre.Access (queryCode U enc) (e.pull Sigma.fst) R)
    (observed : Source.Observed (activeCode U (occupied R) enc) (e.pull (origin U (occupied R)))
      (fun a => (R a.val).reg))
    (adequate : Adequate d K Ω n) (extension : Extension.Indexed enc e f)
    (degree : ∀ x,n ∣ Module.finrank (K x) (L x)) (large : ∀ x,d < p x)
    (θ : ∀ x,L x →ₐ[K x] Ω x)
    (names : ∀ (P : ∀ a : Active U (occupied R),
      Fibre.Placed (terminalValid bounds packets tiles a) (θ a.val.1) (large a.val.1)),
      Fibre.Generated (activeCode U (occupied R) enc) (f.pull (origin U (occupied R))) P →
      ∃ N : ∀ a, (P a).A.register.Naming (Tuple (D a.val.1) (V a.val.1).sort) d b,
        ∀ {Y : Type} {code : Y → Word} (t : Y → Active U (occupied R))
          (l : ∀ y,Tuple (D (t y).val.1) (V (t y).val.1).sort),
          Computes code (fun y => activeCode U (occupied R) enc (t y)) →
          Tape code (fun y => (V (t y).val.1).schema.row) l →
          Register.Decode code (f.pull (fun y => (t y).val.1))
            (fun y => (P (t y)).A.register) (fun y => (P (t y)).A.letters) (fun y => N (t y)) l) :
    ∃ B : ∀ x,Tuple (D x) (U x).sort → Option (Block (Tuple (D x) (V x).sort) (L x) d b),
      Blocks enc U V f B ∧ ∀ x q,
        Block.contraction (B x q) = algebraMap (K x) (L x) (R ⟨x,q⟩).value := by
  obtain ⟨P,data,active⟩ := generateTerminal bounds packets tiles access observed adequate extension degree large θ
  obtain ⟨N,reads⟩ := names P data
  exact ofFibres (R := R) (d := d) (w := w) (V := V) active data extension.field N reads

end Holant.Oracle.Blocks
