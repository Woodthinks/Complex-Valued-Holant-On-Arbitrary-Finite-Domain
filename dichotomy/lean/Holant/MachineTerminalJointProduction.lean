import Holant.MachineTerminalBlockProduction
import Holant.MachineTerminalJointClear
import Holant.MachineJointConditions

/-! Generate the program once. Only occupied queries require a naming,
a registered comparison and a pure cycle comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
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

variable [∀ x,DecidableEq (L x)]

theorem jointTerminal
    (line : ∀ x, Tuple (D x) (U x).sort → Tuple (D x) (V x).sort → Prop)
    (accepted : ∀ x, Tuple (D x) (U x).sort → Prop)
    (occupied_of_line : ∀ x q l, line x q l → occupied R ⟨x,q⟩)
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
        (∀ a l, Block.lines (some ((P a).block (N a))) l ≠ 0 ↔ line a.val.1 a.val.2 l) ∧
        (∀ a, (∑ l,Block.lines (some ((P a).block (N a))) l) ≠ 0 →
          (Block.clear (some ((P a).block (N a))) ↔ accepted a.val.1 a.val.2)) ∧
        ∀ {Y : Type} {code : Y → Word} (t : Y → Active U (occupied R))
          (l : ∀ y,Tuple (D (t y).val.1) (V (t y).val.1).sort),
          Computes code (fun y => activeCode U (occupied R) enc (t y)) →
          Tape code (fun y => (V (t y).val.1).schema.row) l →
          Register.Decode code (f.pull (fun y => (t y).val.1))
            (fun y => (P (t y)).A.register) (fun y => (P (t y)).A.letters) (fun y => N (t y)) l) :
    ∃ B : ∀ x,Tuple (D x) (U x).sort → Option (Block (Tuple (D x) (V x).sort) (L x) d b),
      Blocks enc U V f B ∧
      (∀ x q,Block.contraction (B x q) = algebraMap (K x) (L x) (R ⟨x,q⟩).value) ∧
      (∀ x q l,Block.lines (B x q) l ≠ 0 ↔ line x q l) ∧
      ∀ x q,(∑ l,Block.lines (B x q) l) ≠ 0 → (Block.clear (B x q) ↔ accepted x q) := by
  obtain ⟨P,data,active⟩ := generateTerminal bounds packets tiles access observed adequate extension degree large θ
  obtain ⟨N,registered,pure,reads⟩ := names P data
  let build (a : Active U (occupied R)) := (P a).block (N a)
  have spec := sharedFibres (R := R) (d := d) (w := w) (V := V) active data extension.field N reads
  exact ⟨frame U V (occupied R) build, spec.1, spec.2,
    frame_support (V := V) build line registered occupied_of_line,
    frame_clear (V := V) build accepted pure⟩

end Holant.Oracle.Blocks
