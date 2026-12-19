import Holant.MachineBlocks

/-!
# Separated layouts in the finite-field bit model

The certificate records the algebraic hypotheses of the two scalar
passes. It is not part of a machine input. The data given to a machine
are the three coordinate lists, two lists of support constraints,
and local descriptions at a physical assignment.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open ClassicalSum
attribute [local instance] tupleSort Holant.ClassicalSum.Family.tupleEq

variable {σ : Type} {D : σ → Type} [∀ t, Fintype (D t)] [∀ t, DecidableEq (D t)]
variable {K : Type} [Field K] {d b : ℕ}

structure Separated (D : σ → Type) [∀ t, Fintype (D t)] [∀ t, DecidableEq (D t)]
    (K : Type) [Field K] (d b : ℕ) where
  U : Sorted D
  V : Sorted D
  W : Sorted D
  z : Layout.States D U.sort V.sort W.sort
  n : ℕ
  r : ℕ
  cs : Fin n → Constraint (U.triple V W).D
  bs : Fin r → Constraint (U.triple V W).D
  frame : Tuple D U.sort → Option (Block (Tuple D V.sort) K d b)

namespace Separated
variable (t : Separated D K d b)
abbrev S := t.U.triple t.V t.W
abbrev names := Layout.sorts t.U.sort t.V.sort t.W.sort
abbrev row := Layout.States D t.U.sort t.V.sort t.W.sort

def contraction := ∑ x, Block.contraction (t.frame x)
variable [DecidableEq K]

def evaluate (m : ℕ) :=
  Layout.solve t.S.L m t.z t.cs t.bs t.frame t.V.L.indices t.W.L.indices t.U.L.indices

def Valid : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : IsDomain A) (φ : A →+* ℂ) (ρ : A →+* K)
    (C : ClassicalSum.Family D), Function.Injective φ ∧ RowTestSupply ρ ∧
    (∀ i, C.Valid φ ρ t.names (t.cs i)) ∧ (∀ i, C.Valid φ ρ t.names (t.bs i)) ∧
    C.residue φ ρ t.names (fun y : t.row =>
      Block.lines (t.frame (Layout.physical y)) (Layout.lines y)) ∧
    C.residue φ ρ t.names (fun y : t.row => Block.contraction (t.frame (Layout.physical y))) ∧
    (∀ y : t.row, Block.lines (t.frame (Layout.physical y)) (Layout.lines y) ≠ 0 ↔
      ∀ i, (t.cs i).test y = true) ∧
    (∀ c l, (∑ j, Block.lines (t.frame c) j) ≠ 0 → (Block.clear (t.frame c) ↔ ∃ w, ∀ i, (t.bs i).test (Layout.labels c l w) = true))

theorem correct [Fintype σ] [Fintype K] {p m : ℕ} [CharP K p]
    (hp : ∀ a, Fintype.card (D a) < p) (hm : ∀ a, Fintype.card (D a) ≤ m+1)
    (h : t.Valid) : t.evaluate m = t.contraction := by
  obtain ⟨A,_,_,φ,ρ,C,hφ,v,cs,bs,l,a,s,q⟩ := h
  have hc : C.residue φ ρ t.names (fun y : t.row => Block.compute (t.frame (Layout.physical y))) :=
    by simpa only [Block.compute_correct] using a
  have g : ∀ c l, Block.compute (t.frame c) ≠ 0 ↔
      (∑ j, Block.lines (t.frame c) j) ≠ 0 ∧ ∃ w, ∀ i, (t.bs i).test (Layout.labels c l w) = true := by
    intro c label
    rw [Block.live_iff]
    by_cases h : (∑ j, Block.lines (t.frame c) j) ≠ 0
    · exact and_congr Iff.rfl (q c label h)
    · simp only [h,false_and]
  have r := Layout.evaluate_correct C φ ρ hφ hp v t.S.L hm t.z
    (a := Block.lines ∘ t.frame) (g := Block.compute ∘ t.frame) t.V.L.complete
    t.U.L.complete t.W.L.complete cs bs l hc s g
  exact r.trans (Finset.sum_congr rfl (fun _ _ => Block.compute_correct _))

end Separated

variable {X : Type} {σ : X → Type} {D : ∀ x, σ x → Type}
variable [∀ x t, Fintype (D x t)] [∀ x t, DecidableEq (D x t)]
variable {K : X → Type} [∀ x, Field (K x)]
variable {enc : X → Word} {e : Index K} {m : ℕ} {t : ∀ x, Separated (D x) (K x) d b}

structure LayoutData (enc : X → Word) {K : X → Type} [∀ x, Field (K x)]
    (e : Index K) (t : ∀ x, Separated (D x) (K x) d b) (m : ℕ) : Prop where
  physical : Catalogued enc (fun x => (t x).U.schema) m
  lines : Catalogued enc (fun x => (t x).V.schema) m
  auxiliary : Catalogued enc (fun x => (t x).W.schema) m
  defaultRow : Tape enc (fun x => (t x).S.row) (fun x => (t x).z)
  lineSupport : Constraints enc (fun x => (t x).S) (fun x => (t x).cs)
  cycleSupport : Constraints enc (fun x => (t x).S) (fun x => (t x).bs)
  block : Blocks enc (fun x => (t x).U) (fun x => (t x).V) e (fun x => (t x).frame)

theorem LayoutData.sum [∀ x, Fintype (K x)] [∀ x, DecidableEq (K x)] [∀ x, Fintype (σ x)]
    {p : X → ℕ} [∀ x, CharP (K x) (p x)] (h : LayoutData enc e t m)
    (k : e.RingOps false (fun _ => True) enc) (hd : ∀ x, d < p x)
    (hp : ∀ x a, Fintype.card (D x a) < p x) (hm : ∀ x a, Fintype.card (D x a) ≤ m+1) (hc : ∀ x, (t x).Valid) :
    e.Item false (fun _ => True) enc (fun x => (t x).contraction) := by
  exact (h.physical.solveLayout h.lines h.auxiliary k h.defaultRow h.lineSupport h.cycleSupport
    (F := fun x => (t x).frame) m (h.block.lineEntries k) (h.block.entries k hd)).cong
    (fun x => (t x).correct (hp x) (hm x) (hc x))

end Holant.Oracle
