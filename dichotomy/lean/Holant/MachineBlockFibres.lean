import Holant.MachineBlockFamilies
import Holant.MachineRegisterPlaced

/-! Assemble the two entry routines from the same generated fibre.
An inactive fibre has a zero local table and contributes zero. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Blocks
open ClassicalSum Quadratic.Mixed.WeylNetwork Chart
open scoped Classical
attribute [local instance] tupleSort Holant.ClassicalSum.Family.tupleEq

variable {X : Type} {enc : X → Word} {σ : X → Type} {D : ∀ x, σ x → Type}
  [∀ x t, Fintype (D x t)] [∀ x t, DecidableEq (D x t)]
  {U V : ∀ x, Sorted (D x)} {K L Ω : X → Type}
  [∀ x, Field (K x)] [∀ x, Field (L x)] [∀ x, Field (Ω x)]
  [∀ x, Algebra (K x) (L x)] [∀ x, Algebra (K x) (Ω x)]
  {f : Index L} {p : X → ℕ} [∀ x, CharP (L x) (p x)] {d w b : ℕ}

variable (R : ∀ q : Query U, Fibre (K q.1))

def occupied (q : Query U) := ∀ i, ∃ z, Channel.Filtration.Rigid.Pieces.head ((R q).data i) z ≠ 0

variable {R} {c : ∀ a : Active U (occupied R),
  (R a.val).Valid d w (Ω a.val.1)} {θ : ∀ x, L x →ₐ[K x] Ω x} {hp : ∀ x, d < p x}
  {P : ∀ a : Active U (occupied R), Fibre.Placed (c a) (θ a.val.1) (hp a.val.1)}

theorem sharedFibres (hact : Tests (queryCode U enc) (occupied R))
    (data : Fibre.Generated (activeCode U (occupied R) enc) (f.pull (origin U (occupied R))) P)
    (ops : f.RingOps false (fun _ => True) enc)
    (N : ∀ a, (P a).A.register.Naming (Tuple (D a.val.1) (V a.val.1).sort) d b)
    (labels : ∀ {Y : Type} {code : Y → Word} (t : Y → Active U (occupied R))
      (l : ∀ y, Tuple (D (t y).val.1) (V (t y).val.1).sort),
      Computes code (fun y => activeCode U (occupied R) enc (t y)) →
      Tape code (fun y => (V (t y).val.1).schema.row) l →
      Register.Decode code (f.pull (fun y => (t y).val.1))
        (fun y => (P (t y)).A.register) (fun y => (P (t y)).A.letters) (fun y => N (t y)) l) :
    let B := frame U V (occupied R) (fun a => (P a).block (N a))
    Blocks enc U V f B ∧ ∀ x q,
      Block.contraction (B x q) = algebraMap (K x) (L x) (R ⟨x,q⟩).value := by
  dsimp only
  have hread : Computes (activeCode U (occupied R) enc) (fun a => enc a.val.1) :=
    .first _ _
  refine ⟨ofActive U V (occupied R) hact (data.data (ops.read _ hread) N labels),?_⟩
  intro x q
  by_cases h : occupied R ⟨x,q⟩
  · rw [frame, dite_eq_left h]
    exact (P ⟨⟨x,q⟩,h⟩).result (N ⟨⟨x,q⟩,h⟩)
  · obtain ⟨v,hv⟩ := not_forall.mp h
    have h0 := Fibre.value_zero_of_inactive v (fun z => not_not.mp (fun hz => hv ⟨z,hz⟩))
    rw [frame, dite_eq_right h, h0, map_zero]
    rfl

theorem ofFibres (hact : Tests (queryCode U enc) (occupied R))
    (data : Fibre.Generated (activeCode U (occupied R) enc) (f.pull (origin U (occupied R))) P)
    (ops : f.RingOps false (fun _ => True) enc)
    (N : ∀ a, (P a).A.register.Naming (Tuple (D a.val.1) (V a.val.1).sort) d b)
    (labels : ∀ {Y : Type} {code : Y → Word} (t : Y → Active U (occupied R))
      (l : ∀ y, Tuple (D (t y).val.1) (V (t y).val.1).sort),
      Computes code (fun y => activeCode U (occupied R) enc (t y)) →
      Tape code (fun y => (V (t y).val.1).schema.row) l →
      Register.Decode code (f.pull (fun y => (t y).val.1))
        (fun y => (P (t y)).A.register) (fun y => (P (t y)).A.letters) (fun y => N (t y)) l) :
    ∃ (B : ∀ x, Tuple (D x) (U x).sort → Option (Block (Tuple (D x) (V x).sort) (L x) d b)),
      Blocks enc U V f B ∧ ∀ x q,
      Block.contraction (B x q) = algebraMap (K x) (L x) (R ⟨x,q⟩).value := by
  exact ⟨_,sharedFibres (V := V) hact data ops N labels⟩

/- A support test on the occupied fibres extends by zero using the very
same frame that computes the contraction. -/
omit [(x : X) → (t : σ x) → Fintype (D x t)] [(x : X) → (t : σ x) → DecidableEq (D x t)] in
theorem frame_support {A : Query U → Prop} [∀ x, DecidableEq (L x)]
    (build : ∀ a : Active U A, Block (Tuple (D a.val.1) (V a.val.1).sort) (L a.val.1) d b)
    (test : ∀ x, Tuple (D x) (U x).sort → Tuple (D x) (V x).sort → Prop)
    (inside : ∀ a l, Block.lines (some (build a)) l ≠ 0 ↔ test a.val.1 a.val.2 l)
    (outside : ∀ x q l, test x q l → A ⟨x,q⟩) (x : X) (q l) :
    Block.lines (frame U V A build x q) l ≠ 0 ↔ test x q l := by
  by_cases h : A ⟨x,q⟩
  · rw [frame, dite_eq_left h]
    exact inside ⟨⟨x,q⟩,h⟩ l
  · simp [frame,h,Block.lines,mt (outside x q l) h]

omit [(x : X) → (t : σ x) → DecidableEq (D x t)] in
theorem frame_clear {A : Query U → Prop} [∀ x, DecidableEq (L x)]
    (build : ∀ a : Active U A, Block (Tuple (D a.val.1) (V a.val.1).sort) (L a.val.1) d b)
    (accepts : ∀ x, Tuple (D x) (U x).sort → Prop)
    (inside : ∀ a, (∑ l,Block.lines (some (build a)) l) ≠ 0 →
      (Block.clear (some (build a)) ↔ accepts a.val.1 a.val.2)) (x : X) (q)
    (live : (∑ l,Block.lines (frame U V A build x q) l) ≠ 0) :
    Block.clear (frame U V A build x q) ↔ accepts x q := by
  by_cases h : A ⟨x,q⟩
  · rw [frame, dite_eq_left h] at live ⊢
    exact inside ⟨⟨x,q⟩,h⟩ live
  · simp [frame,h,Block.lines] at live

end Holant.Oracle.Blocks
