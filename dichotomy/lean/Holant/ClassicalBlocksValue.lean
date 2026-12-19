import Holant.ClassicalWalk
import Holant.QuadraticFrame

/-!
# Good-prime evaluation of separated physical blocks

For a physical choice the nonzero reference scalar multiplies the
registered contraction and the actual traces of the pure cycles.
The line sum controls support only. The second pass evaluates the ket
including its phase by the quadratic solver. No dual, valuation,
support operation or complex representative is an argument of the
evaluation routine.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Quadratic.Mixed
open Holant.ClassicalSum.Cycle
open Learning (Catalog)

attribute [local instance] tupleSort Family.tupleEq

structure Block (L K : Type) [Field K] (d b : ℕ) where
  registered : Frame L K d b
  reference : K
  live : reference ≠ 0
  cycles : List (Walk K)

namespace Block

variable {L K : Type} [Field K] {d b : ℕ}

def contraction : Option (Block L K d b) → K
  | none => 0
  | some B => B.reference * B.registered.contraction * (B.cycles.map Walk.contraction).prod

def clear : Option (Block L K d b) → Prop
  | none => True
  | some B => ∀ w ∈ B.cycles, w.value ≠ 0

variable [DecidableEq K]

def lines : Option (Block L K d b) → L → K
  | none => fun _ => 0
  | some B => B.registered.line

def compute : Option (Block L K d b) → K
  | none => 0
  | some B => B.reference * B.registered.compute * Walk.product B.cycles

theorem compute_correct (B : Option (Block L K d b)) : compute B = contraction B := by
  cases B with
  | none => rfl
  | some B => rw [compute,Frame.compute_correct,Walk.product_correct,contraction]

theorem live_iff [Fintype L] (B : Option (Block L K d b)) :
    compute B ≠ 0 ↔ (∑ l, lines B l) ≠ 0 ∧ clear B := by
  cases B with
  | none => simp [compute,lines]
  | some B =>
    simp only [compute,lines,clear,Frame.line_detects,Frame.compute_correct,
      mul_ne_zero_iff,and_iff_right B.live,Walk.product_live]

end Block

namespace Layout

variable {σ I J H A K : Type} {D : σ → Type}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype H] [DecidableEq H]
  [∀ t, Fintype (D t)] [∀ t, DecidableEq (D t)] [Field K] [DecidableEq K]
  {s : I → σ} {t : J → σ} {u : H → σ} {n r d b : ℕ}

def solve (L : Catalog (D ∘ sorts s t u)) (width : ℕ) (z : States D s t u)
    (cs : Fin n → Constraint (D ∘ sorts s t u))
    (bs : Fin r → Constraint (D ∘ sorts s t u))
    (frame : Tuple D s → Option (Block (Tuple D t) K d b))
    (wl : List J) (al : List H) (bl : List I) : K :=
  evaluate L width z cs (Block.lines ∘ frame) wl bs al (Block.compute ∘ frame) bl

variable [CommRing A] [IsDomain A] [Fintype K] [Fintype σ] {p : ℕ} [CharP K p]

/-- Both scalar tables are reductions of available integral tables.
The local line tests and cycle tests are supplied with bounded-label
descriptions. Auxiliary witnesses are used only for cycle feasibility. -/
theorem solve_correct (C : Family D) (φ : A →+* ℂ) (ρ : A →+* K)
    (hφ : Function.Injective φ) (hp : ∀ a, Fintype.card (D a) < p) (ν : RowTestSupply ρ)
    (L : Catalog (D ∘ sorts s t u)) {width : ℕ}
    (hd : ∀ a, Fintype.card (D a) ≤ width+1) (z : States D s t u)
    {cs : Fin n → Constraint (D ∘ sorts s t u)}
    {bs : Fin r → Constraint (D ∘ sorts s t u)}
    (frame : Tuple D s → Option (Block (Tuple D t) K d b))
    {wl : List J} {bl : List I} {al : List H}
    (hw : ∀ i, i ∈ wl) (hb : ∀ i, i ∈ bl) (ha : ∀ i, i ∈ al)
    (hcs : ∀ i, C.Valid φ ρ (sorts s t u) (cs i))
    (hbs : ∀ i, C.Valid φ ρ (sorts s t u) (bs i))
    (hf : C.residue φ ρ (sorts s t u) (fun y => Block.lines (frame (physical y)) (lines y)))
    (hg : C.residue φ ρ (sorts s t u) (fun y => Block.contraction (frame (physical y))))
    (hs : ∀ y, Block.lines (frame (physical y)) (lines y) ≠ 0 ↔ ∀ i, (cs i).test y = true)
    (he : ∀ c l, Block.clear (frame c) ↔ ∃ w, ∀ i, (bs i).test (labels c l w) = true) :
    solve L width z cs bs frame wl al bl = ∑ c, Block.contraction (frame c) := by
  have hc : C.residue φ ρ (sorts s t u) (fun y => Block.compute (frame (physical y))) := by
    simp only [Block.compute_correct]
    exact hg
  have hr := evaluate_correct C φ ρ hφ hp ν L hd z
    (a := Block.lines ∘ frame) (g := Block.compute ∘ frame) hw hb ha hcs hbs hf hc hs
    (fun c l => (Block.live_iff (frame c)).trans (and_congr Iff.rfl (he c l)))
  exact hr.trans (Finset.sum_congr rfl (fun _ _ => Block.compute_correct _))

end Layout

end Holant.ClassicalSum

