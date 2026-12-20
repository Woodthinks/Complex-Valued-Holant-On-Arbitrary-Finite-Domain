import Holant.ExplicitApplication
import Holant.SharedTheorem
import Holant.ScalarCoverVertexPaired
import Holant.ScalarCoverNativeReducedFactor
import Holant.ScalarCoverNativeLine
import Holant.ScalarCoverProbeBook

/-! A native lift acts on the retained register with precisely the
eigenvalue with which it acts on the occupied book row. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 500000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook.NativeSector
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart Many.Local
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change Slot.Array
open Oracle.Chart Oracle.Chart.Transfer
open scoped Classical

-- Specialize a dependent family without reconstructing each matrix type.
private def vertexMatrices {U : Type} {I : U → Type} {A : (Σ u,I u) → Type}
    (m : ∀ p,A p) (u : U) (i : I u) : A ⟨u,i⟩ := m ⟨u,i⟩

open Oracle.Chart.Weyl in
private theorem reduce_paired_eigenvalue {I K : Type} [Fintype I] [DecidableEq I] [Field K]
    {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Nonempty (D i)]
    {f : Config D → ℂ} {h : Ready f} {s : Finset I} (ν : Place K) (r : h.Retained s)
    (source : Config D → ν.A) (reg : Slice D s → ν.A)
    (P : ∀ j : h.LeftOut s,Matrix (D j.val.val.1) (D j.val.val.2) ν.A)
    (factor : ∀ z,ν.reduce (source z) = ν.reduce (reg (fun i => z i.val)) *
      ∏ j : h.LeftOut s,ν.reduce (P j (z j.val.val.1) (z j.val.val.2)))
    (dual : Config D → ν.A) (mass : ν.reduce (dual ⬝ᵥ source) ≠ 0)
    (U : ∀ i,Matrix (D i) (D i) ν.A) (idle : ∀ i,i ∉ s → U i = 1) (c : K) :
    (liftedTensor U).map ν.reduce *ᵥ (ν.reduce ∘ source) = c • (ν.reduce ∘ source) ↔
      Weyl.kron (fun i : s => (U i.val).map ν.reduce) *ᵥ (ν.reduce ∘ reg) = c • (ν.reduce ∘ reg) := by
  have nz : ν.reduce ∘ source ≠ 0 := by
    intro zero
    rw [Quadratic.Follows.read,zero,dotProduct_zero] at mass
    exact mass rfl
  rw [liftedTensor_reduce (ν:=ν)]
  refine Ready.Retained.paired_eigenvalue r (fun i => (U i).map ν.reduce) ?_
    (ν.reduce ∘ source) (ν.reduce ∘ reg) ν.reduce P factor nz c
  intro i off
  simp [idle i off]

open Channel.Filtration.ReplayOp Oracle.Chart.Weyl
open Pauli.Sites.Selection.Plan.Viewed.Book

section Recorded

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J E) y}
  (book : NormalBook n)
  (x : Unit → ∀ v,Occupied n.scan.Selection (n.scan.r.updated n.scan.adjusted book.original) v)
  (T : ∀ u,CoverBlock (A:=n.scan.diagonal) (F:=n.placement.slots) x u)
  (rows : IntegralRows n.place book.table x T)
  (u : Unit × Fin G.vertices)

local notation "regPos" => n.scan.Selection.Positions u.2
local notation "regRow" => n.scan.Selection.Row u.2 (x u.1 u.2).val
local notation "regKeep" => retained x u

-- The factorization only needs the recorded rows and the nonzero pairing.
set_option backward.isDefEq.respectTransparency true in
shared_theorem recorded_eigenvalue :=
  apply_raw% (@reduce_paired_eigenvalue) (regPos) k
    (inferInstance : Fintype (regPos)) (inferInstance : DecidableEq (regPos))
    (inferInstance : Field k) (regRow)
    (inferInstance : ∀ i,Fintype ((regRow) i))
    (inferInstance : ∀ i,DecidableEq ((regRow) i))
    (inferInstance : ∀ i,Nonempty ((regRow) i))
    ((T u).c • n.scan.Selection.ketAt (n.scan.r.updated n.scan.adjusted book.original)
      u.2 (x u.1 u.2).val) (T u).ready (regKeep) n.place
    (n.scan.Selection.compatibleSet (n.scan.r.updated n.scan.adjusted book.original)
      u.2 (x u.1 u.2).val (c := (T u).c) (T u).ready)
    (book.bookLift u.2 (x u.1 u.2)) (rows.val.reg u)
    (vertexMatrices rows.val.pure u)
    (book.native_reduced_factor x T rows u)

end Recorded

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period} {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J (coverExclusions D b M J R positive)) y}
  {book : NormalBook n} {edge : Fin G.edges → Equiv.Perm Unit}
  {q : ∀ e,n.scan.Selection.J (headAt (Many.ends G) e)}
  (s : book.NativeSector edge q)

open Channel.Filtration.ReplayOp Oracle.Chart.Weyl
open Pauli.Sites.Selection.Plan.Viewed.Book

variable (u : Unit × Fin G.vertices)
local notation "W" => n.scan.Selection
local notation "a₀" => (s.occupation u.1 u.2)
local notation "keep₀" => (retained s.occupation u)

local notation "row₀" => (W).Row u.2 (a₀).val

-- The two eigenvalue equations use the reduced book lift and
-- the reduced retained row, with the same scalar c on both sides.
set_option backward.isDefEq.respectTransparency true in
shared_theorem native_eigenvalue :=
  apply_raw% (recorded_eigenvalue book) s.occupation s.blocks s.entries u
    (book.starBookLift u.2 (a₀)) (book.probe_norm u.2 (a₀))

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook.NativeSector
