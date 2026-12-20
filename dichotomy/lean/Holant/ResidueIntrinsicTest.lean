import Holant.ResidueIntrinsicRecovered
import Holant.MachineRegisteredBookNative
import Holant.MachineRegisteredTensor

/-! The physical test can be run with identity operators on the
retained positions that are already paired. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
open Channel.Filtration.ReplayOp
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J (coverExclusions D b M J R positive)) y}
  (book : NormalBook n)
local notation "W" => n.scan.Selection
local notation "f" => n.scan.r.updated n.scan.adjusted book.original
local notation "B" => n.placement.viewed

variable (v : Fin G.vertices) (a : Occupied (n.scan.Selection) (n.scan.r.updated n.scan.adjusted book.original) v)
  (T : Block (A:=n.scan.diagonal) (F:=n.placement.slots) («f»:=(n.scan.r.updated n.scan.adjusted book.original)) v a.val)

local notation "row₀" => ((W).Row v a.val)
local notation "U₀" => (fun i => (rowFrame n.placement.slots v a.val i).val)
local notation "ket₀" => (T.c • (W).ketAt f v a.val)

open Oracle.Chart Oracle.Chart.Transfer

local notation "charts₀" => (fun p => (n.placement.charts p).F)
open Quadratic Quadratic.Follows Pauli.Change.IntrinsicRow
local notation "basis₀" => siteBasis charts₀ n.restart.valid (n.scan.flat book.original).available v a.val
local notation "retained₀" => (W).retainedAt f v a.val

private theorem identity_line {Y L : Type} [Fintype Y] [Nonempty Y] [DecidableEq Y]
    [Fintype L] [AddCommGroup L] (P : Projective Y L) : P.OnLine 1 := by
  obtain ⟨u,eq⟩ := P.zero_line
  have nz : u ≠ 0 := fun z => P.nz 0 (eq.trans (by rw [z,zero_smul]))
  exact ⟨0,u⁻¹,by rw [eq,inv_smul_smul₀ nz]⟩

theorem tests_at {C : ∀ i,Channel.Op (row₀ i)} (E : ∀ i,Entry n.place (C i) (T.ready.Free i))
    (marked : ∀ i : retained₀,T.ready.Free i.val → ∀ A,
      (E i.val).Mark A → (basis₀ i).T.OnLine A) : IntrinsicRow.Tests E ket₀ := by
  intro P mark
  have nz : T.c ≠ 0 := fun z => T.nz (by rw [z,zero_smul]; rfl)
  rw [← Observation.dual_of_ready T.ready]
  apply scaled_test nz
  obtain ⟨r,hr⟩ := T.ready.anchor
  have away (i) (hi : i ∉ retained₀) : P i = 1 :=
    (mark i).2 (fun free => hi (((W).compatibleSet f v a.val T.ready).free i free))
  refine (full_product_test charts₀ n.restart.valid (n.scan.flat book.original).available v a.val
    T.ready.factors hr P away ?_).1
  intro i
  apply Projective.onLine_fixed (basis₀ i).T
  by_cases free : T.ready.Free i.val
  · exact marked i free _ (mark i.val)
  rw [(mark i.val).2 free]
  exact identity_line _

theorem untouched (h : ∀ i,row₀ i → n.place.Aˣ)
    (retained : ∀ i ∈ retained₀,∀ z,h i z = 1)
    {i : (W).Positions v} (free : T.ready.Free i) :
    diagonal (fun z => n.place.A.subtype (h i z).val) * U₀ i = U₀ i := by
  have mem := ((W).compatibleSet f v a.val T.ready).free i free
  simp only [retained i mem,Units.val_one,map_one,Matrix.diagonal_one,Matrix.one_mul]

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
