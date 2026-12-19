import Holant.MachineTerminalRetainedSlice
import Holant.PackedTerminalFibreRead
import Holant.MachineTransitionPrimal
import Holant.MachineTransitionPrimalRank

/-! Read the coefficient of a pure pair from the terminal tensor of
the actual input. The same selected column serves registered and
unregistered pairs. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Oracle.Chart.Weyl

open Matrix Pauli.Change
open scoped Classical

variable {X I : Type} [Fintype I] [DecidableEq I] {A : I → Type}
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] {enc : X → Word}
  {K : X → Type} [∀ x, Field (K x)] {e : Oracle.Index K}
  (i j : I) (different : i ≠ j)
  {f : ∀ x, Config A → K x}

omit [(i : I) → Fintype (A i)] [(x : X) → Field (K x)] in
theorem readPairColumn_read (h : Chart.Read enc e f) (z : PairRest (D := A) i j) :
    MatRead enc e (fun x => readPairColumn i j different (f x) z) :=
  fun a b => h ((pairWord (D := A) i j different).symm ((a,b),z))

def flattenPair (align : A i ≃ A j) (x : X) (row : A i × A i) (col : PairRest (D := A) i j) : K x :=
  f x ((pairWord (D := A) i j different).symm ((row.1,align row.2),col))

omit [(i : I) → Fintype (A i)] [(x : X) → Field (K x)] in
theorem flatten_pair_read (align : A i ≃ A j) (h : Chart.Read enc e f) :
    MatRead enc e (fun x => Matrix.of (flattenPair i j different (f := f) align x)) :=
  fun a z => h ((pairWord (D := A) i j different).symm ((a.1,align a.2),z))

theorem read_live_pair_column (ops : e.RingOps false (fun _ => True) enc) (h : Chart.Read enc e f)
    (live : ∀ x, f x ≠ 0) :
    ∃ (z : X → PairRest (D := A) i j), Known false (fun _ => True) enc z ∧
      (∀ x, readPairColumn i j different (f x) (z x) ≠ 0) ∧
      MatRead enc e (fun x => readPairColumn i j different (f x) (z x)) := by
  have existsColumn (x : X) : ∃ z : PairRest (D := A) i j, readPairColumn i j different (f x) z ≠ 0 := by
    by_contra! dead
    apply live x
    funext y
    obtain ⟨⟨⟨a,b⟩,z⟩,rfl⟩ := (pairWord (D := A) i j different).symm.surjective y
    exact congrArg (fun M : Matrix (A i) (A j) (K x) => M a b) (dead z)
  let read := readPairColumn_read i j different h
  obtain ⟨z,hz,liveZ⟩ := Known.witness (fun x z => readPairColumn i j different (f x) z ≠ 0)
    (fun z => ((read z).eq (MatRead.zero ops _ _)).not) existsColumn
  refine ⟨z,hz,liveZ,fun a b => ?_⟩
  exact hz.branch (fun q x => Encoding.unary (e.slot x (readPairColumn i j different (f x) q a b)).val)
    (fun q => read q a b)

end Holant.Oracle.Chart.Weyl

namespace Holant.Channel.Filtration.Data

open Matrix Oracle Oracle.Book Oracle.Chart Oracle.Chart.Weyl Pauli.Change Physical
open scoped Classical

variable {X D I : Type} [Fintype D] [Nonempty D] [Fintype I] [DecidableEq I]
  {A : I → Type} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  {enc : X → Word} {S : X → Data D}
  {L : X → Type} [∀ x, Field (L x)] [∀ x, Algebra (S x).K (L x)]
  {e : Oracle.Index L} {b : ℕ} [NeZero b]
  {P : ∀ w : HeadRequest S, Fin b → Matrix D D (L w.1)}
  (F : SectorFrames ((wireIndex S).inspect enc) (e.pull Sigma.fst) P)
  {q : ∀ x,(S x).C → Fin b} (v : ∀ x,(S x).W)


def terminalNativeKet (word : ∀ x, Config A → ∀ i, sectorCoordinate F x (edge (S x).pin (v x) i) (q x (edge (S x).pin (v x) i))) (x : X) : Config A → L x :=
  fun z => (S x).terminalSectorTable (algebraMap (S x).K (L x)) (fun eg => F.U ⟨x,eg⟩)
    (fun eg => F.V ⟨x,eg⟩) (q x) (v x) (word x z)

variable (word : ∀ x, Config A → ∀ i, sectorCoordinate F x (edge (S x).pin (v x) i) (q x (edge (S x).pin (v x) i)))

theorem InputData.read_terminal_native_pair (h : InputData enc S)
    (extension : Extension.Indexed enc (order S) e)
    (sector : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin b))) q)
    (node : Read enc (fun x => (S x).nodes) v)
    (letters : ∀ z : Config A,
      Read enc (fun x => functions ((S x).pos (v x)) (fun _ => Book.fixed (Fin (Fintype.card D))))
        (fun x i => F.padLetter ⟨x,edge (S x).pin (v x) i⟩ (q x (edge (S x).pin (v x) i)) (word x z i)))
    (i j : I) (different : i ≠ j) (live : ∀ x, terminalNativeKet F v word x ≠ 0) :
    ∃ z : X → PairRest (D := A) i j, Known false (fun _ => True) enc z ∧
      (∀ x, readPairColumn i j different (terminalNativeKet F v word x) (z x) ≠ 0) ∧
      MatRead enc e (fun x => readPairColumn i j different (terminalNativeKet F v word x) (z x)) :=
  read_live_pair_column i j different extension.field
    (fun z => h.read_terminal_sector_table F extension sector node (letters z)) live

/-- The overfield comparison certifies the coefficient read by the same
input program. Its local scalar may depend on the chosen completion. -/
theorem InputData.read_terminal_native_pair_projective (h : InputData enc S)
    (extension : Extension.Indexed enc (order S) e)
    (sector : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin b))) q)
    (node : Read enc (fun x => (S x).nodes) v)
    (letters : ∀ z : Config A,
      Read enc (fun x => functions ((S x).pos (v x)) (fun _ => Book.fixed (Fin (Fintype.card D))))
        (fun x i => F.padLetter ⟨x,edge (S x).pin (v x) i⟩ (q x (edge (S x).pin (v x) i)) (word x z i)))
    {Ω : X → Type} [∀ x, Field (Ω x)] (η : ∀ x,L x →+* Ω x)
    (i j : I) (different : i ≠ j) (live : ∀ x, terminalNativeKet F v word x ≠ 0)
    (U : ∀ x l, Matrix (A l) (A l) (Ω x)) (f : ∀ x, Config A → Ω x)
    (B : ∀ x,Matrix (A i) (A j) (Ω x)) (base : X → Config A)
    (pivot : ∀ x,B x (base x i) (base x j) ≠ 0)
    (cut : ∀ x (u w : Config A), (∀ t, t ≠ i → t ≠ j → u t = w t) →
      f x u * B x (w i) (w j) = f x w * B x (u i) (u j))
    (table : ∀ x, ∃ c : Ω x, (η x) ∘ terminalNativeKet F v word x = c • (kron (U x) *ᵥ f x)) :
    ∃ z : X → PairRest (D := A) i j, Known false (fun _ => True) enc z ∧
      MatRead enc e (fun x => readPairColumn i j different (terminalNativeKet F v word x) (z x)) ∧
      ∀ x, ∃ c : Ω x, c ≠ 0 ∧ (readPairColumn i j different (terminalNativeKet F v word x) (z x)).map (η x) =
        c • (U x i * B x * (U x j)ᵀ) := by
  obtain ⟨z,hz,nonzero,read⟩ := h.read_terminal_native_pair F v word extension sector node letters i j different live
  refine ⟨z,hz,read,fun x => ?_⟩
  have existsLive : readPairColumn i j different ((η x) ∘ terminalNativeKet F v word x) (z x) ≠ 0 := by
    intro zero
    apply nonzero x
    ext a b
    apply (η x).injective
    exact (congrFun (congrFun zero a) b).trans (map_zero (η x)).symm
  exact selectedPairColumn_projective i j different (U x) (f x) _ (B x) (base x)
    (pivot x) (cut x) (table x) (z x) existsLive

theorem InputData.read_terminal_native_bond (h : InputData enc S)
    (extension : Extension.Indexed enc (order S) e)
    (sector : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin b))) q)
    (node : Read enc (fun x => (S x).nodes) v)
    (letters : ∀ z : Config A,
      Read enc (fun x => functions ((S x).pos (v x)) (fun _ => Book.fixed (Fin (Fintype.card D))))
        (fun x i => F.padLetter ⟨x,edge (S x).pin (v x) i⟩ (q x (edge (S x).pin (v x) i)) (word x z i)))
    (i j : I) (different : i ≠ j) (align : A i ≃ A j)
    {P₀ : ∀ x,Matrix (A i) (A i) (L x)} (hp : MatRead enc e P₀) {pure : X → Prop}
    (bond : ∀ x, ((P₀ x).trace ≠ 1 ∧ Oracle.Transfer.OneLine
      (Matrix.of (flattenPair i j different (f := terminalNativeKet F v word) align x))) ↔ pure x) :
    Tests enc pure :=
  Oracle.Transfer.bond_test extension.field
    (flatten_pair_read i j different align (fun z => h.read_terminal_sector_table F extension sector node (letters z)))
    hp bond

end Holant.Channel.Filtration.Data
