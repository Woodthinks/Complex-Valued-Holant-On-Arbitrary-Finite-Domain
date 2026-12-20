import Holant.MachineTerminalPortSectorRead
import Holant.MachineTerminalNativeProbe

/-! The local route menu reads primal pair columns with independent
sector choices for the physical ports of the visited vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Channel.Filtration.Data
open Matrix Physical Oracle Oracle.Book Oracle.Chart Oracle.Chart.Weyl Pauli.Change
open scoped Classical

variable {X D I : Type} [Fintype D] [Nonempty D] [Fintype I] [DecidableEq I]
  {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  {enc : X → Word} {S : X → Data D}
  {L : X → Type} [∀ x,Field (L x)] [∀ x,Algebra (S x).K (L x)]
  {f : Oracle.Index L} {b : ℕ} [NeZero b]
  {P : ∀ w : HeadRequest S,Fin b → Matrix D D (L w.1)}
  (F : SectorFrames ((wireIndex S).inspect enc) (f.pull Sigma.fst) P)
  (v : ∀ x,(S x).W) (q : ∀ x,(S x).I (v x) → Fin b)
  (word : ∀ x,Config A → (S x).I (v x) → Fin (Fintype.card D))

def terminalPortNativeKet (x : X) : Config A → L x :=
  fun z => terminalPortSectorTable F v q (fun x => word x z) x

omit [∀ i,Nonempty (A i)] in
theorem InputData.terminal_port_native_live (h : InputData enc S)
    (extension : Extension.Indexed enc (order S) f)
    (node : Read enc (fun x => (S x).nodes) v)
    (sector : Read enc (fun x => functions ((S x).pos (v x)) (fun _ => Book.fixed (Fin b))) q)
    (letters : ∀ z : Config A,Read enc (fun x => functions ((S x).pos (v x))
      (fun _ => Book.fixed (Fin (Fintype.card D)))) (fun x => word x z)) :
    Tests enc (fun x => terminalPortNativeKet F v q word x ≠ 0) := by
  have all : Tests enc (fun x => ∀ z,terminalPortNativeKet F v q word x z = 0) :=
    Known.all fun z => (h.read_terminal_port_sector F v q (fun x => word x z)
      extension node sector (letters z)).eq extension.field.zero
  exact all.not.iff fun x => by
    rw [← funext_iff]
    rfl

theorem InputData.read_terminal_port_native_pair (h : InputData enc S)
    (extension : Extension.Indexed enc (order S) f)
    (node : Read enc (fun x => (S x).nodes) v)
    (sector : Read enc (fun x => functions ((S x).pos (v x)) (fun _ => Book.fixed (Fin b))) q)
    (letters : ∀ z : Config A,Read enc (fun x => functions ((S x).pos (v x))
      (fun _ => Book.fixed (Fin (Fintype.card D)))) (fun x => word x z))
    (i j : I) (different : i ≠ j) (live : ∀ x,terminalPortNativeKet F v q word x ≠ 0) :
    ∃ z : X → PairRest (D := A) i j, Known false (fun _ => True) enc z ∧
      (∀ x,readPairColumn i j different (terminalPortNativeKet F v q word x) (z x) ≠ 0) ∧
      MatRead enc f (fun x => readPairColumn i j different (terminalPortNativeKet F v q word x) (z x)) :=
  read_live_pair_column i j different extension.field
    (fun z => h.read_terminal_port_sector F v q (fun x => word x z) extension node sector (letters z)) live

/-- The selected column is read from the independently chosen ports.
The projective comparison uses their common joint frame. -/
theorem InputData.read_terminal_port_native_pair_projective (h : InputData enc S)
    (extension : Extension.Indexed enc (order S) f)
    (node : Read enc (fun x => (S x).nodes) v)
    (sector : Read enc (fun x => functions ((S x).pos (v x)) (fun _ => Book.fixed (Fin b))) q)
    (letters : ∀ z : Config A,Read enc (fun x => functions ((S x).pos (v x))
      (fun _ => Book.fixed (Fin (Fintype.card D)))) (fun x => word x z))
    {Ω : X → Type} [∀ x,Field (Ω x)] (η : ∀ x,L x →+* Ω x)
    (i j : I) (different : i ≠ j) (live : ∀ x,terminalPortNativeKet F v q word x ≠ 0)
    (U : ∀ x t,Matrix (A t) (A t) (Ω x)) (g : ∀ x,Config A → Ω x)
    (B : ∀ x,Matrix (A i) (A j) (Ω x)) (base : X → Config A)
    (pivot : ∀ x,B x (base x i) (base x j) ≠ 0)
    (cut : ∀ x (u w : Config A), (∀ t,t ≠ i → t ≠ j → u t = w t) →
      g x u * B x (w i) (w j) = g x w * B x (u i) (u j))
    (table : ∀ x,∃ c : Ω x,(η x) ∘ terminalPortNativeKet F v q word x = c • (kron (U x) *ᵥ g x)) :
    ∃ z : X → PairRest (D := A) i j,Known false (fun _ => True) enc z ∧
      MatRead enc f (fun x => readPairColumn i j different (terminalPortNativeKet F v q word x) (z x)) ∧
      ∀ x,∃ c : Ω x,c ≠ 0 ∧
        (readPairColumn i j different (terminalPortNativeKet F v q word x) (z x)).map (η x) =
          c • (U x i * B x * (U x j)ᵀ) := by
  obtain ⟨z,hz,nonzero,read⟩ := h.read_terminal_port_native_pair F v q word extension node sector letters i j different live
  refine ⟨z,hz,read,fun x => ?_⟩
  have existsLive : readPairColumn i j different ((η x) ∘ terminalPortNativeKet F v q word x) (z x) ≠ 0 := by
    intro zero
    apply nonzero x
    ext a b
    apply (η x).injective
    exact (congrFun (congrFun zero a) b).trans (map_zero (η x)).symm
  exact selectedPairColumn_projective i j different (U x) (g x) _ (B x) (base x)
    (pivot x) (cut x) (table x) (z x) existsLive

theorem InputData.read_terminal_port_native_bond (h : InputData enc S)
    (extension : Extension.Indexed enc (order S) f)
    (node : Read enc (fun x => (S x).nodes) v)
    (sector : Read enc (fun x => functions ((S x).pos (v x)) (fun _ => Book.fixed (Fin b))) q)
    (letters : ∀ z : Config A,Read enc (fun x => functions ((S x).pos (v x))
      (fun _ => Book.fixed (Fin (Fintype.card D)))) (fun x => word x z))
    (i j : I) (different : i ≠ j) (align : A i ≃ A j)
    {P₀ : ∀ x,Matrix (A i) (A i) (L x)} (hp : MatRead enc f P₀) {pure : X → Prop}
    (bond : ∀ x,((P₀ x).trace ≠ 1 ∧ Oracle.Transfer.OneLine
      (Matrix.of (flattenPair i j different (f := terminalPortNativeKet F v q word) align x))) ↔ pure x) :
    Tests enc pure :=
  Oracle.Transfer.bond_test extension.field
    (flatten_pair_read i j different align
      (fun z => h.read_terminal_port_sector F v q (fun x => word x z) extension node sector (letters z)))
    hp bond

end Holant.Channel.Filtration.Data
