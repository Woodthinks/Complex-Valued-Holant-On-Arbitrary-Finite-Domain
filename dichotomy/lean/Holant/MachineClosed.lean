import Holant.MachineGraph
import Holant.PackedContraction
import Holant.MachineFieldTransfer

/-!
# Reducing the bit problem to closed representatives

The hypothesis on the contracted tensor concerns the finite-field closed
orbit. Its representative, the change of support and any associated LP
solutions are computed from the graph. They are not supplied as advice.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Modular
open Integral Channel.Filtration Book
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}
variable (T : Model F) {L : Type} [Field L] (ρ : AdjoinRoot T.poly →+* L) (G : Instance F)

abbrev ports (H : Instance F) (v : Fin H.vertices) := Fin (F.degree (H.graph.label v))

def entries : Physical.Input L D (ports G) :=
  fun v t => ρ (T.table (G.graph.label v) t)

def packed := Physical.pack (Many.ends G) (entries T ρ G)

omit [Nonempty D] in
theorem contract_input : Packed.contract (packed T ρ G) = network T ρ G := by
  unfold Packed.contract packed network Wiring.eval
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold Physical.pack Wiring.term
  refine Finset.prod_congr rfl fun v _ => ?_
  change ρ (T.table _ _) = ρ (T.table _ _)
  apply congrArg
  apply congrArg
  funext i
  change x ((Equiv.sumEmpty _ _) (G.graph.pin ⟨v,i⟩)).1 =
    Sum.elim (fun p : Fin G.edges × Bool => x p.1) Empty.elim (G.graph.pin ⟨v,i⟩)
  rcases G.graph.pin ⟨v,i⟩ with p|b
  · rfl
  · exact b.elim

structure Reduced (t : Physical.Input L D (ports G)) : Prop where
  below : Packed.Below (packed T ρ G) (Physical.pack (Many.ends G) t)
  closed : Packed.Closed (Physical.pack (Many.ends G) t)

omit [Nonempty D] in
theorem Reduced.exact {t : Physical.Input L D (ports G)} (h : Reduced T ρ G t) :
    Packed.contract (Physical.pack (Many.ends G) t) = network T ρ G :=
  (Packed.Below.contract_eq h.below).trans (contract_input T ρ G)

omit [Nonempty D] in
theorem Reduced.compare {t t' : Physical.Input L D (ports G)}
    (h : Reduced T ρ G t) (h' : Reduced T ρ G t') :
    Packed.Orbit (Physical.pack (Many.ends G) t) (Physical.pack (Many.ends G) t') :=
  Packed.unique h.below h'.below h.closed h'.closed

variable (good : Instance F → ℕ → Prop)

/-- It suffices to contract the *computed*, closed local tables. -/
def OnClosed : Prop :=
  ∀ {X : Type} (enc : X → Word) (H : X → Instance F) (p : X → ℕ) (K : X → Type)
    [∀ x, Fact (p x).Prime] [∀ x, Field (K x)] [∀ x, Fintype (K x)]
    [∀ x, DecidableEq (K x)] [∀ x, CharP (K x) (p x)]
    (φ : ∀ x, AdjoinRoot T.poly →+* K x) (e : Oracle.Index K) (i : D)
    (z : ∀ x, (start T (φ x) (e.slot x) i (H x)).State),
    Computes enc (fun x => Encoding.input (H x)) → Counts enc p →
    Data.InputData enc (fun x => (start T (φ x) (e.slot x) i (H x)).loadState (z x)) →
    (∀ x, 0 < (H x).vertices) → (∀ x, good (H x) (p x)) →
    (∀ x, Reduced T (φ x) (H x) (z x).2) →
    e.Val enc (fun x => Packed.contract (Physical.pack (Many.ends (H x)) (z x).2))

def wireEq (H : Instance F) : DecidableEq (Fin H.edges) := inferInstance

variable {T good} (s : LP.Solver)
include s

set_option maxHeartbeats 650000 in
theorem OnClosed.uniform (h : OnClosed T good) : Uniform T good := by
  intro X enc H p K prime fld ft de char φ e hi hp ho he hn hg
  let i := Classical.choice ‹Nonempty D›
  let S := fun x => start T (φ x) (e.slot x) i (H x)
  let : ∀ x, DecidableEq (S x).C := fun x => wireEq (H x)
  have u : Data.InputData enc S := given T i hi ho he
  let z := fun x => (S x).result s
  have hr (x) : Reduced T (φ x) (H x) (z x).2 := by
    have r := (S x).closed s (Physical.initial (S x).pin (S x).table i)
    exact ⟨r.1,r.2⟩
  exact (h enc H p K φ e i z hi hp (u.output s) hn hg hr).cong
    fun x => (hr x).exact

theorem OnClosed.easy (h : OnClosed T good) (hs : Sparse good) : Easy F :=
  Uniform.easy (OnClosed.uniform s h) hs

end Holant.Oracle.Modular
