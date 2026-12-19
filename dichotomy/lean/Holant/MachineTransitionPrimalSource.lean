import Holant.MachineTransitionPrimalRank
import Holant.MachineActiveImage
import Holant.MachineWeylTensor

/-! The pair flattening consumes the computed local table. Bounded
coordinates give a fixed space of rows, regardless of the original
position names or the frame shapes occurring at the vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Channel.Filtration.Data
open Oracle Oracle.Book Oracle.Chart

variable {X D : Type} [Fintype D] {enc : X → Word} {S : X → Data D} {n : ℕ}

def paddedKet (d : Data D) (v : d.W) (bound : Fintype.card (d.I v) ≤ n) (a : Fin n → D) : d.K :=
  d.table v (a ∘ d.portIndex v bound)

/-- Read an actual computed vertex table in fixed arity coordinates.
Only the port roster determines which padded coordinates are used. -/
theorem InputData.padded_ket [NeZero n] (h : InputData enc S) {v : ∀ x, (S x).W}
    (hv : Read enc (fun x => (S x).nodes) v)
    (bound : ∀ x, Fintype.card ((S x).I (v x)) ≤ n) :
    Chart.Read enc (order S) (fun x => (S x).paddedKet (v x) (bound x)) := by
  intro a
  have ports := h.pos id v (.identity _) hv
  have reads : Read enc (fun x => (S x).localTable (v x))
      (fun x => a ∘ (S x).portIndex (v x) (bound x)) := by
    apply Book.tabulate ports
    intro Y code r j hr hj
    have ord := Book.listed (ports.read r hr) hj
    exact Book.fixed_read ((Unary.asFin (b := n) (f := fun y =>
      (S (r y)).portIndex (v (r y)) (bound (r y)) (j y)) ord).map a)
  exact h.entries id v _ (.identity _) hv reads

end Holant.Channel.Filtration.Data

namespace Holant.Oracle.Transfer
open Matrix Chart

variable {X U V A B : Type} [Fintype U] {enc : X → Word} {L : X → Type} {e : Index L}
  [∀ x, Field (L x)] (g : e.RingOps false (fun _ => True) enc)
  {f : ∀ x, U → L x} {T : ∀ x, Matrix V U (L x)}

include g in
theorem compact_ket_read (hf : Chart.Read enc e f) (ht : MatRead enc e T) :
    Chart.Read enc e (fun x => T x *ᵥ f x) :=
  fun i => g.sum_fixed (fun j => g.mul (ht i j) (hf j))

def exposePair (coord : X → (A × A) × B → V) (f : ∀ x, V → L x) (x : X) :
    Matrix (A × A) B (L x) :=
  Matrix.of fun ij b => f x (coord x (ij,b))

omit [Fintype U] [∀ x, Field (L x)] in
theorem expose_pair_read (coord : X → (A × A) × B → V) {f : ∀ x, V → L x}
    (hf : Chart.Read enc e f) (hc : ∀ t, Tests enc (fun x => coord x t)) :
    MatRead enc e (exposePair coord f) :=
  fun i j => (hc (i,j)).branch (fun a x => Encoding.unary (e.slot x (f x a)).val) hf

include g in
theorem compact_pair_read (coord : X → (A × A) × B → V)
    (hf : Chart.Read enc e f) (ht : MatRead enc e T)
    (hc : ∀ t, Tests enc (fun x => coord x t)) :
    MatRead enc e (exposePair coord (fun x => T x *ᵥ f x)) :=
  expose_pair_read coord (compact_ket_read g hf ht) hc

variable {I : Type} [Fintype I] {D E : I → Type}

include g in
theorem product_frame_read {V : ∀ x i, Matrix (E i) (D i) (L x)}
    (hV : ∀ i, MatRead enc e (fun x => V x i)) :
    MatRead enc e (fun x => Chart.Weyl.kron (V x)) :=
  fun i j => g.prod_fixed (fun t => hV t (i t) (j t))

include g in
theorem product_pair_read [DecidableEq I] [∀ i, Fintype (D i)]
    (coord : X → (A × A) × B → ∀ i, E i)
    {f : ∀ x, (∀ i, D i) → L x} {V : ∀ x i, Matrix (E i) (D i) (L x)}
    (hf : Chart.Read enc e f) (hV : ∀ i, MatRead enc e (fun x => V x i))
    (hc : ∀ t, Tests enc (fun x => coord x t)) :
    MatRead enc e (exposePair coord (fun x => Chart.Weyl.kron (V x) *ᵥ f x)) :=
  compact_pair_read g coord hf (product_frame_read g hV) hc

/-- A rank-one separation of the computed branch gives the precise
column certificate used by the pure-step algorithm. -/
theorem expose_pair_columns (coord : X → (A × A) × B → V) {f : ∀ x, V → L x}
    (x : X) {M : Matrix A A (L x)} {c : B → L x}
    (live : ∃ b, c b ≠ 0)
    (sep : ∀ i j b, f x (coord x ((i,j),b)) = M i j * c b) :
    Columns (exposePair coord f x) M :=
  ⟨c,live,fun b => Matrix.ext fun i j => (sep i j b).trans (mul_comm _ _)⟩

end Holant.Oracle.Transfer
