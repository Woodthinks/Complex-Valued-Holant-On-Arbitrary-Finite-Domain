import Holant.PackedRecoveredSector
import Holant.MachineBlockFibres

/-! The scalar machine's physical queries enumerate the same sectors as
the packed graph, and its block contractions sum to the packed value. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.Oracle.Blocks
open Channel.Filtration ClassicalSum Quadratic.Mixed.WeylNetwork Chart
open scoped Classical
attribute [local instance] tupleSort Holant.ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] {enc : X → Word}
  {σ : X → Type} {T : ∀ x, σ x → Type}
  [∀ x j, Fintype (T x j)] [∀ x j, DecidableEq (T x j)]
  {U V : ∀ x, Sorted (T x)} {L : X → Type} [∀ x, Field (L x)]
  (S : X → Data D)
  (sector : ∀ x, ((S x).C → D) ≃ Tuple (T x) (U x).sort)
  {f : Index L} {p : X → ℕ} [∀ x, CharP (L x) (p x)] {d w b : ℕ}

omit [∀ x j, DecidableEq (T x j)] in
theorem sum_eq_packed (φ : ∀ x, (S x).K →+* L x)
    (B : ∀ x, Tuple (T x) (U x).sort → Option (Block (Tuple (T x) (V x).sort) (L x) d b))
    (values : ∀ x q, Block.contraction (B x (sector x q)) =
      φ x ((S x).sectorValue q)) (x : X) :
    (∑ q, Block.contraction (B x q)) = φ x (S x).value := by
  rw [(S x).value_eq_sum_sectors,map_sum]
  symm
  apply Fintype.sum_equiv (sector x)
  intro q
  exact (values x q).symm

variable {K Ω : X → Type} [∀ x, Field (K x)] [∀ x, Field (Ω x)]
  [∀ x, Algebra (K x) (L x)] [∀ x, Algebra (K x) (Ω x)]
  {R : ∀ q : Query U, Fibre (K q.1)}
  {c : ∀ a : Active U (occupied R), (R a.val).Valid d w (Ω a.val.1)}
  {θ : ∀ x, L x →ₐ[K x] Ω x} {hp : ∀ x, d < p x}
  {P : ∀ a : Active U (occupied R), Fibre.Placed (c a) (θ a.val.1) (hp a.val.1)}

theorem ofPackedFibres (hact : Tests (queryCode U enc) (occupied R))
    (data : Fibre.Generated (activeCode U (occupied R) enc) (f.pull (origin U (occupied R))) P)
    (ops : f.RingOps false (fun _ => True) enc)
    (N : ∀ a, (P a).A.register.Naming (Tuple (T a.val.1) (V a.val.1).sort) d b)
    (labels : ∀ {Y : Type} {code : Y → Word} (t : Y → Active U (occupied R))
      (l : ∀ y, Tuple (T (t y).val.1) (V (t y).val.1).sort),
      Computes code (fun y => activeCode U (occupied R) enc (t y)) →
      Tape code (fun y => (V (t y).val.1).schema.row) l →
      Register.Decode code (f.pull (fun y => (t y).val.1))
        (fun y => (P (t y)).A.register) (fun y => (P (t y)).A.letters) (fun y => N (t y)) l)
    (φ : ∀ x, (S x).K →+* K x)
    (physical : ∀ x q, (R ⟨x,sector x q⟩).value = φ x ((S x).sectorValue q)) :
    ∃ B : ∀ x, Tuple (T x) (U x).sort → Option (Block (Tuple (T x) (V x).sort) (L x) d b),
      Blocks enc U V f B ∧ ∀ x,
        (∑ q, Block.contraction (B x q)) = algebraMap (K x) (L x) (φ x (S x).value) := by
  obtain ⟨B,program,correct⟩ := ofFibres (V := V) (d := d) (w := w) (R := R) (P := P) hact data ops N labels
  exact ⟨B,program,sum_eq_packed S sector (fun x => (algebraMap (K x) (L x)).comp (φ x)) B fun x q =>
    (correct x (sector x q)).trans (congrArg (algebraMap (K x) (L x)) (physical x q))⟩

end Holant.Oracle.Blocks
