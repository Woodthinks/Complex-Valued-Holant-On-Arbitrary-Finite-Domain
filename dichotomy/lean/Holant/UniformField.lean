import Holant.ListRing
import Holant.MachinePrime
import Holant.Size
import Mathlib.Algebra.CharP.Basic

/-! Dense arithmetic tables for a variable finite field.

All indices use the supplied numbering, with no convention on the
positions of zero or one. A table row and then its entry are looked up
using unary positions. This works after any computable change of input.
The characteristic is recovered from the arithmetic operations. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Modular.UniformResidue
open Encoding

variable {X : Type} {K : X → Type} (e : Index K)

private def operation (x : X) (f : K x → K x → K x) : Word :=
  e.table x fun i => e.table x fun j => unary (e.slot x (f i j)).val

private theorem read_operation {enc : X → Word} (f : ∀ x, K x → K x → K x)
    (h : Computes enc (fun x => operation e x (f x)))
    {Y : Type} {code : Y → Word} (a : Y → X) {v w : ∀ y, K (a y)}
    (ha : Computes code (fun y => enc (a y)))
    (hv : (e.pull a).Val code v) (hw : (e.pull a).Val code w) :
    (e.pull a).Val code (fun y => f (a y) (v y) (w y)) := by
  let d := e.pull a
  let cell := fun y i j => unary (d.slot y (f (a y) i j)).val
  have row := d.lookup (f := fun y i => d.table y (cell y i)) (h.read a ha) hv
  exact d.lookup (f := fun y => cell y (v y)) row hw

private theorem table_length (x : X) (f : K x → Word) (n : ℕ)
    (h : ∀ i, (f i).length ≤ n) :
    (e.table x f).length ≤ e.length x * (2 * n + 1) := by
  rw [Index.table,vector_length]
  calc
    _ ≤ ∑ _i : Fin (e.length x), (2 * n + 1) :=
      Finset.sum_le_sum fun i _ => Nat.add_le_add_right (Nat.mul_le_mul_left 2 (h _)) _
    _ = _ := by simp

private theorem operation_length (x : X) (f : K x → K x → K x) :
    (operation e x f).length ≤ e.length x * (2 * (e.length x * (2 * e.length x + 1)) + 1) := by
  apply table_length
  intro i
  apply table_length
  intro j
  rw [unary,List.length_replicate]
  exact (e.slot x (f i j)).isLt.le

variable [∀ x, Field (K x)]

/-- The field order, names of the two constants, addition table and
multiplication table. Each operation table contains one row per element. -/
def fieldWord (x : X) : Word :=
  push (unary (e.length x))
    (push (unary (e.slot x 0).val)
      (push (unary (e.slot x 1).val)
        (push (operation e x (· + ·)) (operation e x (· * ·)))))

theorem fieldAccess {enc : X → Word} (h : Computes enc (fieldWord e)) :
    e.Algebra enc := by
  unfold fieldWord at h
  exact ⟨h.fst,h.snd.fst,h.snd.snd.fst,
    read_operation e (fun _ => (· + ·)) h.snd.snd.snd.fst,
    read_operation e (fun _ => (· * ·)) h.snd.snd.snd.snd⟩

theorem fieldWord_length (x : X) :
    (fieldWord e x).length ≤ 12 * (e.length x + 1)^3 := by
  let q := e.length x
  let b := q * (2 * (q * (2 * q + 1)) + 1)
  have z : (e.slot x 0).val ≤ q := (e.slot x 0).isLt.le
  have u : (e.slot x 1).val ≤ q := (e.slot x 1).isLt.le
  have add : (operation e x (· + ·)).length ≤ b := operation_length e x _
  have mul : (operation e x (· * ·)).length ≤ b := operation_length e x _
  simp only [fieldWord,push_length,unary,List.length_replicate]
  calc
    _ ≤ 3 * (2 * q + 1) + (2 * b + 1 + b) := by omega
    _ ≤ 12 * (e.length x + 1)^3 := by
      apply (Nat.le_add_right _ (30 * q^2 + 27 * q + 8)).trans_eq
      unfold b q
      ring

theorem fieldWord_poly : PolyCost e.length (fun x => (fieldWord e x).length) :=
  ⟨⟨12,3⟩,fieldWord_length e⟩

variable {p : X → ℕ} [∀ x, CharP (K x) (p x)]

theorem characteristic_le (x : X) : p x ≤ e.length x := by
  let t : Fin (p x) → Fin (e.length x) := fun i => e.slot x (i.val : K x)
  have ht : Function.Injective t := by
    intro i j hij
    exact Fin.ext (CharP.natCast_injOn_Iio (K x) (p x) i.isLt j.isLt
      ((e.slot x).injective hij))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective t ht

/-- Among the primes up to the field order, exactly the characteristic
maps to zero under the natural-number embedding. -/
theorem characteristic_counts {enc : X → Word} (h : e.Algebra enc)
    (hp : ∀ x, (p x).Prime) : Counts enc p := by
  let n := fun x => e.length x + 1
  let d := Index.ordinal n
  let v : ∀ x, Fin (n x) := fun x => ⟨p x,Nat.lt_succ_of_le (characteristic_le e x)⟩
  have clk : d.Clock false (fun _ => True) enc := h.clock.add (.const _ 1)
  have i := (d.element (ε := false) (ok := fun _ => True) (enc := enc)).ordinal
  have a := h.read Sigma.fst (d.origin (enc := enc))
  have test := i.prime.and ((a.nat i).eq a.zero)
  have out : d.Val enc v := by
    apply d.determine clk
    apply test.iff
    intro s
    change (s.2.val.Prime ∧ (s.2.val : K s.1) = 0) ↔ s.2 = v s.1
    rw [CharP.cast_eq_zero_iff (K s.1) (p s.1)]
    constructor
    · rintro ⟨prime,dvd⟩
      exact Fin.ext (((Nat.dvd_prime prime).mp dvd).resolve_left (hp s.1).ne_one).symm
    · intro he
      rw [he]
      exact ⟨hp s.1,dvd_refl _⟩
  exact out.ordinal

theorem fieldCharacteristic {enc : X → Word} (h : Computes enc (fieldWord e))
    (hp : ∀ x, (p x).Prime) : Counts enc p :=
  characteristic_counts e (fieldAccess e h) hp

end Holant.Oracle.Modular.UniformResidue
