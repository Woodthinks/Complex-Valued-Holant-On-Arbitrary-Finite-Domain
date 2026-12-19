import Holant.MachineRecord
import Holant.MachineCopies
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Polynomial access to rectangular matrices

The table operation permits arbitrary polynomially many rows and
columns, reading an entry under a pair of input ordinals. Trace and
multiplication preserve such access over varying finite fields.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding
variable {X : Type} {enc : X → Word} {n m k : X → ℕ} {A K : X → Type} {a : ∀ x, A x → Word}

namespace Tape
def matrixCode {A : Type} (a : A → Word) {m n : ℕ} (M : Matrix (Fin m) (Fin n) A) :=
  sectionCode (sectionCode a) (fun i j => M i j)

theorem sectionOf {f : ∀ x, Fin (n x) → A x} (hn : Counts enc n)
    (h : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (n (r y))),
      Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
      Tape code (fun y => a (r y)) (fun y => f (r y) (i y))) :
    Tape enc (fun x => sectionCode (a x) (n := n x)) f :=
  ofFn (f := f) hn (h Sigma.fst Sigma.snd (Builds.base _ _) (Unary.index _ _))

variable {M : ∀ x, Matrix (Fin (m x)) (Fin (n x)) (A x)}

theorem matrix (hm : Counts enc m) (hn : Counts enc n)
    (h : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (m (r y)))
      (j : ∀ y, Fin (n (r y))),
      Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
      Counts code (fun y => (j y).val) →
      Tape code (fun y => a (r y)) (fun y => M (r y) (i y) (j y))) :
    Tape enc (fun x => matrixCode (a x) (m := m x) (n := n x)) M := by
  apply sectionOf (f := fun x i j => M x i j) (a := fun x => sectionCode (a x)) hm
  intro Y code r i hr hi
  apply sectionOf (hn.read _ hr)
  intro Z src q j hq hj
  exact h (r ∘ q) (fun z => i (q z)) j (hr.read q hq) (hi.read q hq) hj

theorem matrixAt (h : Tape enc (fun x => matrixCode (a x) (m := m x) (n := n x)) M)
    {i : ∀ x, Fin (m x)} {j : ∀ x, Fin (n x)} (hi : Counts enc (fun x => (i x).val))
    (hj : Counts enc (fun x => (j x).val)) :
    Tape enc a (fun x => M x (i x) (j x)) := by
  have t : Tape enc (fun x => sectionCode (sectionCode (a x) (n := n x)) (n := m x))
      (fun x s t => M x s t) := h
  exact (t.sectionGet (i := i) hi).sectionGet (i := j) hj

theorem matrix_bound {T : Type} (a : T → Word) {m n c : ℕ} (M : Matrix (Fin m) (Fin n) T)
    (h : ∀ t, (a t).length ≤ c) :
    (matrixCode a M).length ≤ recordsSize m (recordsSize n c) := by
  apply array_bound _ _ (by simp)
  intro l _
  exact array_bound _ _ (by simp) (fun v _ => h v)

end Tape

namespace Index.RingOps
variable {e : Index K} [∀ x, CommRing (K x)] (b : e.RingOps false (fun _ => True) enc)
include b

theorem sumFin {f : ∀ x, Fin (n x) → K x} (hn : Counts enc n)
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (n (r y))),
      Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
      (e.pull r).Item false (fun _ => True) code (fun y => f (r y) (i y))) :
    e.Item false (fun _ => True) enc (fun x => ∑ i, f x i) :=
  b.sum (d := Index.ordinal n) hn (hf Sigma.fst Sigma.snd (Builds.base _ _) (Unary.index _ _))

theorem matrixUnit (hn : Counts enc n) :
    Tape enc (fun x => Tape.matrixCode (e.scalar x))
      (fun x => (1 : Matrix (Fin (n x)) (Fin (n x)) (K x))) := by
  apply Tape.matrix hn hn
  intro Y code r i j hr hi hj
  exact (Tape.choose (hi.eq hj) (b.one.read r hr).tape (b.zero.read r hr).tape).cong
    (fun y => by simp [Matrix.one_apply,Fin.ext_iff])

theorem matrixMul {M : ∀ x, Matrix (Fin (m x)) (Fin (n x)) (K x)}
    {N : ∀ x, Matrix (Fin (n x)) (Fin (k x)) (K x)}
    (hm : Counts enc m) (hn : Counts enc n) (hk : Counts enc k)
    (h : Tape enc (fun x => Tape.matrixCode (e.scalar x)) M)
    (g : Tape enc (fun x => Tape.matrixCode (e.scalar x)) N) :
    Tape enc (fun x => Tape.matrixCode (e.scalar x)) (fun x => M x * N x) := by
  apply Tape.matrix hm hk
  intro Y code r i j hr hi hj
  simp only [Matrix.mul_apply]
  apply Index.Item.tape (e := e.pull r)
  apply (b.read r hr).sumFin (hn.read _ hr)
  intro Z src q t hq ht
  have u := hr.read q hq
  exact (b.read (r ∘ q) u).mul
    ((h.read (r ∘ q) u).matrixAt (i := fun z => i (q z)) (j := t) (hi.read _ hq) ht)
    ((g.read (r ∘ q) u).matrixAt (i := t) (j := fun z => j (q z)) ht (hj.read _ hq))

theorem matrixTrace {M : ∀ x, Matrix (Fin (n x)) (Fin (n x)) (K x)}
    (hn : Counts enc n) (h : Tape enc (fun x => Tape.matrixCode (e.scalar x)) M) :
    e.Item false (fun _ => True) enc (fun x => (M x).trace) := by
  simp only [Matrix.trace,Matrix.diag_apply]
  apply b.sumFin hn
  intro Y code r i hr hi
  exact ((h.read r hr).matrixAt (i := i) (j := i) hi hi)

end Index.RingOps
end Holant.Oracle
