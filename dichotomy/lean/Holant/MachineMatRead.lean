import Holant.MachineChartSearch
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Bounded matrix programs

Local coordinate sets need only be fixed finite types. Matrix entries
are field indices. Products, Kronecker products and mixed rectangular
placements are computed without converting them to a numerical basis.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart
open scoped Kronecker Matrix
variable {X Y A B C D I : Type} {enc : X → Word} {code : Y → Word}
variable {K : X → Type} {e : Index K}

abbrev MatRead (enc : X → Word) {K : X → Type} (e : Index K) (M : ∀ x, Matrix A B (K x)) :=
  ∀ i j, e.Item false (fun _ => True) enc (fun x => M x i j)

namespace MatRead
variable {M N : ∀ x, Matrix A B (K x)}

theorem read (h : MatRead enc e M) (a : Y → X) (r : Computes code (fun y => enc (a y))) :
    MatRead code (e.pull a) (fun y => M (a y)) := fun i j => (h i j).read _ r

theorem eq [Fintype A] [Fintype B] (h : MatRead enc e M) (g : MatRead enc e N) :
    Tests enc (fun x => M x = N x) := by
  have p : Tests enc (fun x => ∀ i j, M x i j = N x i j) :=
    Known.all (fun i => Known.all fun j => (h i j).eq (g i j))
  exact p.iff (fun _ => Matrix.ext_iff)

theorem tr (h : MatRead enc e M) : MatRead enc e (fun x => (M x)ᵀ) := fun i j => h j i

variable [∀ x, Field (K x)] (g : e.RingOps false (fun _ => True) enc)
include g

theorem zero (A B : Type) : MatRead enc e (fun x => (0 : Matrix A B (K x))) :=
  fun _ _ => g.zero

theorem one (A : Type) [DecidableEq A] : MatRead enc e (fun x => (1 : Matrix A A (K x))) := by
  intro i j
  by_cases h : i = j
  · subst j
    exact g.one.cong (fun x => (show (1 : Matrix A A (K x)) i i = 1 from by simp).symm)
  · exact g.zero.cong (fun x => (show (1 : Matrix A A (K x)) i j = 0 from by simp [h]).symm)

theorem plus (h : MatRead enc e M) (r : MatRead enc e N) :
    MatRead enc e (fun x => M x + N x) := fun i j => g.add (h i j) (r i j)

theorem minus (h : MatRead enc e M) (r : MatRead enc e N) :
    MatRead enc e (fun x => M x - N x) := fun i j => g.sub (h i j) (r i j)

theorem smul (h : MatRead enc e M) {c : ∀ x, K x}
    (r : e.Item false (fun _ => True) enc c) :
    MatRead enc e (fun x => c x • M x) := fun i j => g.mul r (h i j)

theorem mul [Fintype B] (h : MatRead enc e M) {N : ∀ x, Matrix B C (K x)} (r : MatRead enc e N) :
    MatRead enc e (fun x => M x * N x) := fun i j =>
  g.sum_fixed (g := fun x t => M x i t * N x t j) (fun t => g.mul (h i t) (r t j))

theorem pair (h : MatRead enc e M) {N : ∀ x, Matrix C D (K x)} (r : MatRead enc e N) :
    MatRead enc e (fun x => M x ⊗ₖ N x) :=
  fun i j => g.mul (h i.1 j.1) (r i.2 j.2)

theorem sum [Fintype I] {M : ∀ x, I → Matrix A B (K x)}
    (h : ∀ i, MatRead enc e (fun x => M x i)) :
    MatRead enc e (fun x => ∑ i, M x i) := fun a b =>
  (g.sum_fixed (g := fun x i => M x i a b) (fun i => h i a b)).cong
    (fun _ => (Matrix.sum_apply ..).symm)

end MatRead
end Holant.Oracle.Chart
