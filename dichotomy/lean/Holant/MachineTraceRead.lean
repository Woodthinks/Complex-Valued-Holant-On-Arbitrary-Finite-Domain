import Holant.MachineMatSeek

/-!
# The trace pairing as a local algorithm

For each matrix unit, choose an element of the recovered algebra having
the same trace products with the algebra. When those representatives
are unique, their coefficients give the two-wire tensor of the trace
projection. This search works over the computational field directly.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart
open Matrix
open scoped Kronecker
variable {A B k : Type} [Fintype A] [Field k]

def Fits (S : Matrix A A k → Prop) (D N : Matrix A A k) :=
  S N ∧ ∀ E, S E → trace (N * E) = trace (D * E)

def readPair (Q : Matrix (A × A) (A × A) k) (D : Matrix A A k) : Matrix A A k :=
  Matrix.of fun x y => ∑ i, ∑ j, Q (x,i) (y,j) * D j i

def Projection (S : Matrix A A k → Prop) (Q : Matrix (A × A) (A × A) k) :=
  ∀ D N, Fits S D N ↔ N = readPair Q D

variable {Q W : Matrix (A × A) (A × A) k} {S : Matrix A A k → Prop}

theorem read_product (X Y D : Matrix A A k) :
    readPair (X ⊗ₖ Y) D = trace (Y * D) • X := by
  ext i j
  simp only [readPair,Matrix.of_apply,Matrix.kronecker_apply,Matrix.trace,Matrix.diag_apply,
    Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

theorem read_scale (c : k) (D : Matrix A A k) : readPair (c • Q) D = c • readPair Q D := by
  ext i j
  simp only [readPair,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem read_sum [Fintype B] (V : B → Matrix (A × A) (A × A) k) (D : Matrix A A k) :
    readPair (∑ b, V b) D = ∑ b, readPair (V b) D := by
  ext i j
  simp only [readPair,Matrix.of_apply,Matrix.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm (f := fun b i' => ∑ j', V b (i,i') (j,j') * D j' i')]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

variable [DecidableEq A]

theorem read_unit (Q : Matrix (A × A) (A × A) k) (i j x y : A) :
    readPair Q (Matrix.single j i 1) x y = Q (x,i) (y,j) := by
  simp [readPair,Matrix.single_apply,ite_and]

theorem Projection.unique (h : Projection S Q) (g : Projection S W) : Q = W := by
  apply Matrix.ext
  rintro ⟨x,i⟩ ⟨y,j⟩
  rw [← read_unit Q,← read_unit W]
  exact congrArg (fun M : Matrix A A k => M x y) ((g _ _).mp ((h _ _).mpr rfl))

section Machine
variable {X : Type} {enc : X → Word} {K : X → Type} {e : Index K} [∀ x, Field (K x)]
variable {S : ∀ x, Matrix A A (K x) → Prop} (g : e.RingOps false (fun _ => True) enc)

def Membership (enc : X → Word) (e : Index K) (S : ∀ x, Matrix A A (K x) → Prop) :=
  ∀ {Y : Type} {code : Y → Word} (a : Y → X) (T : ∀ y, Matrix A A (K (a y))),
    Computes code (fun y => enc (a y)) → MatRead code (e.pull a) T →
    Tests code (fun y => S (a y) (T y))

include g

omit [DecidableEq A] in
theorem MatRead.trace {M : ∀ x, Matrix A A (K x)} (h : MatRead enc e M) :
    e.Item false (fun _ => True) enc (fun x => Matrix.trace (M x)) :=
  g.sum_fixed (g := fun x i => M x i i) (fun i => h i i)

omit [Fintype A] in
theorem MatRead.unit (i j : A) : MatRead enc e (fun x => Matrix.single i j (1 : K x)) := by
  intro a b
  by_cases h : i = a ∧ j = b
  · exact g.one.cong (fun x => by simpa only [h.1,h.2] using
      (show (1 : K x) = Matrix.single a b (1 : K x) a b from by simp))
  · exact g.zero.cong (fun x =>
      (show Matrix.single i j (1 : K x) a b = 0 from by simp [h]).symm)

variable (m : Membership enc e S)
include m

omit [DecidableEq A] in
theorem Projection.project {Q : ∀ x, Matrix (A × A) (A × A) (K x)}
    (h : ∀ x, Projection (S x) (Q x)) {D : ∀ x, Matrix A A (K x)} (r : MatRead enc e D) :
    MatRead enc e (fun x => readPair (Q x) (D x)) := by
  have ok (x) : ∃ N, Fits (S x) (D x) N := ⟨_,(h x _ _).mpr rfl⟩
  have test : ∀ {Y : Type} {code : Y → Word} (a : Y → X) (N : ∀ y, Matrix A A (K (a y))),
      Computes code (fun y => enc (a y)) → MatRead code (e.pull a) N →
      Tests code (fun y => Fits (S (a y)) (D (a y)) (N y)) := by
    intro Y code a N ha hn
    apply (m a N ha hn).and
    apply MatRead.every (g.read a ha) (fun y E =>
      S (a y) E → trace (N y * E) = trace (D (a y) * E))
    intro Z src b E hb he
    have c := g.read (a ∘ b) (ha.read _ hb)
    exact (m (a ∘ b) E (ha.read _ hb) he).imp
      ((MatRead.trace c (MatRead.mul c (hn.read _ hb) he)).eq
       (MatRead.trace c (MatRead.mul c (r.read _ (ha.read _ hb)) he)))
  obtain ⟨N,t,v⟩ := MatRead.choose g (fun x => Fits (S x) (D x)) test ok
  rwa [show (fun x => readPair (Q x) (D x)) = N from funext fun x => ((h x _ _).mp (v x)).symm]

theorem Projection.compute {Q : ∀ x, Matrix (A × A) (A × A) (K x)}
    (h : ∀ x, Projection (S x) (Q x)) : MatRead enc e Q := by
  rintro ⟨x,i⟩ ⟨y,j⟩
  exact (Projection.project g m h (MatRead.unit g j i) x y).cong
    (fun t => read_unit (Q t) i j x y)

end Machine
end Holant.Oracle.Chart
