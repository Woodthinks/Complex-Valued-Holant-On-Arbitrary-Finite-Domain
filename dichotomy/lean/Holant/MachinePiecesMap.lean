import Holant.MachineMatrixUnits

/-!
# Transport of complete matrix-unit systems

A rectangular embedding with a chosen left inverse changes neither
multiplication nor trace. The same transported units give the sector
copy tensor and the two-copy exchange in the new frame.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Pieces
open Matrix
open scoped Kronecker
variable {I X Y k : Type} [Fintype I] [Fintype X] [Field k]
  {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {D : ∀ i, A i → A i → Matrix X X k} {m : I → ℕ}

def relocate (D : ∀ i, A i → A i → Matrix X X k) (U : Matrix Y X k) (V : Matrix X Y k) :=
  fun i a b => U * D i a b * V

variable {U : Matrix Y X k} {V : Matrix X Y k}

omit [Fintype I] [∀ i, Fintype (A i)] in
theorem move [Fintype Y] [DecidableEq X] (h : Pieces D m) (vu : V * U = 1) :
    Pieces (relocate D U V) m := by
  refine ⟨?_,?_,?_,h.good⟩
  · intro i a b c d
    unfold relocate
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (U * _),vu,
      Matrix.mul_one,Matrix.mul_assoc U,h.unit]
    split <;> simp
  · intro i j ne a b c d
    unfold relocate
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (U * _),vu,
      Matrix.mul_one,Matrix.mul_assoc U,h.cross _ _ ne,Matrix.mul_zero,Matrix.zero_mul]
  · intro i a b
    rw [relocate,Matrix.trace_mul_comm,← Matrix.mul_assoc,vu,Matrix.one_mul,h.trace]

omit [Fintype I] [∀ i, DecidableEq (A i)] in
theorem move_block (i : I) : block (relocate D U V) i = U * block D i * V := by
  simp only [block,relocate,Matrix.mul_sum,Matrix.sum_mul]

omit [Fintype I] [∀ i, DecidableEq (A i)] in
theorem move_part (i : I) :
    part (relocate D U V) i = (U ⊗ₖ U) * part D i * (V ⊗ₖ V) := by
  simp only [part,relocate,Matrix.mul_sum,Matrix.sum_mul,← Matrix.mul_kronecker_mul]

omit [∀ i, DecidableEq (A i)] in
theorem move_swap :
    swap (relocate D U V) = (U ⊗ₖ U) * swap D * (V ⊗ₖ V) := by
  simp only [swap,move_part,Matrix.mul_sum,Matrix.sum_mul]

omit [∀ i, DecidableEq (A i)] in
theorem move_equal :
    equal (relocate D U V) = (U ⊗ₖ U) * equal D * (V ⊗ₖ V) := by
  simp only [equal,move_block,Matrix.mul_sum,Matrix.sum_mul,← Matrix.mul_kronecker_mul]

omit [∀ i, DecidableEq (A i)] [∀ i, Fintype (A i)] [Fintype I] in
theorem move_space [DecidableEq Y] [Fintype Y] (uv : U * V = 1)
    [DecidableEq X] (vu : V * U = 1) (T : Matrix Y Y k) :
    T ∈ Space (entries (relocate D U V)) ↔ V * T * U ∈ Space (entries D) := by
  have push {B C : Type} [Fintype B] (P : Tag A → Matrix B B k)
      (L : Matrix C B k) (R : Matrix B C k) (M : Matrix B B k) (h : M ∈ Space P) :
      L * M * R ∈ Space (fun i => L * P i * R) := by
    unfold Space at h
    induction h using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨i,rfl⟩ := h
      exact marked (P := fun i => L * P i * R) i
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Matrix.mul_add,Matrix.add_mul]
      exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [Matrix.mul_smul,Matrix.smul_mul]
      exact Submodule.smul_mem _ _ hx
  constructor
  · intro h
    have z := push (entries (relocate D U V)) V U T h
    have e : (fun i => V * entries (relocate D U V) i * U) = entries D := by
      funext i
      simp only [entries,relocate]
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,vu,Matrix.one_mul,
        Matrix.mul_assoc,vu,Matrix.mul_one]
    rwa [e] at z
  · intro h
    have z := push (entries D) U V _ h
    rwa [← Matrix.mul_assoc,← Matrix.mul_assoc,uv,Matrix.one_mul,Matrix.mul_assoc,
      uv,Matrix.mul_one] at z

end Holant.Oracle.Chart.Pieces
