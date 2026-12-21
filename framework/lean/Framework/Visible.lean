import Framework.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Recovering the identity class and its trace from one- and two-point data. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Framework.Visible
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {J : Submodule ℂ (Matrix ι ι ℂ)} {E F : Matrix ι ι ℂ}

def ClosedMul (J : Submodule ℂ (Matrix ι ι ℂ)) : Prop :=
  ∀ x ∈ J, ∀ y ∈ J, x*y ∈ J

/-- The equations of the trace Gram system, independent of generators. -/
structure Represents (J : Submodule ℂ (Matrix ι ι ℂ)) (E : Matrix ι ι ℂ) : Prop where
  mem : E ∈ J
  pair : ∀ x ∈ J, trace (E*x) = trace x

def pairing (J : Submodule ℂ (Matrix ι ι ℂ)) : J →ₗ[ℂ] Module.Dual ℂ J where
  toFun x :=
    { toFun := fun y => trace (x.val * y.val)
      map_add' := fun _ _ => by simp [mul_add]
      map_smul' := fun _ _ => by simp }
  map_add' := fun _ _ => by ext; simp [add_mul]
  map_smul' := fun _ _ => by ext; simp

/-- The trace annihilates the kernel of the Gram map. Duality therefore
gives a solution even when the Gram matrix is singular. -/
theorem exists_representative (mul : ClosedMul J) : ∃ E, Represents J E := by
  let t : Module.Dual ℂ J := (Matrix.traceLinearMap ι ℂ ℂ).comp J.subtype
  have ht : t ∈ (pairing J).dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro x hx
    refine radical_trace_zero mul (a := x.val) ⟨x.property, ?_⟩
    intro y hy
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (⟨y, hy⟩ : J)
  obtain ⟨φ, hφ⟩ := ht
  obtain ⟨E, rfl⟩ := (Module.bijective_dual_eval ℂ J).2 φ
  refine ⟨E.val, E.property, fun x hx => ?_⟩
  rw [Matrix.trace_mul_comm]
  exact LinearMap.congr_fun hφ (⟨x,hx⟩ : J)

theorem Represents.equiv (h : Represents J E) (g : Represents J F) :
    E - F ∈ radical J := by
  refine ⟨J.sub_mem h.mem g.mem, fun x hx => ?_⟩
  rw [sub_mul, trace_sub, h.pair _ hx, g.pair _ hx, sub_self]

omit [DecidableEq ι] in
theorem Represents.unique_trace (h : Represents J E) (g : Represents J F) :
    trace E = trace F := by
  rw [← g.pair _ h.mem, trace_mul_comm, h.pair _ g.mem]

theorem Represents.left (h : Represents J E) (mul : ClosedMul J)
    {x : Matrix ι ι ℂ} (hx : x ∈ J) : E*x - x ∈ radical J := by
  refine ⟨J.sub_mem (mul _ h.mem _ hx) hx, fun y hy => ?_⟩
  rw [sub_mul, trace_sub, mul_assoc, h.pair _ (mul _ hx _ hy), sub_self]

theorem Represents.right (h : Represents J E) (mul : ClosedMul J)
    {x : Matrix ι ι ℂ} (hx : x ∈ J) : x*E - x ∈ radical J := by
  refine ⟨J.sub_mem (mul _ hx _ h.mem) hx, fun y hy => ?_⟩
  rw [sub_mul, trace_sub, ← Matrix.trace_mul_cycle E y x, mul_assoc,
    h.pair _ (mul _ hy _ hx), trace_mul_comm, sub_self]

omit [DecidableEq ι] in
theorem Represents.mul (h : Represents J E) (g : Represents J F) (m : ClosedMul J) :
    Represents J (E*F) :=
  ⟨m _ h.mem _ g.mem, fun x hx => by
    rw [mul_assoc, h.pair _ (m _ g.mem _ hx), g.pair _ hx]⟩

omit [DecidableEq ι] in
theorem Represents.transpose (h : Represents J E) (tr : ∀ x ∈ J, xᵀ ∈ J) :
    Represents J Eᵀ := by
  refine ⟨tr _ h.mem, fun x hx => ?_⟩
  rw [← trace_transpose (Eᵀ * x), transpose_mul, transpose_transpose, trace_mul_comm,
    h.pair _ (tr _ hx), trace_transpose]

theorem exists_symmetric_representative (m : ClosedMul J) (tr : ∀ x ∈ J, xᵀ ∈ J) :
    ∃ E, Represents J E ∧ Eᵀ = E := by
  obtain ⟨E, h⟩ := exists_representative m
  exact ⟨E * Eᵀ, h.mul (h.transpose tr) m, by rw [transpose_mul, transpose_transpose]⟩

end Holant.Framework.Visible
