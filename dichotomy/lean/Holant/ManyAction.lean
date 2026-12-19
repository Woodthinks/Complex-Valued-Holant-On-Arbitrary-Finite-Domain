import Holant.SheetMatrix

/-!
# The product of the vertex tensors as an operator

The colors are the edges of the input graph. Rows carry the first
incidences of all the edges and columns carry the second incidences.
Local matrix algebras act on the two sides of this single operator.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Matrix Gauge Invariant

abbrev Op (C D : Type) := M (C → D)
abbrev Group (C D : Type) [Fintype D] [DecidableEq D] := C → (M D)ˣ
abbrev Compact (C D : Type) [Fintype D] [DecidableEq D] := C → Rot D

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

def total (g : Group C D) : (Op C D)ˣ where
  val := stack (fun i => (g i).val)
  inv := stack (fun i => (g i).inv)
  val_inv := by rw [← stack_mul]; simp only [Units.val_inv,stack_one]
  inv_val := by rw [← stack_mul]; simp only [Units.inv_val,stack_one]

def act (g : Group C D) (T : Op C D) := (total g).val * T * (total g).inv
def orbit (T : Op C D) : Set (Op C D) := Set.range fun g => act g T

theorem act_one (T : Op C D) : act 1 T = T := by
  change stack (fun _ : C => (1 : M D)) * T * stack (fun _ => (1 : M D)) = T
  rw [stack_one,one_mul,mul_one]

theorem act_mul (g h : Group C D) (T : Op C D) :
    act (g * h) T = act g (act h T) := by
  have e : total (g*h) = total g * total h :=
    Units.ext (stack_mul (fun i => (g i).val) (fun i => (h i).val))
  simp only [act,e,Units.val_mul,mul_assoc]
  rfl

theorem mem_orbit (T : Op C D) : T ∈ orbit T := ⟨1,act_one T⟩

theorem translate {T U : Op C D} (h : U ∈ closure (orbit T)) (g : Group C D) :
    act g U ∈ closure (orbit T) := by
  have hc : Continuous (act g) :=
    (continuous_const.mul continuous_id').mul continuous_const
  apply closure_minimal _ (isClosed_closure.preimage hc) h
  rintro _ ⟨u,rfl⟩
  exact subset_closure ⟨g*u,act_mul g u T⟩

def slot (a : C) (B : M D) : Op C D := stack (Function.update (fun _ => (1 : M D)) a B)

omit [Fintype D] in
theorem slot_one (a : C) : slot a (1 : M D) = 1 := by
  unfold slot
  simp only [Function.update_eq_self,stack_one]

theorem slot_mul (a : C) (B E : M D) :
    slot a (B*E) = slot a B * slot a E := by
  rw [slot,slot,slot,← stack_mul]
  congr 1
  funext c
  by_cases h : c = a <;> simp [h]

omit [Fintype D] in
theorem slot_apply (a : C) (B : M D) (x y : C → D) :
    slot a B x y = B (x a) (y a) * ∏ i ∈ Finset.univ.erase a, (1 : M D) (x i) (y i) := by
  rw [slot,stack,Matrix.of_apply,← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
    Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

def localMap (a : C) : M D →ₗ[ℂ] Op C D where
  toFun := slot a
  map_add' B E := by ext; simp only [slot_apply,Matrix.add_apply,add_mul]
  map_smul' z B := by
    ext
    simp only [slot_apply,RingHom.id_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]

omit [Fintype D] in
theorem slot_shift (a : C) (B : M D) (z : ℂ) :
    slot a (1 + z • B) = 1 + z • slot a B := by
  change localMap a (1 + z • B) = _
  rw [map_add,map_smul,show localMap a (1 : M D) = 1 from slot_one a]
  rfl

theorem local_group (a : C) {B E : M D} (h : B * E = 1) (T : Op C D) :
    slot a B * T * slot a E ∈ orbit T := by
  let g : (M D)ˣ := ⟨B,E,h,mul_eq_one_comm.mp h⟩
  let u := Function.update (fun _ : C => (1 : (M D)ˣ)) a g
  have e : (total u).val = slot a B := by
    unfold slot
    change stack (fun i => (u i).val) = _
    congr 1
    funext c
    by_cases hc : c = a <;> simp [hc,u,g]
  have f : (total u).inv = slot a E := by
    unfold slot
    change stack (fun i => (u i).inv) = _
    congr 1
    funext c
    by_cases hc : c = a <;> simp [hc,u,g]
  refine ⟨u,?_⟩
  change act u T = _
  rw [act,e,f]

end Holant.Many
