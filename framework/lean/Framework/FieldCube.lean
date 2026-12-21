import Framework.CodeOutputs
import Framework.CubeLabel

/-! One eight-ary signature in every binary extension. Membership is
tested against all additive coordinates, so a field basis is unnecessary. -/
set_option autoImplicit false
set_option maxHeartbeats 830000
noncomputable section
namespace Holant.Framework.BinaryCode
open Matrix Structure
open scoped Classical
variable {D : Type} [Field D] (ψ : AddChar D ℂ)

def bundle (x : Fin 8 → D) : Prop := ∀ π : D →+ K, π ∘ x ∈ cube
def block (x : Fin 8 → D) : ℂ := if bundle x then 1 else 0

theorem block_mem {x : Fin 8 → D} : block x ≠ 0 ↔ bundle x := by
  simp [block]

theorem zero_bundle : bundle (0 : Fin 8 → D) := by
  intro π
  rw [show π ∘ (0 : Fin 8 → D) = 0 from funext fun _ => map_zero π]
  exact cube.zero_mem

theorem move_coordinate {w : Fin 8 → K} (a : D) (x : Fin 8 → D) (π : D →+ K) :
    π ∘ move w a x = (π ∘ x) + π a • w := by
  funext i
  rcases bit (w i) with g|g <;> simp [move,g]

theorem bundle_move {w : Fin 8 → K} (m : w ∈ cube) (a : D) (x : Fin 8 → D) :
    bundle (move w a x) ↔ bundle x := by
  constructor
  · intro h π
    have k := h π
    rw [move_coordinate] at k
    simpa only [add_sub_cancel_right] using cube.sub_mem k (cube.smul_mem (π a) m)
  · intro h π
    rw [move_coordinate]
    exact cube.add_mem (h π) (cube.smul_mem _ m)

theorem block_law : Law ψ cube (block (D := D)) := by
  constructor
  · intro x y a b π
    have e : π ∘ (x-y)=π ∘ x - π ∘ y := funext fun j => map_sub π _ _
    rw [e]
    exact cube.sub_mem (block_mem.mp a π) (block_mem.mp b π)
  · intro w m
    refine ⟨0,fun a x => ?_⟩
    rw [zero_mul,ψ.map_zero_eq_one,one_mul]
    by_cases h : bundle x
    · simp [block,h,(bundle_move m a x).mpr h]
    · simp [block,h,mt (bundle_move m a x).mp h]

theorem cube_connected [CharP D 2] : Indecomposable (block (D := D)) := by
  have n := block_mem.mpr (zero_bundle (D := D))
  refine ⟨fun e => n (congrFun e _),fun s p l r => cube_cut s p l ?_⟩
  intro w m
  let x := move w (1 : D) (0 : Fin 8 → D)
  have t : block x ≠ 0 := block_mem.mpr ((bundle_move m 1 _).mpr zero_bundle)
  have a := mul_ne_zero t n
  rw [(splits_iff_minors _ _).mp r x _] at a
  obtain ⟨π,k⟩ : ∃ π : D →+ K, π 1 ≠ 0 := by
    by_contra! z
    exact one_ne_zero (separate (a := (1 : D)) (b := 0) fun f => by rw [z,map_zero])
  have g := block_mem.mp (mul_ne_zero_iff.mp a).1 π
  have eq : π ∘ mix s x (0 : Fin 8 → D) = mask s w := by
    have e := (bit (π 1)).resolve_left k
    funext j
    by_cases h : j ∈ s <;> rcases bit (w j) with z|z <;> simp [h,z,e,mask,x,mix,move]
  rwa [← eq]

variable [DecidableEq D]

def gate (a b : D) (x : Fin 2 → D) := Weyl.W ψ a b (x 0) (x 1)

theorem gate_law (a b : D) : Law ψ equal (gate ψ a b) := by
  constructor
  · intro x y m n π
    have eq (t) (nz : gate ψ a b t ≠ 0) : t 0=t 1+a := by
      by_contra k; exact nz (by simp [gate,Weyl.W,k])
    change π (x 0-y 0) = π (x 1-y 1)
    rw [eq x m,eq y n,add_sub_add_right_eq_sub]
  intro w k
  have z : w 0=w 1 := k
  rcases bit (w 1) with e|e
  · refine ⟨0,fun t x => ?_⟩
    simp [gate,move,z,e,ψ.map_zero_eq_one]
  refine ⟨b,fun t x => ?_⟩
  have eq (x y : D) : x+t = y+t+a ↔ x=y+a := by
    rw [add_right_comm y t a,add_left_inj]
  simp only [gate,Weyl.W,Matrix.of_apply,move,z,e,ite_true,eq]
  split
  · rw [mul_add,ψ.map_add_eq_mul,mul_comm]
  · rw [mul_zero]

theorem wire_law : Law ψ equal (fun x : Fin 2 → D => if x 0=x 1 then 1 else 0) := by
  have e : (fun x : Fin 2 → D => if x 0=x 1 then (1:ℂ) else 0)=gate ψ 0 0 := by
    funext x; simp [gate,Weyl.identity,Matrix.one_apply]
  rw [e]
  exact gate_law ψ _ _

end Holant.Framework.BinaryCode
