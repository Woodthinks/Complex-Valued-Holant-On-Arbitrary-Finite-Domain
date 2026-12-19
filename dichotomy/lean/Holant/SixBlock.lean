import Holant.SixSubstitution
import Holant.ShapeSite

/-! A directed diagram is separately linear in its vertex occurrences. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Cook.Directed Matrix Finset
open scoped Classical
variable {C D W : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A B H E : Bundle C} {S : Set (Gate A D)}

variable [Fintype W]

theorem one_linear [DecidableEq W] (G : Block A B E W W) (hg : G.label = id)
    (i : W) (b : W → Gate A D) :
    ∃ L : Gate A D →ₗ[ℂ] Gate B D, ∀ a, G.value (Function.update b i a) = L a := by
  let v := fun (x y : State B D) (z : State E D) w =>
    b w (Block.coordinates G.entry z x w) (Block.coordinates G.exit z y w)
  let F := fun (a : Gate A D) => Matrix.of fun x y : State B D =>
    ∑ z : State E D, a (Block.coordinates G.entry z x i) (Block.coordinates G.exit z y i) *
      ∏ w ∈ univ.erase i, v x y z w
  have ha : ∀ a b,F (a+b) = F a + F b := by
    intro x y
    ext
    simp [F,add_mul,sum_add_distrib]
  have hs : ∀ (c : ℂ) a,F (c • a) = c • F a := by
    intro c x
    ext
    simp [F,mul_assoc,mul_sum]
  refine ⟨⟨⟨F,ha⟩,hs⟩,fun a => ?_⟩
  change G.value (Function.update b i a) = F a
  ext x y
  apply sum_congr rfl
  intro z _
  rw [← mul_prod_erase _ _ (mem_univ i),hg,id_eq,Function.update_self]
  congr 1
  exact prod_congr rfl fun j hj => by rw [id_eq,Function.update_of_ne (mem_erase.mp hj).1]

theorem block {T : Set (Gate B D)} (G : Block A B E W (Gate A D))
    (h : ∀ w, Has S (G.label w))
    (ht : ∀ R : Block A B E W W, ∀ b, (∀ w,b w ∈ S) → Has T (R.value b)) :
    Has T (G.value id) := by
  let R : Block A B E W W := ⟨id,G.entry,G.exit⟩
  exact multilinear R.value (one_linear R rfl) (ht R) h

theorem block_open (G : Block H B E W (Gate H D))
    (h : ∀ w, Has {M | OpenCone S H M} (G.label w)) :
    Has {M | OpenCone S B M} (G.value id) := by
  apply block G h
  intro L b hb
  exact has (OpenCone.block L b fun i => hb _)

end Holant.Six
