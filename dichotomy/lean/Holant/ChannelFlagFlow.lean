import Holant.ChannelFlagGrade

/-!
# Scalar flows on a possibly disconnected instance

Two vertices belong to the same component when an edge flow can
move one unit between them. This formulation simultaneously gives
an equivalence relation and a direct solution for arbitrary prescribed
vertex imbalances of sum zero in each component.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Flow

open Module Finset Physical
open scoped Classical

variable {C W : Type} {I : W → Type} [∀ v, Fintype (I v)]
  (pin : (Σ v, I v) ≃ C × Bool)


def vertex (c : C) (a : Bool) := (pin.symm (c,a)).1

def div (z : C → ℝ) (v : W) := ∑ i, signed (dual pin v i) (z (edge pin v i))

def delta (u v : W) : ℝ := if u = v then 1 else 0

def Join (u v : W) : Prop := ∃ z, ∀ a, div pin z a = delta u a - delta v a

theorem div_add (z y : C → ℝ) (v : W) :
    div pin (fun c => z c + y c) v = div pin z v + div pin y v := by
  unfold div
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases dual pin v i <;> simp [signed]
  ring

theorem div_scale (z : C → ℝ) (r : ℝ) (v : W) :
    div pin (fun c => r * z c) v = r * div pin z v := by
  unfold div
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  cases dual pin v i <;> simp [signed]

theorem div_sum {J : Type} (z : J → C → ℝ) (s : Finset J) (v : W) :
    div pin (fun c => ∑ j ∈ s, z j c) v = ∑ j ∈ s, div pin (z j) v := by
  unfold div
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun i _ => ?_
  cases dual pin v i <;> simp [signed,sum_neg_distrib]

theorem refl (u : W) : Join pin u u := by
  refine ⟨fun _ => 0,fun a => ?_⟩
  rw [sub_self]
  exact sum_eq_zero fun i _ => by cases dual pin a i <;> simp [signed]

variable {pin} {u v t : W}

theorem Join.symm (h : Join pin u v) : Join pin v u := by
  obtain ⟨z,hz⟩ := h
  exact ⟨fun c => -1 * z c,fun a => by rw [div_scale,hz]; ring⟩

theorem Join.trans (h : Join pin u v) (g : Join pin v t) : Join pin u t := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨y,hy⟩ := g
  exact ⟨fun c => z c + y c,fun a => by rw [div_add,hz,hy]; ring⟩

variable (pin) [Fintype W] [Fintype C]

theorem dot (z : C → ℝ) (t : W → ℝ) :
    ∑ v, t v * div pin z v = ∑ c, z c * (t (vertex pin c false) - t (vertex pin c true)) := by
  let f : C × Bool → ℝ := fun a => t (pin.symm a).1 * signed a.2 (z a.1)
  have h : ∑ v, t v * div pin z v = ∑ a, f a := by
    rw [← pin.sum_comp,Fintype.sum_sigma]
    simp only [div,mul_sum,f,Equiv.symm_apply_apply,edge,dual]
  rw [h,Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  simp only [Fintype.sum_bool,f,signed,vertex,ite_true,ite_false,Bool.false_eq_true]
  ring

theorem adjacent (c : C) : Join pin (vertex pin c false) (vertex pin c true) := by
  refine ⟨fun e => if e = c then 1 else 0,fun a => ?_⟩
  simpa [delta,ite_mul] using dot pin (fun e => if e = c then 1 else 0) (fun v => delta v a)

theorem touches (v : W) (i : I v) : Join pin (vertex pin (edge pin v i) false) v := by
  have he : vertex pin (edge pin v i) (dual pin v i) = v :=
    congrArg Sigma.fst (pin.symm_apply_apply ⟨v,i⟩)
  cases h : dual pin v i <;> rw [h] at he
  · exact Eq.mp (congrArg (Join pin (vertex pin (edge pin v i) false)) he) (refl pin _)
  · exact Eq.mp (congrArg (Join pin (vertex pin (edge pin v i) false)) he) (adjacent pin _)


end Flow

end Holant.Channel.Filtration