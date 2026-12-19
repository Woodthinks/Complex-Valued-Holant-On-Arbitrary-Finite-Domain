import Holant.ClassicalRoutePhaseAction

/-! A finite collection of physical toral directions can be applied by
one local phase table. Its slot actions are the products of the
individual phase actions. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix Gauge Corners Saturation
open scoped Classical

theorem angleGate_add {X : Type} [Fintype X] [DecidableEq X] (U : Rot X) (a b : X → ℝ) :
    angleGate U (a+b) = angleGate U a * angleGate U b := by
  rw [angleGate,angleGate,angleGate,rotateDiagonal_mul]
  exact congrArg (rotateDiagonal U) (funext fun x => angle_add (a x) (b x))

theorem angleGate_zero {X : Type} [Fintype X] [DecidableEq X] (U : Rot X) : angleGate U 0 = 1 := by
  rw [angleGate,← rotateDiagonal_one U]
  exact congrArg (rotateDiagonal U) (funext fun x => by simp [angleUnit])

theorem angleGate_list_sum {X : Type} [Fintype X] [DecidableEq X] (U : Rot X) (a : List (X → ℝ)) :
    angleGate U a.sum = (a.map (angleGate U)).prod := by
  induction a with
  | nil => exact angleGate_zero U
  | cons a as ih => rw [List.sum_cons,List.map_cons,List.prod_cons,angleGate_add,ih]

end Holant.Channel

namespace Holant.Pauli.Sites

open Matrix Holant.Channel Holant.Cook.Directed Holant.Channel.Filtration.Local
open Gauge Mixing
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} (r : N.Toral)

theorem Toral.phases_of_angles (z : ∀ p, N.Kept p → ℝ)
    (hz : ∀ p, z p ∈ toral (N.returnSet p) (r.Q p)) :
    ∃ t : ∀ v, Directions (r.localDirections v), ∀ v i, r.angles (t v) i = z ⟨v,i⟩ := by
  have h (p : Σ v,I v) : ∃ t : r.directions p, t.val ∘ r.a p = z p := by
    obtain ⟨x,hx,he⟩ := (r.names.names p).factor (hz p)
    exact ⟨⟨x,hx.1⟩,funext fun i => (he i).symm⟩
  choose t ht using h
  exact ⟨fun v i => t ⟨v,i⟩,fun v i => ht ⟨v,i⟩⟩

theorem Toral.phases_of_sum {J : Type} [Fintype J] (z : J → ∀ p, N.Kept p → ℝ)
    (hz : ∀ j p, z j p ∈ toral (N.returnSet p) (r.Q p)) :
    ∃ t : ∀ v, Directions (r.localDirections v), ∀ v i, r.angles (t v) i = ∑ j, z j ⟨v,i⟩ :=
  r.phases_of_angles (fun p => ∑ j, z j p) fun p => Submodule.sum_mem _ (fun j _ => hz j p)

end Holant.Pauli.Sites
