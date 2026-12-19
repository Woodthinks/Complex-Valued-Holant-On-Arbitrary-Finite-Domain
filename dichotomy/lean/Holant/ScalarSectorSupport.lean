import Holant.ScalarSectorRead
import Holant.ChannelFlagBooksSpin
import Holant.ChannelFlagPortValues
import Holant.ScalarBookBranches

/-! Active indices on an edge occur in exactly one displayed sector.
If local tensors vanish outside the active indices, summing the displayed
sector values counts every surviving assignment once. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Many.Local
open scoped Classical

variable {C D V R : Type} [Fintype C] [Fintype D] [Fintype V] [CommSemiring R]
  {I : V → Type} (pin : (Σ v,I v) ≃ C × Bool)

theorem sum_labelled [DecidableEq C] {B : C → Type} [∀ c, Fintype (B c)]
    (M : ∀ c, B c → D → Prop) [∀ c j x, Decidable (M c j x)]
    (unique : ∀ c x j j', M c j x → M c j' x → j = j')
    (f : ∀ v, (I v → D) → R)
    (support : ∀ x : C → D, (∏ v, f v (layout pin (x,x) v)) ≠ 0 →
      ∀ c, ∃ j, M c j (x c)) :
    (∑ a : ∀ c, B c, labelledSum pin B M a f) =
      ∑ x : C → D, ∏ v, f v (layout pin (x,x) v) := by
  unfold labelledSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr (by ext; simp) fun x _ => ?_
  by_cases h : (∏ v, f v (layout pin (x,x) v)) = 0
  · simp [h]
  choose a ha using support x h
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _),ite_eq_left ha]
  intro y _ hy
  exact ite_eq_right (fun hh => hy (funext fun c => unique c _ _ _ (hh c) (ha c)))

end Holant.Many.Local

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Conditional Slot Change Assembly Cook.Directed Torus
open Channel.Filtration.Controlled
open Channel.Filtration.Physical (Input)
open Channel.Filtration.Local (Directions)
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} [DecidableEq D]
  {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
  {pin : (Σ v,I v) ≃ C × Bool} {P : Plan pin A F} (B : P.Viewed)

include B in
theorem placed_coordinate (h : Aligned N.sides pin)
    (z : ∀ v, Config (Holant.Pauli.Local I N.Kept v) → ℂ)
    (v : V) (x : I v → D) (hx : Many.Local.act pin P.u (N.pad z) v x ≠ 0) (i : I v) :
    x i ∈ Set.range (P.loc (pin ⟨v,i⟩).1) := by
  obtain ⟨a,y,hy⟩ := B.covered h z v x hx
  let q := Sigma.mk v i
  exact ⟨(B.rename q).index ⟨a i,fun j => y ⟨i,j⟩⟩,(congrFun hy i)⟩

end Holant.Pauli.Sites.Selection.Plan.Viewed
