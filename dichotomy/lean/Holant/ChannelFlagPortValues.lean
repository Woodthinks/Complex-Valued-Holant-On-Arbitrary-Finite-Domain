import Holant.ChannelFlagWordLabels

/-! Every occupied physical row corresponds to a unique tuple of local sectors and slots. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Pauli.Sites.Selection
open Matrix Finset Channel Gauge Cook.Directed Conditional Slot Change Assembly
open Channel.Filtration.Controlled
open scoped Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {p : Σ v, I v}

open Channel.Filtration Channel.Filtration.ReplayOp
open Holant.Pauli.Torus
variable [DecidableEq D] {W : N.Selection} {A : W.Diagonal r} {F : W.Slots}
    {pin : (Σ s,I s) ≃ C × Bool}

namespace Plan.Viewed
open Slot.Array
variable {P : Plan pin A F} (B : P.Viewed)

open Channel.Filtration.Physical (Input)

theorem all_rows (v : V) (y : I v → D)
    (x : ∀ i,(W.item ⟨v,i⟩).Index)
    (hx : ∀ i,B.loc ⟨v,i⟩ (x i) = y i) :
    ∃ a z,B.word v a z = y := by
  let a : W.LabelsAt v := fun i => (x i).1
  let z : Config (W.Row v a) := fun j => (x j.1).2 j.2
  exact ⟨a,z,funext fun i => hx i⟩

theorem single_row (h : Aligned N.sides pin) {q : Σ s,I s} {d : D}
    (hd : d ∈ Set.range (N.code q)) : d ∈ Set.range (B.loc q) := by
  have he : Set.range (B.loc q) = Set.range (P.loc (pin q).1) :=
    Function.Surjective.range_comp (B.rename q).index.surjective _
  rw [he,P.range]
  rw [← Toral.active_port h] at hd
  exact hd

theorem covered (h : Aligned N.sides pin)
    (z : ∀ s, Config (Holant.Pauli.Local I N.Kept s) → ℂ) (v : V) (y : I v → D)
    (hy : Many.Local.act pin P.u (N.pad z) v y ≠ 0) : ∃ a x,B.word v a x = y := by
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero hy
  obtain ⟨a,he,_⟩ := N.pad_ne z (right_ne_zero_of_mul hx)
  have hm (i : I v) : y i ∈ Set.range (B.loc ⟨v,i⟩) := by
    let q := Sigma.mk v i
    have hh : Fiber.entry (P.u (pin q).1) (pin q).2 (y i) (x i) ≠ 0 :=
      fun hz => left_ne_zero_of_mul hx (prod_eq_zero (mem_univ i) hz)
    have hl : r.refined pin (pin q).1 (y i) = r.refined pin (pin q).1 (x i) := by
      cases hi : (pin q).2 <;> rw [hi] at hh
      · exact (P.preserves _).1 _ _ hh
      exact ((P.preserves _).2 _ _ hh).symm
    have hi : N.code q (a i) = x i := congrFun he i
    apply B.single_row h
    by_contra hn
    exact r.refined_notin h q hn ⟨a i,by rw [← r.refined_code h q,hi,hl]⟩
  choose u hu using hm
  exact B.all_rows v y u hu

theorem unique_labels (v : V) {a b : W.LabelsAt v} {x : Config (W.Row v a)}
    {y : Config (W.Row v b)} (h : B.word v a x = B.word v b y) : a = b := by
  funext i
  exact congrArg Sigma.fst ((B.loc ⟨v,i⟩).injective (congrFun h i))

end Plan.Viewed
end Holant.Pauli.Sites.Selection
