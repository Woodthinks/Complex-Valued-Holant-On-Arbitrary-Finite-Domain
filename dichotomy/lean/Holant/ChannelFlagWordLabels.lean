import Holant.ChannelFlagPortReads
import Holant.ClassicalToralColumn

/-! The product chart at one vertex, with positions in their original order. -/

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

variable (v : V) (a : W.LabelsAt v)

abbrev rowFrame (F : W.Slots) (v : V) (a : W.LabelsAt v) (i : W.Positions v) :
    Rot (W.Row v a i) := F ⟨v,i.1⟩ (a i.1) i.2

def word : Config (W.Row v a) ↪ (I v → D) where
  toFun x i := B.loc ⟨v,i⟩ ⟨a i,group (W.grids v) a x i⟩
  inj' x y h := by
    apply (group (W.grids v) a).injective
    funext i
    exact eq_of_heq (Sigma.ext_iff.mp ((B.loc ⟨v,i⟩).injective (congrFun h i))).2

omit [DecidableEq D] in
theorem grouped_entry (x : Config (W.Row v a)) (z : I v → D) :
    (Slot.Array.chart (W.grids v) a * (kron (fun i => (rowFrame F v a i).val))ᴴ) z x =
      ∏ i, Profile.basis (F ⟨v,i⟩) (z i) ⟨a i,group (W.grids v) a x i⟩ := by
  let L := W.grids v
  let Q : ∀ t i, Rot ((L t).T (a t) i) := fun t i => F ⟨v,t⟩ (a t) i
  have e : kron (fun i => (rowFrame F v a i).val) =
      (kron (X := Grouped L a) (Y := Grouped L a)
        (fun t => kron (fun i => (Q t i).val))).submatrix (group L a) (group L a) :=
    grouped_kron L a Q
  rw [e,Slot.Array.chart,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,kron_star,kron_mul]
  rfl

theorem word_column (q : Σ v,I v) (x : (W.item q).Index) (d : D) :
    B.U q (B.loc q x) d = star (Profile.basis (F q) d x) := by
  have e := congrArg (fun Z => (B.U q)ᴴ * Z) (B.port q)
  rw [← Matrix.mul_assoc,B.iso,Matrix.one_mul] at e
  rw [e,mul_inc,Matrix.conjTranspose_apply,star_star]

theorem word_entry (f : Channel.Filtration.Physical.Input ℂ D I)
    (x : Config (W.Row v a)) :
    (Spin.M B.U v *ᵥ f v) (B.word v a x) =
      (kron (fun i => (rowFrame F v a i).val) *ᵥ W.ketAt f v a) x := by
  rw [ketAt,localKet,Matrix.mulVec_mulVec,← Matrix.conjTranspose_conjTranspose
    (kron (fun i => (rowFrame F v a i).val)),← Matrix.conjTranspose_mul]
  rw [Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct]
  refine sum_congr rfl fun z _ => ?_
  rw [Matrix.conjTranspose_apply,grouped_entry,star_prod]
  apply congrArg (· * f v z)
  exact prod_congr rfl fun i _ => B.word_column ⟨v,i⟩ ⟨a i,group (W.grids v) a x i⟩ (z i)

end Plan.Viewed
end Holant.Pauli.Sites.Selection
