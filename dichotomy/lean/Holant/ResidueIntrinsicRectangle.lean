import Holant.ResidueIntrinsicSeparate
import Holant.ResidueIntrinsicReadback

/-! Three full proper marginals force every product transport
through the circuit to select precisely one projective letter. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Intrinsic
open Matrix Quadratic
open scoped Classical

variable {I k : Type} [Field k] [Fintype I] [DecidableEq I]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  {J : I → Type} [∀ i,Fintype (J i)]
  {s : Finset I} {j : I}

variable {free : I → Prop} {L : Letters D J k free}
  {x y : (∀ i,D i) → k} {α β : Type}

namespace TraceLaws
variable {i : I} (T : TraceLaws L x y)

theorem single_of_three (hi : i ∈ s) (hj : j ∉ s) (fj : free j) (fs : ∀ a ∈ s,free a)
    (alone : T.Rigid {j}) (all : T.Rigid s)
    (pair : T.Rigid (insert j {i})) (rest : T.Rigid (insert j (s.erase i)))
    {A : EndAt D k j} (present : Seed.Transported x j s A) : L.Line j A := by
  let P := Block.atLetter L fj
  let Q := Block.atLetter L (fs i hi)
  let R := Block.atWord L (s := s.erase i) (fun u hu => fs u (Finset.mem_erase.mp hu).2)
  have ij : i ≠ j := fun e => hj (e ▸ hi)
  have disj : Disjoint ({i} : Finset I) (s.erase i) := Finset.disjoint_singleton_left.mpr
    (Finset.notMem_erase _ _)
  have F : Separated x Q.flip.tensor P.tensor := by
    apply Q.flip.separate P T (by simp [ij])
    rw [Finset.union_comm,Finset.singleton_union]
    exact pair
  have G : Separated x R.flip.tensor P.tensor := by
    have outside : j ∉ s.erase i := fun e => hj (Finset.mem_erase.mp e).2
    apply R.flip.separate P T (Finset.disjoint_singleton_right.mpr outside)
    rw [Finset.union_comm,Finset.singleton_union]
    exact rest
  have H : Separated x Q.tensor R.tensor := by
    apply Q.separate R T disj
    rw [Finset.singleton_union,Finset.insert_erase hi]
    exact all
  have m := of_separation T.mass Q.inverse R.inverse (Q.commute R disj) F G H
    (fun a b c => R.flip.test Q.flip T c b P a)
    (fun b c b' c' => Q.compare R T b b' c c')
  refine transport_unique L.id₀ L.U hi L.unit ?_ (T.faithful alone fj) m present
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl | use
  · exact L.span _ fj
  exact L.span _ (fs _ use)

end TraceLaws

end Holant.Oracle.Chart.Intrinsic
