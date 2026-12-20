import Holant.MachineRouteFlattenReindex

/-! An incidence-preserving word equivalence induces the exact pair
and spectator equivalences used by the route flattening. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Pauli.Change
open scoped Classical

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  {B : J → Type} [∀ j,Fintype (B j)] [∀ j,Nonempty (B j)]
  (i j : I) (different : i ≠ j) (u v : J) (otherDifferent : u ≠ v)
  (first : A i ≃ B u) (second : A j ≃ B v) (word : Config A ≃ Config B)
  (firstRead : ∀ x,word x u = first (x i))
  (secondRead : ∀ x,word x v = second (x j))
  (restRead : ∀ x y,(∀ k,k ≠ i → k ≠ j → x k = y k) →
    ∀ k,k ≠ u → k ≠ v → word x k = word y k)

private def pairSample (z : PairRest (D:=A) i j) : Config A :=
  (pairWord (D:=A) i j different).symm ((Classical.arbitrary _,Classical.arbitrary _),z)

def pairRestMap (z : PairRest (D:=A) i j) : PairRest (D:=B) u v :=
  fun k => word (pairSample i j different z) k.val

/-- The full word equivalence is already enough to prove this spectator
map bijective once its coordinates ignore the two selected slots. -/
def pairRestEquiv : PairRest (D:=A) i j ≃ PairRest (D:=B) u v := by
  apply Equiv.ofBijective (pairRestMap i j different u v word)
  constructor
  · intro a b eq
    let x := pairSample i j different a
    let y := pairSample i j different b
    have same : word x = word y := by
      funext k
      by_cases hi : k = u
      · subst k
        rw [firstRead,firstRead]
        have hx := pairWord_coordinates (D:=A) i j different (Classical.arbitrary _) (Classical.arbitrary _) a
        have hy := pairWord_coordinates (D:=A) i j different (Classical.arbitrary _) (Classical.arbitrary _) b
        exact congrArg first (hx.1.trans hy.1.symm)
      by_cases hj : k = v
      · subst k
        rw [secondRead,secondRead]
        have hx := pairWord_coordinates (D:=A) i j different (Classical.arbitrary _) (Classical.arbitrary _) a
        have hy := pairWord_coordinates (D:=A) i j different (Classical.arbitrary _) (Classical.arbitrary _) b
        exact congrArg second (hx.2.1.trans hy.2.1.symm)
      · exact congrFun eq ⟨k,by simp [hi,hj]⟩
    have xy := word.injective same
    have xa := pairWord_coordinates (D:=A) i j different (Classical.arbitrary _) (Classical.arbitrary _) a
    have yb := pairWord_coordinates (D:=A) i j different (Classical.arbitrary _) (Classical.arbitrary _) b
    funext k
    exact ((xa.2.2 k).symm.trans (congrFun xy k.val)).trans (yb.2.2 k)
  · intro z
    let target := (pairWord (D:=B) u v otherDifferent).symm
      ((first (Classical.arbitrary _),second (Classical.arbitrary _)),z)
    let x := word.symm target
    let r : PairRest (D:=A) i j := fun k => x k.val
    have targetCoords := pairWord_coordinates (D:=B) u v otherDifferent
      (first (Classical.arbitrary _)) (second (Classical.arbitrary _)) z
    have ix : x i = Classical.arbitrary (A i) := by
      apply first.injective
      rw [← firstRead]
      simpa [x,target] using targetCoords.1
    have jx : x j = Classical.arbitrary (A j) := by
      apply second.injective
      rw [← secondRead]
      simpa [x,target] using targetCoords.2.1
    have sample : pairSample i j different r = x := by
      have hr := pairWord_coordinates (D:=A) i j different (Classical.arbitrary _) (Classical.arbitrary _) r
      funext k
      by_cases hi : k = i
      · subst k; exact hr.1.trans ix.symm
      by_cases hj : k = j
      · subst k; exact hr.2.1.trans jx.symm
      · exact hr.2.2 ⟨k,by simp [hi,hj]⟩
    refine ⟨r,?_⟩
    funext k
    change word (pairSample i j different r) k.val = z k
    rw [sample]
    simpa [x,target] using targetCoords.2.2 k

include restRead in
omit [(i : I) → Fintype (A i)] [(j : J) → Fintype (B j)] in
theorem pairRestEquiv_coordinates (a : A i) (b : A j) (z : PairRest (D:=A) i j) :
    word ((pairWord (D:=A) i j different).symm ((a,b),z)) =
      (pairWord (D:=B) u v otherDifferent).symm
        ((first a,second b),pairRestEquiv i j different u v otherDifferent first second word firstRead secondRead z) := by
  let x := (pairWord (D:=A) i j different).symm ((a,b),z)
  let y := (pairWord (D:=B) u v otherDifferent).symm
    ((first a,second b),pairRestEquiv i j different u v otherDifferent first second word firstRead secondRead z)
  have hx := pairWord_coordinates (D:=A) i j different a b z
  have hy := pairWord_coordinates (D:=B) u v otherDifferent (first a) (second b)
    (pairRestEquiv i j different u v otherDifferent first second word firstRead secondRead z)
  funext k
  by_cases hu : k = u
  · subst k; rw [firstRead,hx.1]; exact hy.1.symm
  by_cases hv : k = v
  · subst k; rw [secondRead,hx.2.1]; exact hy.2.1.symm
  · have same : ∀ t,t ≠ i → t ≠ j → x t = pairSample i j different z t := by
      intro t hi hj
      have h := pairWord_coordinates (D:=A) i j different (Classical.arbitrary _) (Classical.arbitrary _) z
      exact (hx.2.2 ⟨t,by simp [hi,hj]⟩).trans (h.2.2 ⟨t,by simp [hi,hj]⟩).symm
    have h := restRead x (pairSample i j different z) same k hu hv
    exact h.trans (hy.2.2 ⟨k,by simp [hu,hv]⟩).symm

end Holant.Oracle.Chart.Weyl
