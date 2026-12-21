import Framework.LocalPairs

/-! Combining two pairings at a triple. At most three masks have to be tested. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Framework.Examples
open BinaryCode Structure

def Good (x : FourBits) : Prop := x 1=x 2 ∧ x 2=x 3

def joint {A : Type} (a : K) (x y : A → K) : A → K :=
  fun j => if x j=a ∧ y j=a then 1 else 0

def Proper (x : FourBits) : Prop :=
  let s := Finset.univ.filter (fun i => x i=1)
  0 < s.card ∧ s.card < 4

theorem is_proper (i : Fin 4) (n : 0 ≠ i) : Proper (bits {0,i}) := by
  unfold Proper
  revert i
  decide

theorem joint_proper (a : K) (i j : Fin 4) (p : 0 ≠ i) (q : 0 ≠ j) :
    Proper (joint a (bits {0,i}) (bits {0,j})) := by
  unfold Proper
  revert a i j
  decide

theorem distinct_tail {x : FourBits} {i : Fin 3} (h : x ∈ matching i) (n : ¬Good x)
    (j : Fin 3) (b : i ≠ j) : x j.succ ≠ x 0 := by
  obtain ⟨l,r⟩ := h
  change x (turn i 0)=x (turn i 1) at l
  change x (turn i 2)=x (turn i 3) at r
  unfold Good at n
  fin_cases i <;> fin_cases j <;> try exact (b rfl).elim
  all_goals
    simp [turn] at l r ⊢
    grind

theorem joint_good {x y : FourBits} {i j : Fin 3} (h : x ∈ matching i) (k : y ∈ matching j)
    (m : ¬Good x) (n : ¬Good y) (u : i ≠ j) (a : x 0=y 0) : Good (joint (x 0) x y) := by
  have b (l : Fin 3) : joint (x 0) x y l.succ=0 := by
    apply ite_eq_right
    rintro ⟨e,f⟩
    exact u ((by_contra fun q => distinct_tail h m l q e : i=l).trans
      (by_contra fun q => distinct_tail k n l q (f.trans a) : j=l).symm)
  exact ⟨(b 0).trans (b 1).symm,(b 1).trans (b 2).symm⟩

theorem twice (z : Fin 3 → K) : ∃ i j, i ≠ j ∧ z i=z j := by
  have t : ∀a b c : K, a=b ∨ a=c ∨ b=c := by decide
  rcases t (z 0) (z 1) (z 2) with u|u|u
  · exact ⟨0,1,by decide,u⟩
  · exact ⟨0,2,by decide,u⟩
  · exact ⟨1,2,by decide,u⟩

end Holant.Framework.Examples
