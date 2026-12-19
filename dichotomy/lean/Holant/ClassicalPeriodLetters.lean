import Holant.ClassicalPeriodWord

/-!
# Equal-length words in two physical transfers

Each letter may be chosen independently at its own visit. In
particular the two comparison words share one register.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition

variable {X α D : Type} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  [Fintype D] [DecidableEq D] [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  {U : Placement α D X} {P : Op X} {A B E F : Map X X}

def PureLoop (P : Op X) (A : Map X X) : Prop := ∃ M, Step P P M A True

omit [DecidableEq X] in
theorem PureLoop.multiply (h : PureLoop P A) (g : PureLoop P B) : PureLoop P (A * B) := by
  obtain ⟨M,hm⟩ := h
  obtain ⟨N,hn⟩ := g
  exact ⟨M*N,by simpa only [and_self] using hm.comp hn⟩

theorem PureLoop.inverse (h : PureLoop P A) : CornerUnit (Y P) A := by
  obtain ⟨M,hm⟩ := h
  refine ⟨hm.anchor,last_anchor hm,?_⟩
  obtain ⟨N,hN,rfl⟩ := hm.pure trivial
  exact ⟨C N M,by rw [C_mul_C,hN.left],by rw [C_mul_C,hN.right]⟩

omit [DecidableEq X] in
theorem PureLoop.normalize (h : PureLoop P A) : Normalized A ∧ A ≠ 0 := by
  obtain ⟨_,hm⟩ := h
  exact ⟨normalized_step hm,map_live hm⟩

omit [DecidableEq X] [Fintype X] [DecidableEq D] [Nonempty D] in
theorem Both.letters (h : Both S U U A B) (he : E = A ∨ E = B) (hf : F = A ∨ F = B) :
    Both S U U E F := by
  obtain ⟨R,I,_,_,_,_,P,T,L,hp,hl,i,j,rfl,rfl⟩ := h
  refine ⟨R,I,inferInstance,inferInstance,inferInstance,inferInstance,P,T,L,hp,hl,?_⟩
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl
  · exact ⟨i,i,rfl,rfl⟩
  · exact ⟨i,j,rfl,rfl⟩
  · exact ⟨j,i,rfl,rfl⟩
  · exact ⟨j,j,rfl,rfl⟩

def word (A B : Map X X) (n j : ℕ) := A ^ (n-j) * B ^ j

theorem word_step (A B : Map X X) {n j : ℕ} (_hj : j ≤ n+1) :
    word A B (n+1) j = word A B n (j-1) * (if j = 0 then A else B) := by
  cases j with
  | zero => simp [word,pow_succ]
  | succ j =>
    simp only [word,Nat.succ_sub_succ_eq_sub,Nat.sub_zero,Nat.succ_ne_zero,↓reduceIte]
    rw [pow_succ,mul_assoc]

theorem word_one (A B : Map X X) {j : ℕ} (hj : j ≤ 1) :
    word A B 1 j = A ∨ word A B 1 j = B := by
  rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl <;> simp [word]

theorem PureLoop.word (h : PureLoop P A) (g : PureLoop P B) {n j : ℕ} (hn : 0 < n)
    (hj : j ≤ n) : PureLoop P (Route.word A B n j) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    by_cases hk : n = 0
    · subst n
      rcases word_one A B hj with he|he <;> rw [he] <;> assumption
    rw [word_step A B hj]
    apply (ih (by omega) (j := j-1) (by omega)).multiply
    split <;> assumption

theorem Both.word (H : Physical S) (h : Both S U U A B) {n j k : ℕ} (hn : 0 < n)
    (hj : j ≤ n) (hk : k ≤ n) : Both S U U (Route.word A B n j) (Route.word A B n k) := by
  induction n generalizing j k with
  | zero => omega
  | succ n ih =>
    by_cases hl : n = 0
    · subst n
      exact h.letters (word_one A B hj) (word_one A B hk)
    rw [word_step A B hj,word_step A B hk]
    apply Both.append H (ih (j := j-1) (k := k-1) (by omega) (by omega) (by omega))
    apply h.letters <;> split <;> simp

end Route

end Holant.Pauli

