import Holant.MachineRegisteredSeedLetters

set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section

namespace Holant.Oracle.Chart.Seed
open Matrix JointFrame
open scoped Classical

variable {I L Ω : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] [Field Ω]
  {D : I → Type} {E : L → Type}
  [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Nonempty (D i)]
  [∀ k,Fintype (E k)] [∀ k,DecidableEq (E k)] [∀ k,Nonempty (E k)]

namespace Gauge

variable {x : (∀ i,D i) → Ω} {y : (∀ k,E k) → Ω} {free : I → Prop} {valid : L → Prop}
  {number : I ↪ L} {letter : ∀ i,D i ≃ E (number i)}
  {word : (∀ i,D i) ≃ (∀ k,E k)}
  {U V : ∀ k,Matrix (E k) (E k) Ω}
  (h : Gauge x y free valid number letter word U V)

def expand (B : ∀ i,Matrix (D i) (D i) Ω) (k : L) : Matrix (E k) (E k) Ω :=
  if a : ∃ i,number i = k then
    a.choose_spec ▸ h.letterMap a.choose (B a.choose)
  else 1

def pull (B : ∀ k,Matrix (E k) (E k) Ω) (i : I) : Matrix (D i) (D i) Ω :=
  h.letterPull i (B (number i))

omit [DecidableEq I] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (D i)] [∀ (i : I), Nonempty (D i)] [∀ (k : L), Nonempty (E k)] in
theorem expand_number (B : ∀ i,Matrix (D i) (D i) Ω) (i : I) :
    h.expand B (number i) = h.letterMap i (B i) := by
  have active : ∃ u,number u = number i := ⟨i,rfl⟩
  rw [expand,dite_eq_left active]
  have same (u : I) (a : number u = number i) :
      (a ▸ h.letterMap u (B u) : Matrix (E (number i)) (E (number i)) Ω) =
        h.letterMap i (B i) := by
    have e := number.injective a
    subst u
    rfl
  exact same _ active.choose_spec

omit [DecidableEq I] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (D i)] [∀ (i : I), Nonempty (D i)] [∀ (k : L), Nonempty (E k)] in
theorem expand_unused (B : ∀ i,Matrix (D i) (D i) Ω) (k : L)
    (absent : ∀ i,number i ≠ k) : h.expand B k = 1 := by
  rw [expand,dite_eq_right (not_exists.mpr absent)]

omit [DecidableEq I] [(i : I) → Fintype (D i)] [∀ (i : I), Nonempty (D i)] [∀ (k : L), Nonempty (E k)] in
theorem expand_off {s : Finset I} {B : ∀ i,Matrix (D i) (D i) Ω}
    (away : ∀ i,i ∉ s → B i = 1) (k : L) (notmem : k ∉ s.map number) :
    h.expand B k = 1 := by
  by_cases p : ∃ i,number i = k
  · obtain ⟨i,rfl⟩ := p
    rw [h.expand_number,away i (fun hi => notmem (Finset.mem_map.mpr ⟨i,hi,rfl⟩)),h.letter_one]
  · exact h.expand_unused B k (not_exists.mp p)

omit [Fintype I] [DecidableEq I] [(i : I) → Fintype (D i)] [∀ (i : I), Nonempty (D i)] [∀ (k : L), Nonempty (E k)] in
theorem pull_off {s : Finset L} {B : ∀ k,Matrix (E k) (E k) Ω}
    (away : ∀ k,k ∉ s → B k = 1) (i : I) (outside : number i ∉ s) : h.pull B i = 1 := by
  apply h.letter_injective i
  rw [pull,h.letter_right,away _ outside,h.letter_one]

omit [(i : I) → Fintype (D i)] [∀ (i : I), Nonempty (D i)] [∀ (k : L), Nonempty (E k)] in
theorem expand_single (i : I) (A : Matrix (D i) (D i) Ω) :
    h.expand (Function.update (fun j => (1 : Matrix (D j) (D j) Ω)) i A) =
      Function.update (fun k => (1 : Matrix (E k) (E k) Ω)) (number i) (h.letterMap i A) := by
  funext k
  by_cases p : k = number i
  · subst k
    rw [h.expand_number,Function.update_self,Function.update_self]
  · rw [Function.update_of_ne p]
    apply h.expand_off (s := {i})
    · intro j ne
      rw [Function.update_of_ne (show j ≠ i from fun eq => ne (by simp [eq]))]
    · simpa using p

omit [DecidableEq I] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (D i)] [∀ (i : I), Nonempty (D i)] [∀ (k : L), Nonempty (E k)] in
theorem pull_exact {B : ∀ k,Matrix (E k) (E k) Ω}
    (off : ∀ k,(∀ i,number i ≠ k) → B k = 1) : h.expand (h.pull B) = B := by
  funext k
  by_cases p : ∃ i,number i = k
  · obtain ⟨i,rfl⟩ := p
    rw [h.expand_number,pull,h.letter_right]
  · rw [h.expand_unused _ k (not_exists.mp p),off k (not_exists.mp p)]

end Gauge
end Holant.Oracle.Chart.Seed
