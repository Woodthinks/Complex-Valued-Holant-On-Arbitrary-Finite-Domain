import Framework.Pinned

/-! On an unmarked wiring the second coordinate is a positive scalar times equality, even with positive interaction vertices. -/
set_option autoImplicit false
set_option maxHeartbeats 870000
noncomputable section
namespace Holant.Framework.Examples
open BinaryCode Structure Matrix

variable {c : Kind} {v e : ℕ}

def tint (x : Fin 4 → K) : ℕ := pairs x*Bouquet.h id (x 0) (x 2)

def last : (c : Kind) → (Fin (wide c) → K) → ℕ
  | .hard => tint
  | .plain => pairs
  | .copy | .triple | .six => 0

def Ynat (c : Kind) : (i : Tag) → (Fin (ar c i) → K) → ℕ
  | none => equal2
  | some 0 => equal2
  | some 1 => equal2
  | some 2 => pairs
  | some 3 => last c

def Positive {n : ℕ} (f : (Fin n → K) → ℕ) (g : (Fin n → K) → ℂ) :=
  (∀ x, g x=(f x:ℂ)) ∧ Coherent f ∧ (∀ a, f (fun _ => a) ≠ 0) ∧
  ∀ x a, f (x+(fun _ => a))=f x

theorem light_y (i : Tag) (h : ¬special c i) : Positive (Ynat c i) (Y c i) := by
  have b : Positive equal2 (fun x => equal2 x) :=
    ⟨fun _ => rfl,(light_x (c := .plain) .F0 none (by decide)).1,
      by simp [equal2],by simp [equal2]⟩
  have p : Positive pairs (fun x => pairs x) :=
    ⟨fun _ => rfl,paired_dot,by simp [pairs],by simp [pairs]⟩
  rcases i with _|i
  · exact b
  fin_cases i
  · exact b
  · exact b
  · exact p
  cases c
  · exact p
  · exact (h ⟨rfl,rfl⟩).elim
  · exact (h ⟨rfl,rfl⟩).elim
  · exact (h ⟨rfl,rfl⟩).elim
  change Positive tint interact
  refine ⟨?_,?_,by simp [tint,pairs,Bouquet.h],by simp [tint,pairs,Bouquet.h]⟩
  · intro x
    simp [interact,tint,Bouquet.H]
  · intro x y a b
    exact paired_dot x y (left_ne_zero_of_mul a) (left_ne_zero_of_mul b)

theorem natural {G : Graph c v e Bool} (h : marked G=∅) (x : Bool → K) :
    G.eval (Y c) x = ((G.eval (Ynat c) x : ℕ) : ℂ) := by
  simp only [Wiring.eval,Wiring.term,Nat.cast_sum,Nat.cast_prod]
  refine Finset.sum_congr rfl fun u _ => Finset.prod_congr rfl fun w _ => ?_
  exact (light_y _ (no_mark h w)).1 _

theorem scalar_y {G : Graph c v e Bool} (h : marked G=∅) :
    ∃ β : ℂ, β ≠ 0 ∧ ∀ x, G.eval (Y c) x=if x false=x true then β else 0 := by
  have t w := light_y _ (no_mark h w)
  have k := fun a => constant_lift G (Ynat c) a (fun w => (t w).2.2.1 a)
  refine ⟨_,Nat.cast_ne_zero.mpr (k 0),fun x => ?_⟩
  rw [natural h]
  by_cases p : x false=x true
  · have d := invariant_shift G (Ynat c) (fun _ => x false) (fun _ => 0)
      (fun _ => x false) (fun w z => by rw [constant_port];exact (t w).2.2.2 _ _)
    rw [ite_eq_left p]
    rw [show (fun _ : Bool => (0:K))+(fun _ => x false)=x by
      funext i;cases i <;> simp [p]] at d
    rw [d]
  rw [ite_eq_right p,Nat.cast_eq_zero]
  by_contra n
  have d : x ≠ fun _ => 0 := fun u => p (by rw [u])
  have j {s u} (a : G.eval (Ynat c) s ≠ 0) (b : G.eval (Ynat c) u ≠ 0) :=
    independent G (Ynat c) (fun w => (t w).2.1) a b
  exact p (distinct_const _ _ (j n (k 0)) (j (k 0) n) d)

end Holant.Framework.Examples
