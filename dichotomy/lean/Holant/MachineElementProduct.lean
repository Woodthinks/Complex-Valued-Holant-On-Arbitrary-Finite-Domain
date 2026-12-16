import Holant.MachineElement

/-! Products in a fixed integral basis, with a proof that intermediate
coordinate vectors have polynomial bit length. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
variable {A : Type} [CommRing A] {d : ℕ}

def width (B : Frame d A) (u : A) := (mass B u).bits.length

theorem width_mul (B : Frame d A) (u v : A) :
    width B (u*v) ≤ width B u + width B v + (scale B).bits.length :=
  (Binary.size_mono (mass_product B u v)).trans
    ((Binary.size_mul _ _).trans (Nat.add_le_add_right (Binary.size_mul _ _) _))

theorem width_prod {n k : ℕ} {B : Frame d A} (u : Fin n → A)
    (h : ∀ i, width B (u i) ≤ k) :
    width B (∏ i, u i) ≤ width B 1 + n * (k + (scale B).bits.length) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ,mul_comm,Nat.succ_mul,← Nat.add_assoc]
    have e := width_mul B (∏ i : Fin n, u i.succ) (u 0)
    exact e.trans (by
      have := ih (fun i => u i.succ) (fun i => h i.succ)
      have := h 0
      omega)

namespace Element
variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {n : X → ℕ} {B : Frame d A}

theorem uniform {v : Range n → A} (hn : Unary ε ok enc n)
    (h : Element ε ok (atIndex enc n) B v) :
    ∃ k : X → ℕ, PolyCost (fun x => (enc x).length) k ∧
      ∀ x (i : Fin (n x)), width B (v ⟨x,i⟩) ≤ k x :=
  Builds.uniform hn h.magnitude

theorem product (f : (x : X) → Fin (n x) → A)
    (hn : Unary ε ok enc n) (hf : Element ε ok (atIndex enc n) B (fun y => f y.1 y.2)) :
    Element ε ok enc B (fun x => ∏ i, f x i) := by
  obtain ⟨k,hk,hb⟩ := uniform hn hf
  let acc := fun x t => ((List.ofFn (f x)).take t).prod
  have step (x) (i : Fin (n x)) : acc x (i.val+1) = acc x i.val * f x i := by
    unfold acc
    rw [List.take_succ_eq_append_getElem (by simp)]
    simp
  have c := PolyCost.const (fun x => (enc x).length)
  have w := (c (width B 1)).add (hn.size.mul (hk.add (c (scale B).bits.length)))
  have len := (c d).mul (((c 2).mul (((c 3).mul w).add (c 1))).add (c 1))
  have h : Element ε ok enc B (fun x => acc x (n x)) := by
    apply parse
    apply Builds.scan (fun x t => write B (acc x t)) hn (Builds.const _ (write B 1)) ?_ len ?_
    · intro Y code a j hj ha hi hs
      let i := fun y => (⟨j y,hj y⟩ : Fin (n (a y)))
      have r := hf.read (fun y => ⟨a y,i y⟩) (Builds.argument a i ha hi)
      have z : Element ε ok code B (fun y => acc (a y) (j y)) := parse hs
      exact ((z.mul r).cong (fun y => (step (a y) (i y)).symm)).build
    · intro x j hj
      have e : width B (acc x j) ≤ width B 1 + j * (k x + (scale B).bits.length) := by
        induction j with
        | zero => simp [acc]
        | succ j ih =>
          rw [step x ⟨j,hj⟩,Nat.succ_mul,← Nat.add_assoc]
          apply (width_mul _ _ _).trans
          rw [Nat.add_assoc _ (width B (f x _))]
          exact Nat.add_le_add (ih (by omega)) (Nat.add_le_add_right (hb x _) _)
      have hg := e.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
      exact (write_length _ _).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hg) _)) _))
  exact h.cong (fun x => by simp [acc,List.take_of_length_le (by simp :
    (List.ofFn (f x)).length ≤ n x),Fin.prod_ofFn])

theorem pow {f : X → A} (h : Element ε ok enc B f) (hn : Unary ε ok enc n) :
    Element ε ok enc B (fun x => f x ^ n x) := by
  apply (product (fun x _ => f x) hn (h.read Sigma.fst (.base _ _))).cong
  intro x
  simp

theorem product_fixed {I : Type} [Fintype I] {u : X → I → A}
    (h : ∀ i, Element ε ok enc B (fun x => u x i)) :
    Element ε ok enc B (fun x => ∏ i, u x i) := by
  classical
  suffices e : ∀ s : Finset I, Element ε ok enc B (fun x => ∏ i ∈ s, u x i) from e _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using const (ε := ε) (ok := ok) enc B 1
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

end Element
end Holant.Oracle
