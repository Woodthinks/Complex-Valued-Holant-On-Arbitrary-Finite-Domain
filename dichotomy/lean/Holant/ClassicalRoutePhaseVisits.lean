import Holant.ClassicalRoutePrimitive

/-! Exactly one incoming phase in each complete primitive period is
recorded as a visit to its chosen cut. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Pauli.Route

def markedVisit (p : ℕ) (a : ℕ × Bool) : Bool := !a.2 && decide (p ∣ a.1)

private theorem count_divisible_period {p : ℕ} (hp : 0 < p) (m : ℕ) :
    (List.range (p*m)).countP (fun i => decide (p ∣ i)) = m := by
  have single : (List.range p).countP (fun i => decide (p ∣ i)) = 1 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [List.range_succ_eq_map,List.countP_cons,List.countP_map]
    have h : (List.range k).countP (fun i => decide (k+1 ∣ i+1)) = 0 := by
      apply List.countP_eq_zero.mpr
      intro i hi he
      have hd : k+1 ∣ i+1 := of_decide_eq_true he
      have hle := Nat.le_of_dvd (Nat.succ_pos i) hd
      have hlt := List.mem_range.mp hi
      omega
    change (List.range k).countP (fun i => decide (k+1 ∣ i+1)) + (if decide (k+1 ∣ 0) then 1 else 0) = 1
    rw [h]
    simp only [dvd_zero,decide_true,ite_true,Nat.zero_add]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,List.range_add,List.countP_append,ih,List.countP_map]
    have e : (List.range p).countP ((fun i => decide (p ∣ i)) ∘ (p*m + ·)) =
        (List.range p).countP (fun i => decide (p ∣ i)) := by
      apply List.countP_congr
      intro i _
      have hd : p ∣ p*m := dvd_mul_right _ _
      simp only [Function.comp_apply,decide_eq_true_eq]
      exact (Nat.dvd_add_iff_right hd).symm
    rw [e,single]

theorem count_marked_visits {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((List.range (p*m)).flatMap (fun i => [(i,false),(i+1,true)])).countP (markedVisit p) = m := by
  have eq (n : ℕ) : ((List.range n).flatMap (fun i => [(i,false),(i+1,true)])).countP (markedVisit p) =
      (List.range n).countP (fun i => decide (p ∣ i)) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ,List.flatMap_append,List.countP_append,ih,List.countP_append]
      by_cases h : p ∣ n <;> simp [markedVisit,h]
  rw [eq,count_divisible_period hp]

end Holant.Pauli.Route

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed
open Holant.Pauli.Route
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  {he : ∀ p, N.e p = Equiv.refl D}
  (H : Pauli.Physical S) (hf : W.Flat f)
  (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p)) (hr : W.Recurrent f)

theorem CountedTravel.trace_eq_iff_period_dvd {x y : W.Unregistered f}
    {M : Matrix (SpaceAt x.val) (SpaceAt y.val) ℂ} {n : ℕ} (g : CountedTravel W f x.val y.val M n) :
    Unregistered.trace hf hs y = Unregistered.trace hf hs x ↔
      Unregistered.primitive (he := he) H hf hs hr x ∣ n := by
  rw [g.trace_shift (he := he) H hf hs x.property y.property]
  constructor
  · intro h
    exact Unregistered.primitive_dvd (he := he) H hf hs hr x n (congrFun h)
  rintro ⟨m,rfl⟩
  exact funext (fun k => Unregistered.repeat_primitive (he := he) H hf hs hr x k m)

end Holant.Pauli.Sites.Selection
