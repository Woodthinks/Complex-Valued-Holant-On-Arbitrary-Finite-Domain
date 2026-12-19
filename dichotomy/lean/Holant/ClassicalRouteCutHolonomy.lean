import Holant.ClassicalPeriodEstimate

/-! A pure loop of any positive length forces the periodically selected
reference on its block to be pure. The exponent of the physical return
then works both for loop comparison and for one-period transport. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Pauli.Route

open Matrix Holant.Channel Holant.Cook.Directed Holant.ClassicalSum.Cycle.Transition Conditional
open scoped Classical

variable {X α D J : Type} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  [Fintype D] [DecidableEq D] [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  {U : Placement α D X} {P : J → Op X} {r : J → J → Map X X → Prop}

namespace Cut

theorem reference_of_loop (L : Cut S U P) (H : Physical S) {j : J} {q n : ℕ}
    {A B : Map X X} (hn : 0 < n) (hq : 0 < q) (hA : L.Reference n j A)
    (hB : L.walk q j j B) : L.Reference q j B := by
  obtain ⟨M,p,g⟩ := L.transfer hq hB
  refine ⟨hA.1,hB,M,?_⟩
  have hp : p := by
    by_contra hnp
    have ez := g.product hnp
    have hR := L.reference_power hA hq
    have hL := L.repeat_walk hB hn
    rw [Nat.mul_comm q n,ez,Choice.product_power g.start hn] at hL
    obtain ⟨M',hM'⟩ := hR.2.2
    have ht : Step (P j) (P j) M _ False := ⟨g.start,g.finish,
      fun h => h.elim,fun _ => rfl⟩
    exact Both.contradiction H (L.control (Nat.mul_pos hn hq) hR.2.1 hL) hM' ht hA.1
  exact (propext (iff_true_intro hp)) ▸ g

end Cut

namespace Rows

variable [Fintype J] [DecidableEq J]
  (s : Rows S U P r) (H : Physical S) (hP : Sectors P)
  (hf : ∀ x, ∃ y A, r x y A) (hb : ∀ y, ∃ x A, r x y A)
  {scale : ℕ} (w : Periodic S U P r scale)

abbrev modulus (X : Type) [Fintype X] := Fintype.card X ^ 4 + 1

theorem reference (j : J) {n : ℕ} {A : Map X X} (hn : 0 < n)
    (h : (s.cut H hP hf hb).Reference n j A) :
    (s.cut H hP hf hb).Reference (Route.length (Fintype.card X)) j (w.reference j) :=
  (s.cut H hP hf hb).reference_of_loop H hn (Route.length_pos _) h (w.closed j)

theorem loop_equation (j : J) {n : ℕ} {A : Map X X} (hn : 0 < n)
    (h : (s.cut H hP hf hb).Reference n j A) :
    A ^ (w.power * Route.length (Fintype.card X)) = (w.reference j) ^ (w.power * n) := by
  let q := Route.length (Fintype.card X)
  let m := modulus X
  have e := (s.cut H hP hf hb).period H (Route.length_pos _) (s.reference H hP hf hb w j hn h)
    hn h.2.1 (Nat.succ_pos _) (Nat.le_succ _)
  have ep := congrArg (fun B : Map X X => B ^ (2*q*scale*w.k)) e
  simp only [← pow_mul] at ep
  change A ^ (m.factorial * q * (2*q*scale*w.k)) =
    (w.reference j) ^ (m.factorial * n * (2*q*scale*w.k)) at ep
  have hw : w.power = m.factorial * (2*q) * scale * w.k := rfl
  rw [hw]
  convert ep using 2 <;> ring

theorem passage_equation (i j : J) {A : Map X X} {n m : ℕ} {B E : Map X X}
    (ha : r i j A) (hn : 0 < n) (hm : 0 < m)
    (hi : (s.cut H hP hf hb).Reference n i B) (hj : (s.cut H hP hf hb).Reference m j E) :
    (w.reference i) ^ w.power * A = A * (w.reference j) ^ w.power := by
  let q := Route.length (Fintype.card X)
  let b := modulus X
  have h : (s.cut H hP hf hb).walk 1 i j A := by
    change walk r 1 i j A
    rw [walk_one]
    exact ha
  have e := (s.cut H hP hf hb).covariance H (Route.length_pos _) (s.duplicate H hP hf hb) h
    (s.reference H hP hf hb w i hn hi) (s.reference H hP hf hb w j hm hj)
    (Nat.succ_pos _) (Nat.le_succ _)
  change (w.reference i) ^ (b.factorial*(2*q)) * A = A * (w.reference j) ^ (b.factorial*(2*q)) at e
  have hw : w.power = (b.factorial*(2*q)) * (scale*w.k) := by
    change b.factorial*(2*q)*scale*w.k = _
    rw [mul_assoc]
  have he (t : ℕ) : ((w.reference i) ^ (b.factorial*(2*q))) ^ t * A =
      A * ((w.reference j) ^ (b.factorial*(2*q))) ^ t := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ,pow_succ,Matrix.mul_assoc,e,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
  simpa only [hw,pow_mul (w.reference i) (b.factorial*(2*q)),
    pow_mul (w.reference j) (b.factorial*(2*q))] using he (scale*w.k)

end Rows
end Holant.Pauli.Route
