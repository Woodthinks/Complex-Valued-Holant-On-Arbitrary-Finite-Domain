import Framework.JointMask

/-! A mask on the graph need only respect the indicated pairs or the three equal legs. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace Holant.Framework.Examples
open BinaryCode Structure Switching

def allowed : (i : Tag) → (Fin (ar .triple i) → K) → Prop
  | none => fun x : Fin 2 → K => x 0=x 1
  | some 0 => fun x : Fin 2 → K => x 0=x 1
  | some 1 => fun x : Fin 2 → K => x 0=x 1
  | some 2 => fun x : FourBits => x 0=x 1 ∧ x 2=x 3
  | some 3 => Good

theorem strand_switch (w : FourBits) (x y : Fin 4 → D) :
    strand (Prod.snd ∘ x)*strand (Prod.snd ∘ y) =
      strand (Prod.snd ∘ swap w x y)*strand (Prod.snd ∘ swap w y x) := by
  simp only [strand,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases e : w i=1 <;> simp [swap,e,mul_comm]

theorem triple_switch (w : FourBits) (x y : Fin 4 → D) (h : Good w) :
    triple (Prod.fst ∘ x)*triple (Prod.fst ∘ y) =
      triple (Prod.fst ∘ swap w x y)*triple (Prod.fst ∘ swap w y x) := by
  let a := fun z : Fin 4 → D => if (z 0).1=0 then 1 else (0:ℕ)
  let b := fun z : Fin 4 → D => if (z 1).1=(z 2).1 ∧ (z 2).1=(z 3).1 then 1 else (0:ℕ)
  have k (z : Fin 4 → D) : triple (Prod.fst ∘ z)=a z*b z := by
    simp [a,b,triple,ite_and]
    split_ifs <;> rfl
  simp only [k,mul_mul_mul_comm (a _) (b _) (a _) (b _)]
  congr 1
  · by_cases n : w 0=1 <;> simp [a,swap,n,mul_comm]
  · by_cases n : w 3=1 <;> simp [b,swap,h.1,h.2,n,mul_comm]

theorem pair_switch (w : FourBits) (x y : Fin 4 → D) (h : w 0=w 1 ∧ w 2=w 3) (p : D → K) :
    pairs (p ∘ x)*pairs (p ∘ y)=pairs (p ∘ swap w x y)*pairs (p ∘ swap w y x) := by
  let a := fun z : Fin 4 → D => equal2 (fun i => p (z i.castSucc.castSucc))
  let b := fun z : Fin 4 → D => equal2 (fun i => p (z i.succ.succ))
  have k (z : Fin 4 → D) : pairs (p ∘ z)=a z*b z := by
    change (if p (z 0)=p (z 1) ∧ p (z 2)=p (z 3) then 1 else 0) =
      (if p (z 0)=p (z 1) then 1 else 0)*(if p (z 2)=p (z 3) then 1 else 0)
    simp [ite_and]
    split_ifs <;> rfl
  simp only [k,mul_mul_mul_comm (a _) (b _) (a _) (b _)]
  congr 1
  · by_cases n : w 1=1 <;> simp [a,equal2,swap,h.1,n,mul_comm]
  · by_cases n : w 3=1 <;> simp [b,equal2,swap,h.2,n,mul_comm]

theorem binary_accept (f : (Fin 2 → D) → ℂ) {w : Fin 2 → K} (h : w 0=w 1) : Accepts f w := by
  intro x y
  have m (i : Fin 2) : w i=w 1 := by fin_cases i;exact h;rfl
  by_cases n : w 1=1
  · have e (u v : Fin 2 → D) : swap w u v=u := by funext j;rw [swap,m,ite_eq_left n]
    rw [e,e]
  have e (u v : Fin 2 → D) : swap w u v=v := by funext j;rw [swap,m,ite_eq_right n]
  rw [e,e,mul_comm]

theorem allowed_accept (r : Row) (i : Tag) {w} (m : allowed i w) :
    Accepts (data r .triple i) w := by
  rcases i with _|i
  · exact binary_accept _ m
  fin_cases i
  · exact binary_accept _ m
  · exact binary_accept _ m
  · change FourBits at w
    change Accepts (D := D) (A := Fin 4) _ w
    intro x y
    let p := fun z : Fin 4 → D => (pairs (Prod.fst ∘ z):ℂ)*(pairs (Prod.snd ∘ z):ℂ)
    change p x*p y=p (swap w x y)*p (swap w y x)
    unfold p
    conv_rhs => rw [mul_mul_mul_comm]
    rw [mul_mul_mul_comm,
      ← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul,← Nat.cast_mul,
      pair_switch w x y m Prod.fst,pair_switch w x y m Prod.snd]
    simp only [Nat.cast_mul]
  change FourBits at w
  change Accepts (D := D) (A := Fin 4) _ w
  intro x y
  let t := fun z : Fin 4 → D => (triple (Prod.fst ∘ z):ℂ)*strand (Prod.snd ∘ z)
  change t x*t y=t (swap w x y)*t (swap w y x)
  unfold t
  conv_rhs => rw [mul_mul_mul_comm]
  rw [mul_mul_mul_comm,
    ← Nat.cast_mul,← Nat.cast_mul,triple_switch w x y m,strand_switch]

end Holant.Framework.Examples
