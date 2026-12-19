import Holant.MachineArraySlice

/-! Bounded recursion over an encoded list. A recursive value is
materialized at each stage, so a call to the previous stage is a read. -/

set_option autoImplicit false
namespace Holant.Oracle.Tape

variable {X : Type} {enc : X → Word} {n m : X → ℕ}
variable {A B : X → Type} {a : ∀ x, A x → Word} {b : ∀ x, B x → Word}
variable {l : ∀ x, List (A x)}

theorem scan (f : ∀ x, ℕ → B x) (hn : Counts enc n)
    (init : Tape enc b (fun x => f x 0))
    (step : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (k : Y → ℕ), (∀ y, k y < n (r y)) →
      Computes code (fun y => enc (r y)) → Counts code k →
      Tape code (fun y => b (r y)) (fun y => f (r y) (k y)) →
      Tape code (fun y => b (r y)) (fun y => f (r y) (k y+1)))
    (poly : PolyCost (fun x => (enc x).length) m)
    (size : ∀ x, ∀ k ≤ n x, (b x (f x k)).length ≤ m x) :
    Tape enc b (fun x => f x (n x)) :=
  Builds.scan (fun x k => b x (f x k)) hn init
    (fun r k hk hr hi hs => step r k hk hr hi hs) poly size

theorem suffixes (h : Tape enc (fun x => array (a x)) l) (f : ∀ x, List (A x) → B x)
    (init : Tape enc b (fun x => f x []))
    (step : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, A (r y))
      (s : ∀ y, List (A (r y))), Computes code (fun y => enc (r y)) →
      Tape code (fun y => a (r y)) v → Tape code (fun y => array (a (r y))) s →
      Tape code (fun y => b (r y)) (fun y => f (r y) (s y)) →
      Tape code (fun y => b (r y)) (fun y => f (r y) (v y :: s y)))
    (poly : PolyCost (fun x => (enc x).length) m)
    (size : ∀ x, ∀ k ≤ (l x).length, (b x (f x ((l x).drop k))).length ≤ m x) :
    Tape enc b (fun x => f x (l x)) := by
  let acc := fun x k => f x ((l x).drop ((l x).length - k))
  have seed : Tape enc b (fun x => acc x 0) := init.cong (fun _ => by simp [acc])
  refine (scan acc h.count seed ?_ poly
    (fun x _ _ => size x _ (Nat.sub_le _ _))).cong (fun x => by simp [acc])
  intro Y code r k hk hr hi hs
  let i := fun y => (l (r y)).length - (k y + 1)
  have lt (y) : i y < (l (r y)).length := by unfold i; have := hk y; omega
  have g := h.read r hr
  have j : Counts code i := g.count.sub (hi.add (.const _ 1))
  have t := g.drop (g.count.sub hi)
  apply (step r _ _ hr (g.getElem j lt) t hs).cong
  intro y
  unfold acc
  rw [List.drop_eq_getElem_cons (lt y)]
  have e : i y + 1 = (l (r y)).length - k y := by unfold i; have := hk y; omega
  rw [e]

theorem prefixes (h : Tape enc (fun x => array (a x)) l) (f : ∀ x, List (A x) → B x)
    (init : Tape enc b (fun x => f x []))
    (step : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, A (r y))
      (s : ∀ y, List (A (r y))), Computes code (fun y => enc (r y)) →
      Tape code (fun y => a (r y)) v → Tape code (fun y => array (a (r y))) s →
      Tape code (fun y => b (r y)) (fun y => f (r y) (s y)) →
      Tape code (fun y => b (r y)) (fun y => f (r y) (s y ++ [v y])))
    (poly : PolyCost (fun x => (enc x).length) m)
    (size : ∀ x, ∀ k ≤ (l x).length, (b x (f x ((l x).take k))).length ≤ m x) :
    Tape enc b (fun x => f x (l x)) := by
  let acc := fun x k => f x ((l x).take k)
  have seed : Tape enc b (fun x => acc x 0) := init.cong (fun _ => by simp [acc])
  refine (scan acc h.count seed ?_ poly size).cong (fun x => by simp [acc])
  intro Y code r k hk hr hi hs
  have g := h.read r hr
  apply (step r _ _ hr (g.getElem hi hk) (g.take hi) hs).cong
  exact fun y => congrArg (f (r y)) (List.take_concat_get' _ _ (hk y))

end Holant.Oracle.Tape
