import Holant.MachineUntil

/-! Suffix recursion stopping on the first exception. -/

set_option autoImplicit false
namespace Holant.Oracle.Tape
variable {X : Type} {enc : X → Word} {A B E : X → Type}
variable {a : ∀ x, A x → Word} {b : ∀ x, B x → Word} {e : ∀ x, E x → Word}
variable {l : ∀ x, List (A x)} {m : X → ℕ}

theorem suffixExcept (h : Tape enc (fun x => array (a x)) l)
    (f : ∀ x, List (A x) → Except (E x) (B x))
    (init : Tape enc (fun x => err (e x) (b x)) (fun x => f x []))
    (halt : ∀ x t s u, f x s = .error u → f x (t::s) = .error u)
    (step : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, A (r y))
      (s : ∀ y, List (A (r y))) (w : ∀ y, B (r y)), Computes code (fun y => enc (r y)) →
      Tape code (fun y => a (r y)) v → Tape code (fun y => array (a (r y))) s →
      Tape code (fun y => b (r y)) w → (∀ y, f (r y) (s y) = .ok (w y)) →
      Tape code (fun y => err (e (r y)) (b (r y))) (fun y => f (r y) (v y :: s y)))
    (poly : PolyCost (fun x => (enc x).length) m)
    (size : ∀ x, ∀ k ≤ (l x).length, ∀ u, f x ((l x).drop k) = .ok u →
      (b x u).length ≤ m x) :
    Tape enc (fun x => err (e x) (b x)) (fun x => f x (l x)) := by
  let acc := fun x k => f x ((l x).drop ((l x).length - k))
  have seed : Tape enc (fun x => err (e x) (b x)) (fun x => acc x 0) :=
    init.cong (fun _ => by simp [acc])
  have eq (x : X) (k : ℕ) (hk : k < (l x).length) :
      acc x (k+1) = f x ((l x)[(l x).length - (k+1)]'(by omega) ::
        (l x).drop ((l x).length-k)) := by
    unfold acc
    rw [List.drop_eq_getElem_cons (show (l x).length-(k+1) < (l x).length by omega)]
    rw [show (l x).length-(k+1)+1 = (l x).length-k by omega]
  refine (scanExcept acc h.count seed ?_ ?_ poly
    (fun x _ _ => size x _ (Nat.sub_le _ _))).cong (fun x => by simp [acc])
  · intro x k hk u he
    rw [eq x k hk]
    exact halt _ _ _ _ he
  · intro Y code r k w hk hr hi hw he
    let i := fun y => (l (r y)).length - (k y + 1)
    have lt (y) : i y < (l (r y)).length := by unfold i; have := hk y; omega
    have g := h.read r hr
    have j : Counts code i := g.count.sub (hi.add (.const _ 1))
    have t := g.drop (g.count.sub hi)
    apply (step r _ _ _ hr (g.getElem j lt) t hw he).cong
    exact fun y => (eq _ _ (hk y)).symm

end Holant.Oracle.Tape
