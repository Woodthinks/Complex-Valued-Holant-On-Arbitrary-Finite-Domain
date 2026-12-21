import Framework.SignPropagation

/-! The propagated values cover all vertices of a connected component. If a solution exists with the chosen initial bit, propagation never assigns an incorrect value. -/
set_option autoImplicit false
set_option maxHeartbeats 1240000
noncomputable section
namespace Holant.Framework.Incidence
open Realification

variable {I V E : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype E] [Fintype V] [DecidableEq V]
variable (d : E → Bool)

theorem across (v : V) (b : Bool) (e : E) (a y : Bool)
    (h : (owner G (e,a),y) ∈ reach G d v b) :
    (owner G (e,!a),y ^^ d e) ∈ reach G d v b := by
  rw [← closed]
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨((e,a),y),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)

theorem coverage (c : Connected G) (v : V) (b : Bool) (w : V) :
    ∃ y : Bool, (w,y) ∈ reach G d v b := by
  let p (i : V) := ∃ y : Bool, (i,y) ∈ reach G d v b
  have e (i : E) : p (owner G (i,true)) ↔ p (owner G (i,false)) := by
    constructor
    · rintro ⟨y,h⟩
      exact ⟨_,across G d v b i true y h⟩
    rintro ⟨y,h⟩
    exact ⟨_,across G d v b i false y h⟩
  obtain ⟨a,h⟩ := c (fun i => decide (p i)) (fun i => by simp only [e])
  have k := (h w).trans (h v).symm
  exact of_decide_eq_true (k.trans (decide_eq_true (show p v from ⟨b,seed G d v b⟩)))

def Solution (x : V → Bool) :=
  ∀ i, (x (owner G (i,false)) ^^ x (owner G (i,true)))=d i

omit [Fintype V] in
theorem correct {x : V → Bool} (t : Solution G d x) (v : V) (n : ℕ)
    (p : V × Bool) (h : p ∈ spread G d v (x v) n) : x p.1=p.2 := by
  induction n generalizing p with
  | zero =>
    obtain rfl := Finset.mem_singleton.mp h
    rfl
  | succ n ih =>
    rw [spread,Function.iterate_succ_apply'] at h
    rcases Finset.mem_union.mp h with k|k
    · exact ih _ k
    obtain ⟨⟨⟨e,a⟩,y⟩,u,rfl⟩ := Finset.mem_image.mp k
    have l : x (owner G (e,a))=y := ih _ (Finset.mem_filter.mp u).2
    subst y
    change x (owner G (e,!a))=(x (owner G (e,a)) ^^ d e)
    rw [← t]
    cases a <;> simp [Bool.xor_comm,Bool.xor_left_comm]

def decode (v : V) (b : Bool) (w : V) : Bool := decide ((w,true) ∈ reach G d v b)

theorem finds (c : Connected G) {x : V → Bool} (t : Solution G d x) (v : V) :
    decode G d v (x v)=x := by
  funext w
  obtain ⟨y,h⟩ := coverage G d c v (x v) w
  have a : x w=y := correct G d t v _ _ h
  rw [decode,a]
  cases y
  · exact decide_eq_false fun u => Bool.false_ne_true (a.symm.trans (correct G d t v _ _ u))
  exact decide_eq_true h

end Holant.Framework.Incidence
