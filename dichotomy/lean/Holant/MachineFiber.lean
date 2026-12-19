import Holant.MachinePolarClosure
import Holant.ClassicalRows

/-!
# Direction classes of a translated fiber

If two live fibers agree up to a scalar, their displacement preserves
the direction of every live fiber. Congruence follows by applying the
three displacements separately.
-/

set_option autoImplicit false
namespace Holant.Oracle.Polar
open ClassicalSum

variable {G T K : Type} [AddCommGroup G] [AddCommGroup T] [Field K]
variable (u : T →+ G) (f : G → K) (x : G)
def fiber (a : T) := f (x+u a)
variable {f x} {y z : G} (h : Regular f)
include h

theorem Regular.fiber_stable (hx : Live (fiber u f x)) (hy : Live (fiber u f y))
    (hz : Live (fiber u f z)) : Live (fiber u f (x-y+z)) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  obtain ⟨c,hc⟩ := hz
  refine ⟨a-b+c,?_⟩
  rw [fiber,map_add,map_sub,show x-y+z+(u a-u b+u c) = x+u a-(y+u b)+(z+u c) by abel]
  exact h.stable ha hb hc

theorem Regular.fiber_shift (hx : Live (fiber u f x))
    (hz : Live (fiber u f z)) (hxy : Proportional (fiber u f x) (fiber u f y)) :
    Proportional (fiber u f z) (fiber u f (z+(y-x))) := by
  obtain ⟨c,hc,eq⟩ := hxy
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hz
  unfold fiber at ha hb eq
  have e (t : T) : f (x+u t+(y-x)) = c * f (x+u t) := by
    rw [show x+u t+(y-x)=y+u t by abel,eq]
  have hd : f (x+u a+(y-x)) ≠ 0 := by rw [e]; exact mul_ne_zero hc ha
  have hU : Uniform u f (x+u a) (y-x) := by
    intro t ht
    rw [add_assoc,← map_add] at ht ⊢
    rw [ratio,ratio,e,e,mul_div_cancel_right₀ _ ht,mul_div_cancel_right₀ _ ha]
  have hV := h.uniform_transport u ha hd hU hb
  refine ⟨ratio f (y-x) (z+u b),div_ne_zero (h.move ha hd hb) hb,?_⟩
  intro t
  rw [fiber,fiber,show z+(y-x)+u t=z+u t+(y-x) by abel]
  by_cases h0 : f (z+u t) = 0
  · rw [h.zero ha hd h0,h0,mul_zero]
  have id : z+u b+u (t-b) = z+u t := by rw [map_sub]; abel
  have q := hV (t-b) (by rwa [id])
  rw [id] at q
  rw [← q,ratio,div_mul_cancel₀ _ h0]

variable [DecidableEq K] {l : List T} (hl : ∀ a, a ∈ l)
include hl

theorem Regular.fiber_direction (hx : Live (fiber u f x)) (hy : Live (fiber u f y))
    (hz : Live (fiber u f z)) (eq : direction l (fiber u f x) = direction l (fiber u f y)) :
    direction l (fiber u f z) = direction l (fiber u f (z+(y-x))) :=
  (h.fiber_shift u hx hz (of_direction_eq hl hx hy eq)).direction_eq

theorem Regular.fiber_congruence {a b c : G}
    (hx : Live (fiber u f x)) (hy : Live (fiber u f y)) (hz : Live (fiber u f z))
    (ha : Live (fiber u f a)) (hb : Live (fiber u f b)) (hc : Live (fiber u f c))
    (e : direction l (fiber u f x) = direction l (fiber u f a))
    (r : direction l (fiber u f y) = direction l (fiber u f b))
    (s : direction l (fiber u f z) = direction l (fiber u f c)) :
    direction l (fiber u f (x-y+z)) = direction l (fiber u f (a-b+c)) := by
  have t := h.fiber_direction u hl hx ha (h.fiber_stable u hx hy hz) e
  have v := h.fiber_direction u hl hb hy (h.fiber_stable u ha hy hz) r.symm
  have w := h.fiber_direction u hl hz hc (h.fiber_stable u ha hb hz) s
  rw [show x-y+z+(a-x)=a-y+z by abel] at t
  rw [show a-y+z+(y-b)=a-b+z by abel] at v
  rw [show a-b+z+(c-z)=a-b+c by abel] at w
  exact t.trans (v.trans w)

end Holant.Oracle.Polar
