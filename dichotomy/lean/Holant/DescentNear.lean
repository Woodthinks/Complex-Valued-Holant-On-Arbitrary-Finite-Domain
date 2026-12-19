import Holant.ChannelFlagOperator

/-! Orbit specialization is preserved by simultaneous scalar multiplication. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration.Packed
open Physical (Group)
open MvPolynomial Finset
open scoped Classical
variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {x y z : Tensor K C D}

def Specializes (x y : Tensor K C D) : Prop := ∀ p, equations x p → equations y p

theorem Specializes.eval_zero (h : Specializes x y) (p) (hp : equations x p) : eval y p = 0 := by
  simpa only [act_one] using h p hp 1

theorem Orbit.near (h : Orbit x y) : Specializes x y := by
  obtain ⟨g,rfl⟩ := h
  intro p hp a
  rw [← act_mul]
  exact hp _

theorem Specializes.trans (h : Specializes x y) (l : Specializes y z) : Specializes x z := fun p hp => l p (h p hp)

theorem act_const (g : Group K C D) (a : K) (x : Tensor K C D) :
    act g (a • x) = a • act g x := by
  funext i
  simp only [act,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

theorem Specializes.scale (h : Specializes x y) (a : K) : Specializes (a • x) (a • y) := by
  intro p hp g
  let q := eval₂Hom MvPolynomial.C (fun i => MvPolynomial.C a * X i) p
  have e (t : Tensor K C D) (u : Group K C D) :
      eval (act u t) q = eval (act u (a • t)) p := by
    unfold q
    rw [map_eval₂Hom,act_const]
    simp only [eval_C,map_mul,eval_X]
    rw [show (eval (act u t)).comp MvPolynomial.C = RingHom.id K from
      RingHom.ext fun b => eval_C b]
    rfl
  rw [← e]
  exact h q (fun u => (e x u).trans (hp u)) g

theorem Specializes.of_limit {T U : Many.Op C D} (h : U ∈ closure (Many.orbit T)) :
    Specializes (ofOperator T) (ofOperator U) := by
  intro p hp g
  rw [← ofOperator_act]
  exact equations_limit (Many.translate h g) p hp

end Holant.Channel.Filtration.Packed
