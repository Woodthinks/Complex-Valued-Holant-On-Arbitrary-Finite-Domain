import Holant.ChannelFlagProject
import Holant.ChannelFlagSeparation

/-!
# A finite-dimensional witness for strict degeneration

Each proper initial limit has an orbit relation which is nonzero
at the original tensor. Products of these relations exclude the
original tensor from the span of the orbit powers of any prescribed
finite family of strict limits.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

open Physical (Group)

namespace Powers


open MvPolynomial

variable {f h : Tensor K C D}

theorem transfer {S : Set (Tensor K C D)} (e : ∀ n, tensor n h ∈ space n S)
    (p : MvPolynomial (Word C D) K) (hp : ∀ t ∈ S, equations t p) : eval h p = 0 := by
  obtain ⟨m,hm⟩ := functionals p
  obtain ⟨L,hL⟩ := hm m le_rfl
  rw [← hL]
  apply LinearMap.mem_ker.mp
  apply (show space m S ≤ LinearMap.ker L from ?_) (e m)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨t,ht,g,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker,hL]
  exact hp t ht g

theorem equations_step [Infinite K] (e : Step f h) (p : MvPolynomial (Word C D) K)
    (hp : equations f p) : equations h p := by
  intro g
  exact transfer (S := {f}) (h := act g h)
    (fun n => by rw [← move_tensor]; exact invariant g (step_mem e n))
    p (by rintro u rfl; exact hp)

def change (g : Group K C D) :=
  eval₂Hom (MvPolynomial.C : K →+* MvPolynomial (Word C D) K)
    (fun x => ∑ y, MvPolynomial.C (kernel g x y) * X y)

theorem eval_change (g : Group K C D) (f : Tensor K C D) (p : MvPolynomial (Word C D) K) :
    eval f (change g p) = eval (act g f) p := by
  rw [change,map_eval₂Hom]
  have hc : (eval f).comp MvPolynomial.C = RingHom.id K := by ext; simp
  have hx : (fun x => eval f (∑ y, MvPolynomial.C (kernel g x y) * X y)) = act g f := by
    funext x
    simp [act]
  rw [hc,hx]
  rfl

theorem witness [IsAlgClosed K] (e : Step f h) (b : ¬ Orbit f h) :
    ∃ p, equations h p ∧ eval f p ≠ 0 := by
  obtain ⟨p,hp,z⟩ := separate (equations_step e) b
  unfold equations at z
  push Not at z
  obtain ⟨g,hg⟩ := z
  refine ⟨change g p,fun q => ?_,by rwa [eval_change]⟩
  rw [eval_change,← act_mul]
  exact hp _

theorem excludes [IsAlgClosed K] (S : Finset (Tensor K C D))
    (hs : ∀ t ∈ S, Step f t ∧ ¬ Orbit f t) :
    ∃ n, tensor n f ∉ space n (S : Set (Tensor K C D)) := by
  have hw : ∀ t : S, ∃ p, equations t.val p ∧ eval f p ≠ 0 :=
    fun t => witness (hs t.val t.property).1 (hs t.val t.property).2
  choose p hp hn using hw
  by_contra! he
  have hv : eval f (∏ t : S, p t) = 0 := by
    apply transfer he
    intro t ht g
    rw [map_prod]
    exact prod_eq_zero (mem_univ (⟨t,ht⟩ : S)) (hp ⟨t,ht⟩ g)
  rw [map_prod] at hv
  exact (prod_ne_zero_iff.mpr fun t _ => hn t) hv


end Powers

end Packed

end Holant.Channel.Filtration