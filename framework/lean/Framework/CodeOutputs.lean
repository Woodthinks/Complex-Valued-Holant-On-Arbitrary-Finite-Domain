import Framework.CodeLaw
import Framework.SmallWords

/-! Small cuts of a wiring satisfying the code law. In arity two
the phase and support give an actual Weyl direction. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.BinaryCode
open Matrix Ports
variable {A D : Type} [Field D] [CharP D 2] {ψ : AddChar D ℂ} {f : Table A D}
variable [DecidableEq A] [Fintype A] {C : Code A} {i j : A}

theorem Law.tied (h : Law ψ C f) (d : Dual C) (n : i ≠ j) (z : bits {i,j} ∈ C)
    {x y} (a : f x ≠ 0) (b : f y ≠ 0) : x i - y i = x j - y j :=
  separate fun π => (d.tied n).mp z _ (h.diff x y a b π)

theorem Law.cut (h : Law ψ C f) (d : Dual C) (n : i ≠ j) (z : bits {i,j} ∈ C) :
    Sep f {i,j} := by
  obtain ⟨b,hb⟩ := h.phase _ z
  have p (x y : A → D) (a : f x ≠ 0) (c : f y ≠ 0) :
      f (paste {i,j} x y) = ψ (b*(x i-y i)) * f y := by
    rw [← hb]
    apply congrArg f
    funext k
    by_cases s : k ∈ ({i,j} : Finset A)
    · have e : x k - y k=x i - y i := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at s
        rcases s with rfl|rfl
        · rfl
        exact (h.tied d n z a c).symm
      simp [bits_val,move,paste,s,← e]
    simp [bits_val,move,paste,s]
  have t (x y) (a : f x*f y ≠ 0) :
      f x*f y=f (paste {i,j} x y)*f (paste {i,j} y x) := by
    obtain ⟨u,v⟩ := mul_ne_zero_iff.mp a
    rw [p x y u v,p y x v u,mul_mul_mul_comm,← ψ.map_add_eq_mul,← mul_add,
      sub_add_sub_cancel,sub_self,mul_zero,ψ.map_zero_eq_one,one_mul,mul_comm]
  intro x y
  by_cases z1 : f x*f y=0
  · by_cases z2 : f (paste {i,j} x y)*f (paste {i,j} y x)=0
    · exact z1.trans z2.symm
    have e (x y : A → D) : paste {i,j} (paste {i,j} x y) (paste {i,j} y x)=x := by
      funext k
      by_cases m : k ∈ ({i,j} : Finset A) <;> simp [paste,m]
    simpa only [e] using (t _ _ z2).symm
  exact t _ _ z1

theorem Law.small (h : Law ψ C f) (d : Dual C) (k : Fintype.card A ≤ 6) :
    Small f Finset.univ := by
  intro i m
  obtain ⟨j,_,e,t⟩ := d.short _ m (by rwa [Finset.card_univ])
    (fun x a => by rw [show mask Finset.univ x=x by ext; simp [mask]];exact a)
  exact ⟨_,Finset.subset_univ {i,j},by simp,by simp [e],h.cut d e t⟩

variable [DecidableEq D]

theorem Law.binary {g : Table Bool D} {L : Code Bool} (h : Law ψ L g) (d : Dual L)
    (ng : g ≠ 0) :
    ∃ a b : D, ∃ c : ℂ, c ≠ 0 ∧ ∀ u v, g (fun i => if i then v else u) =
        c * Weyl.W ψ a b u v := by
  obtain ⟨x,hx⟩ := Function.ne_iff.mp ng
  obtain ⟨b,t⟩ := h.phase _ d.ones
  let a := x false-x true
  let y := fun i : Bool => if i then 0 else a
  have s : y=move 1 (-x true) x := by
    funext i
    cases i <;> simp [move,y,a,sub_eq_add_neg]
  have nz : g y ≠ 0 := by rw [s,t]; exact mul_ne_zero (Weyl.nonzero _ _) hx
  refine ⟨a,b,g y,nz,fun u v => ?_⟩
  simp only [Weyl.W,Matrix.of_apply]
  by_cases e : u=v+a
  · have m : (fun i : Bool => if i then v else u)=move 1 v y := by
      funext i
      cases i <;> simp [move,y,e,add_comm]
    rw [m,t,ite_eq_left e,mul_comm]
  rw [ite_eq_right e,mul_zero]
  by_contra n
  apply e
  have l : u-a=v-0 := by
    apply separate
    intro π
    have m := h.diff _ y n nz π
    have eq := (d _).mp m _ d.ones
    rw [dotProduct,Fintype.sum_bool,Pi.one_apply,Pi.one_apply,one_mul,one_mul,plus_zero] at eq
    exact eq.symm
  rw [sub_zero] at l
  exact sub_eq_iff_eq_add.mp l

end Holant.Framework.BinaryCode
