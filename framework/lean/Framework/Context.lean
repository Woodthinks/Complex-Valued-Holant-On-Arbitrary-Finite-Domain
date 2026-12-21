import Framework.Insertion

/-! Equality as seen by a branching context, including the wire itself. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework.Visible
open Matrix
variable {D E : Type} [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {J : Submodule ℂ (Matrix D D ℂ)} {A B C P : Matrix D D ℂ}

def Admissible (J : Submodule ℂ (Matrix D D ℂ)) (x : Matrix D D ℂ) : Prop :=
  x = 1 ∨ x ∈ J

structure Matches (J : Submodule ℂ (Matrix D D ℂ)) (x y : Matrix D D ℂ) : Prop where
  left : Admissible J x
  right : Admissible J y
  eq : ∀ z ∈ J, trace (x*z) = trace (y*z)

theorem Matches.refl (h : Admissible J A) : Matches J A A :=
  ⟨h,h,fun _ _ => rfl⟩

theorem Matches.wire (h : Represents J P) : Matches J 1 P :=
  ⟨Or.inl rfl,Or.inr h.mem,fun x hx => by rw [one_mul,h.pair _ hx]⟩

theorem Matches.of_radical (ha : A ∈ J) (hb : B ∈ J) (h : A-B ∈ radical J) :
    Matches J A B := by
  refine ⟨Or.inr ha, Or.inr hb, fun z hz => ?_⟩
  have u := h.2 _ hz
  rwa [sub_mul,trace_sub,sub_eq_zero] at u

theorem radical_mul_right (m : ClosedMul J) (ha : A ∈ radical J) (hb : B ∈ J) :
    A*B ∈ radical J :=
  ⟨m _ ha.1 _ hb, fun z hz => by rw [mul_assoc]; exact ha.2 _ (m _ hb _ hz)⟩

theorem radical_mul_left (m : ClosedMul J) (ha : A ∈ J) (hb : B ∈ radical J) :
    A*B ∈ radical J :=
  ⟨m _ ha _ hb.1, fun z hz => by
    rw [← Matrix.trace_mul_cycle B z A,mul_assoc]
    exact hb.2 _ (m _ hz _ ha)⟩

theorem radical_transpose (tr : ∀ x ∈ J, xᵀ ∈ J) (ha : A ∈ radical J) :
    Aᵀ ∈ radical J := by
  refine ⟨tr _ ha.1, fun z hz => ?_⟩
  rw [← trace_transpose,transpose_mul,transpose_transpose,trace_mul_comm]
  exact ha.2 _ (tr _ hz)

theorem Represents.sandwich (hp : Represents J P) (m : ClosedMul J) (hb : B ∈ J) :
    P*B*P-B ∈ radical J := by
  have h := (radical J).add_mem (hp.right m (m _ hp.mem _ hb)) (hp.left m hb)
  rwa [sub_add_sub_cancel] at h

open Bond
variable {f : (E × Bool → D) → ℂ} {M N : E → Matrix D D ℂ}

theorem value_congr (s : Stable f J) (h : ∀ e, Matches J (M e) (N e)) :
    value f M = value f N := by
  let W (t : Finset E) (e : E) := if e ∈ t then M e else N e
  have aux (t : Finset E) : value f (W t) = value f N := by
    induction t using Finset.induction_on with
    | empty => simp [W]
    | @insert e t he ih =>
      have g : W (insert e t) = Function.update (W t) e (M e) := by
        funext a
        by_cases ha : a = e
        · subst a; simp [W]
        · simp [W,ha]
      have mem : cut f (W t) e ∈ J := s _ (by
        intro i
        unfold W
        split
        · exact (h i).left
        · exact (h i).right) _
      rw [g, Bond.update,(h e).eq _ mem, ← ih, close f (W t) e,
        show W t e = N e by simp [W,he]]
  simpa [W] using aux Finset.univ

theorem cut_congr (s : Stable f J) (h : ∀ e, Matches J (M e) (N e)) (e : E) :
    cut f M e - cut f N e ∈ radical J := by
  refine ⟨J.sub_mem (s _ (fun a => (h a).left) _) (s _ (fun a => (h a).right) _),?_⟩
  intro z hz
  rw [sub_mul,trace_sub,sub_eq_zero,trace_mul_comm,trace_mul_comm _ z,
    ← Bond.update, ← Bond.update]
  apply value_congr s
  intro i
  by_cases hi : i = e
  · subst i
    rw [Function.update_self,Function.update_self]
    exact Matches.refl (Or.inr hz)
  · rw [Function.update_of_ne hi,Function.update_of_ne hi]
    exact h i

end Holant.Framework.Visible
