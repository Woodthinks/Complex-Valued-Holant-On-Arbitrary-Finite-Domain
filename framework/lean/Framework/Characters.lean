import Framework.Summands
import Holant.ResidueIdempotent

/-! Equal complex characters give equivalent finite group actions. The
induction subtracts a nonzero common summand in the original coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework.FiniteAction
open Matrix
variable {G D L : Type} [Group G] [Fintype D] [Fintype L]
  {A : G → Matrix D D ℂ} {B : G → Matrix L L ℂ} {X U : Matrix D L ℂ}
  {Y V : Matrix L D ℂ}

theorem Split.left_zero (s : Split A B X Y) :
    X * rest B (Y*X) 1 = 0 := by
  rw [s.swap.rest_one, Matrix.mul_sub,s.fwd.right, ← Matrix.mul_assoc,s.xyx,sub_self]

theorem Split.right_zero (s : Split A B X Y) :
    rest B (Y*X) 1 * Y = 0 := by
  rw [s.swap.rest_one,Matrix.sub_mul,s.rev.left,s.yxy,sub_self]

theorem Split.cross (s : Split A B X Y)
    (h : Arrow (rest A (X*Y)) (rest B (Y*X)) U) :
    Y*U = 0 ∧ U*Y = 0 := by
  constructor
  · rw [← h.left,← Matrix.mul_assoc,s.swap.left_zero,Matrix.zero_mul]
  · rw [← h.right,Matrix.mul_assoc,s.right_zero,Matrix.mul_zero]

theorem Split.extend (s : Split A B X Y)
    (h : Arrow (rest A (X*Y)) (rest B (Y*X)) U) : Arrow A B (X+U) := by
  obtain ⟨l,r⟩ := s.cross h
  have ha (g : G) : rest A (X*Y) g * U = A g * U := by
    rw [rest,Matrix.sub_mul,Matrix.mul_assoc X,← s.rev.map,Matrix.mul_assoc,
      Matrix.mul_assoc,l,Matrix.mul_zero,Matrix.mul_zero,sub_zero]
  have hb (g : G) : U * rest B (Y*X) g = U * B g := by
    rw [rest, Matrix.mul_sub,← Matrix.mul_assoc,← Matrix.mul_assoc,r,
      Matrix.zero_mul,Matrix.zero_mul,sub_zero]
  constructor
  · rw [Matrix.mul_add,s.fwd.left,← ha,h.left]
  · rw [Matrix.add_mul,s.fwd.right,← hb,h.right]
  · intro g
    rw [Matrix.mul_add,Matrix.add_mul,s.fwd.map,← ha,h.map,hb]

theorem Split.combine (s : Split A B X Y)
    (h : Arrow (rest A (X*Y)) (rest B (Y*X)) U)
    (k : Arrow (rest B (Y*X)) (rest A (X*Y)) V)
    (p : U*V = rest A (X*Y) 1) :
    (X+U)*(Y+V) = A 1 := by
  rw [Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,(s.swap.cross k).1,(s.cross h).2,p,
    s.rest_one,add_zero,zero_add,add_sub_cancel]

variable [Fintype G] [DecidableEq D] [DecidableEq L]

omit [Fintype G] [DecidableEq L] in
theorem Split.rank_drop (s : Split A B X Y) (a : Law A) (hn : X ≠ 0) :
    (rest A (X*Y) 1).rank < (A 1).rank := by
  have e := s.rest_law a 1 1
  rw [one_mul] at e
  have t := a 1 1
  rw [one_mul] at t
  have hq : trace (rest A (X*Y) 1) + trace (X*Y) = trace (A 1) := by
    rw [s.rest_one,trace_sub,sub_add_cancel]
  rw [Oracle.Chart.idempotent_trace _ e, Oracle.Chart.idempotent_trace _ s.idem,
    Oracle.Chart.idempotent_trace _ t, ← Nat.cast_add,Nat.cast_inj] at hq
  have nz : (X*Y).rank ≠ 0 := by
    intro h
    have z := idempotent_of_trace_zero (E := X*Y) s.idem
      (by rw [Oracle.Chart.idempotent_trace _ s.idem,h,Nat.cast_zero])
    exact hn (by rw [← s.xyx,z,Matrix.zero_mul])
  omega

theorem character_induction {A : G → Matrix D D ℂ} {B : G → Matrix L L ℂ}
    (a : Law A) (b : Law B) (t : ∀ g, trace (A g) = trace (B g)) :
    ∃ (X : Matrix D L ℂ) (Y : Matrix L D ℂ),
      Arrow A B X ∧ Arrow B A Y ∧ X*Y=A 1 ∧ Y*X=B 1 := by
  by_cases hn : A 1 = 0
  · have e := b 1 1
    rw [one_mul] at e
    have hb : B 1 = 0 := idempotent_of_trace_zero e (by rw [← t,hn,trace_zero])
    exact ⟨0,0,⟨by simp,by simp,by simp⟩,⟨by simp,by simp,by simp⟩,by simp [hn],by simp [hb]⟩
  · obtain ⟨X,n,h⟩ := common_arrow a b t hn
    obtain ⟨Y,s⟩ := h.split a b
    have drop := s.rank_drop a n
    obtain ⟨U,V,k,u,p,q⟩ := character_induction (s.rest_law a) (s.swap.rest_law b)
      (s.rest_trace t)
    exact ⟨X+U,Y+V,s.extend k,s.swap.extend u,s.combine k u p,s.swap.combine u k q⟩
termination_by (A 1).rank

theorem equiv_of_character (a : Law A) (b : Law B) (ha : A 1 = 1) (hb : B 1 = 1)
    (t : ∀ g, trace (A g) = trace (B g)) :
    ∃ (X : Matrix D L ℂ) (Y : Matrix L D ℂ), X*Y=1 ∧ Y*X=1 ∧ ∀ g, Y*A g*X = B g := by
  obtain ⟨X,Y,x,_,p,q⟩ := character_induction a b t
  rw [ha] at p
  rw [hb] at q
  exact ⟨X,Y,p,q,fun g => by rw [Matrix.mul_assoc,x.map,← Matrix.mul_assoc,q,Matrix.one_mul]⟩

end Holant.Framework.FiniteAction
