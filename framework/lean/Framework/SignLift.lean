import Framework.SignPlanes

/-! Each state of an input word has two synchronized sign lifts. Coefficient recovery uses the inverse basis, including all coordinates outside the image. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.SignLayer
open Structure

variable {D R Q : Type} [Fintype D] [Fintype R] [Fintype Q] [DecidableEq D] [DecidableEq R]
variable (e : Index D R ≃ Q) {n : ℕ}

def code (R : Type) (s : Bool) (x : Fin n → D) (j : Fin n) : Index D R := .inl (x j,s)

def lift (f : Tensor D n) : Tensor Q n :=
  ∑ s, ∑ x, f x • (basis e).word (code R s x)

theorem value (f : Tensor D n) (y : Fin n → Q) :
    lift e f y=∑ s : Bool, ∑ x, f x * ∏ j, block (e.symm (y j)) (.inl (x j,s)) := by
  simp only [lift,Finset.sum_apply,Pi.smul_apply,smul_eq_mul];rfl

theorem supported (f : Tensor D n) {z : Fin n → Index D R} (k : (basis e).read z (lift e f)≠0) :
    ∃ (s : Bool) (x : Fin n → D), f x≠0 ∧ z=code R s x := by
  rw [lift,map_sum] at k
  obtain ⟨s,_,p⟩ := Finset.exists_ne_zero_of_sum_ne_zero k
  rw [map_sum] at p
  obtain ⟨x,_,q⟩ := Finset.exists_ne_zero_of_sum_ne_zero p
  rw [map_smul,smul_eq_mul,Letters.delta] at q
  exact ⟨s,x,left_ne_zero_of_mul q,by
    by_contra h
    exact (right_ne_zero_of_mul q) (ite_eq_right h)⟩

omit [Fintype D] [DecidableEq D] in
theorem same (R : Type) (hn : 0<n) (s t : Bool) (x y : Fin n → D) :
    code R s x=code R t y ↔ s=t ∧ x=y := by
  constructor
  · intro e
    have k (j) : (x j,s)=(y j,t) := Sum.inl.inj (congrFun e j)
    exact ⟨congrArg Prod.snd (k ⟨0,hn⟩),funext fun j => congrArg Prod.fst (k j)⟩
  rintro ⟨rfl,rfl⟩;rfl

theorem recover (f : Tensor D n) (hn : 0<n) (s : Bool) (x : Fin n → D) :
    (basis e).read (code R s x) (lift e f) = f x := by
  cases s <;> simp [lift,map_sum,Letters.delta,same R hn,mul_ite]

theorem present (f : Tensor D n) (hn : 0<n) (t : f≠0) : lift e f≠0 := by
  obtain ⟨x,k⟩ := Function.ne_iff.mp t
  intro u
  apply k
  rw [← recover e f hn false x,u,map_zero];rfl

end Holant.Framework.SignLayer
