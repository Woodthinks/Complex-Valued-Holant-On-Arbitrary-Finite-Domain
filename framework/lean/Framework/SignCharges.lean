import Framework.SignLift
import Framework.Support

/-! The charge on active planes is the total signed degree modulo p. The unused coordinates have parity charge. These two invariants exclude all one-port diagrams, including diagrams containing bare wires. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.SignLayer
open Structure

variable {D R Q : Type} [Fintype D] [Fintype R] [Fintype Q] [DecidableEq D] [DecidableEq R]
variable (e : Index D R ≃ Q) (p : ℕ)

def charge (D R : Type) [Fintype D] [Fintype R] :
    Charge.Group (Index D R) →+ ZMod p × ZMod 2 where
  toFun x := (∑ i : D, (x.1 (.inl (i,false)) : ZMod p),∑ j : R, x.2 (.inr j))
  map_zero' := by simp
  map_add' a b := by simp [Finset.sum_add_distrib]

theorem plus (x : D) (s : Bool) :
    charge p D R (Charge.letter flip (.inl (x,s)))=
    ((if s then -1 else 1),0) := by
  cases s <;> simp [charge,Charge.letter,flip]

theorem spare (j : R) :
    charge p D R (Charge.letter flip (.inr j))=(0,1) := by
  simp [charge,Charge.letter,flip]

theorem nonzero (a : 1<p) (j : Index D R) : charge p D R (Charge.letter flip j)≠0 := by
  rcases j with ⟨i,b⟩|r
  · let _ : Fact (1<p) := ⟨a⟩
    rw [plus]
    cases b <;> simp
  rw [spare]
  simp

theorem neutral {n : ℕ} (f : Tensor D n) (a : p ∣ n)
    (x : Fin n → Index D R) (k : (basis e).read x (lift e f)≠0) :
    charge p D R (Charge.total (basis e).τ x)=0 := by
  obtain ⟨s,t,_,rfl⟩ := supported _ _ k
  change charge p D R (∑ j, Charge.letter flip (.inl (t j,s)))=0
  have h : (n : ZMod p)=0 := (ZMod.natCast_eq_zero_iff n p).mpr a
  rw [map_sum]
  simp only [plus,Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  apply Prod.ext <;> simp [nsmul_eq_mul,h]

end Holant.Framework.SignLayer
