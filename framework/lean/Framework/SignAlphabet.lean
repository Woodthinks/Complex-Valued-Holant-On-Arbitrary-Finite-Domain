import Framework.SignCharges
import Framework.SignCut
import Framework.SignCoefficients

/-! The sign lift of a finite algebraic alphabet. Two distinct signed words survive on each proper cut. Every arity divisible by one common modulus greater than one forces the unary space to vanish. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.SignLayer
open Structure

open scoped ComplexConjugate
variable {D R Q : Type} [Fintype D] [Fintype R] [Fintype Q] [DecidableEq D] [DecidableEq R]
variable (e : Index D R ≃ Q) (F : Alphabet D)

def alphabet : Alphabet Q where
  count := F.count
  arity := F.arity
  entry i := lift e (F.entry i)
  algebraic i := algebraic e _ (F.algebraic i)

theorem input (i : Fin F.count) (h : 0<F.arity i) (a : F.entry i≠0) :
    Indecomposable ((alphabet e F).entry i) := indecomposable e _ h a

theorem is_real (a : ∀ i x, conj (F.entry i x)=F.entry i x)
    (i : Fin F.count) (x : Fin (F.arity i) → Q) :
    conj ((alphabet e F).entry i x)=(alphabet e F).entry i x := real e _ (a i) x

variable (p : ℕ)

theorem vanishes (k : ∀ i, p ∣ F.arity i) {c : Charge.Group (Index D R)}
    (h : c ∈ (basis e).charges (alphabet e F)) : charge p D R c=0 := by
  induction h using AddSubmonoid.closure_induction with
  | zero => exact map_zero _
  | add _ _ _ _ a b => rw [map_add,a,b,add_zero]
  | mem _ m =>
    obtain ⟨i,x,t,rfl⟩ := m
    exact neutral e p (F.entry i) (k i) x t

theorem no_unary [DecidableEq Q] (a : 1<p) (k : ∀ i, p ∣ F.arity i) {B : Type}
    [Fintype B] [Unique B] (G : Diagram (alphabet e F) B) : G.eval=0 := by
  classical
  rw [← (basis e).expand G.eval]
  refine Finset.sum_eq_zero fun x _ => ?_
  suffices (basis e).read x G.eval=0 from by rw [this,zero_smul]
  by_contra t
  have v := vanishes e F p k (Letters.necessary G t)
  rw [Charge.total,Fintype.sum_unique] at v
  exact nonzero p a _ v

end Holant.Framework.SignLayer
