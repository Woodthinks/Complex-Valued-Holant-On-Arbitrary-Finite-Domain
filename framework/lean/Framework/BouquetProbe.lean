import Holant.BinaryColumns
import Mathlib.Tactic.FinCases

/-! A one-vertex directed test. The first pair of ports is separated
and the second pair is kept together. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace Holant.Framework.Bouquet
open _root_.Holant.Directed

def pinOrder : Fin 4 ≃ Ends 1 1 2 where
  toFun := ![.inl 0,.inr (.inl 0),.inr (.inr 0),.inr (.inr 1)]
  invFun
    | .inl _ => 0
    | .inr (.inl _) => 1
    | .inr (.inr j) => if j=0 then 2 else 3
  left_inv := by intro i;fin_cases i <;> rfl
  right_inv := by rintro (i|(i|i)) <;> fin_cases i <;> rfl

def probe : Test 1 1 2 where
  vertices := 1
  edges := 0
  graph := {
    label := fun _ => .tensor false
    pin := (show (Σ _ : Fin 1, Fin 4) ≃ Fin 4 from
      ⟨fun x => x.2,fun i => ⟨0,i⟩,by rintro ⟨a,i⟩;fin_cases a;rfl,fun i => rfl⟩).trans
        (pinOrder.trans (Equiv.emptySum _ _).symm) }
  typed := by intro i; exact Fin.elim0 i

variable {D : Type} [Fintype D] [DecidableEq D]

def rows (T : Four D) : Marginal.Tensor D D (D × D) :=
  fun x y z => T (Cover.args x y z.1 z.2)

theorem read (T : Four D) :
    output probe T (Equiv.funUnique (Fin 1) D).symm
      (Equiv.funUnique (Fin 1) D).symm (finTwoArrowEquiv D).symm = rows T := by
  funext x y z
  let _ : Unique (Fin probe.edges → D) := inferInstanceAs (Unique (Fin 0 → D))
  let _ : Unique (Fin probe.vertices) := inferInstanceAs (Unique (Fin 1))
  rw [output,Wiring.eval,Fintype.sum_unique,Wiring.term,Fintype.prod_unique]
  apply congrArg T
  funext p
  rcases p with ⟨_|_,_|_⟩ <;> rfl

theorem necessary (T : Four D) (b : Directed.Balanced T) (n : T ≠ 0) (h : PassesBase T) :
    Marginal.Pass (rows T) := by
  have m : T ∈ closure (Gauge.orbit T) :=
    subset_closure ⟨_,Gauge.act_identity T⟩
  rw [← read]
  exact h T m b n _ _ _ probe _ _ _ _ _ _

def weighted (H : D → D → ℂ) : Four D := fun x =>
  if x (false,false)=x (false,true) ∧ x (true,false)=x (true,true)
    then H (x (false,false)) (x (true,false)) else 0

theorem balanced (H : D → D → ℂ) : Directed.Balanced (weighted H) := by
  intro a i j
  have z (x y u v : D) (n : x ≠ y) : loop (weighted H) a x y u v=0 := by
    cases a <;> simp [loop,weighted,Cover.args,n]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => ?_
  by_cases p : i=k
  · subst i
    by_cases q : j=k
    · subst j; rfl
    rw [z _ _ _ _ q,z _ _ _ _ (Ne.symm q),star_zero,mul_zero,zero_mul]
  rw [z _ _ _ _ p,z _ _ _ _ (Ne.symm p),star_zero,mul_zero,zero_mul]

end Holant.Framework.Bouquet
