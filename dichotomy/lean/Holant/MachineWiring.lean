import Holant.MachineWeylTensor
import Holant.QuadraticFrame

/-!
# Opposite ends and the scalar contraction

The left end uses the inverse coordinate change, the right end uses
the transpose of the forward change. Expanding once over all local
positions leaves one Kronecker delta per wire. The incidence
equivalence includes loops and parallel wires without exceptions.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork
open Matrix Oracle.Chart.Weyl

attribute [local instance] portFinite portDecidable
variable {v n : ℕ} {r : Fin v → ℕ} (p : Wiring r n) {D G : Fin n → Type}

def ends (D : Fin n → Type) : (∀ a, State p D a) ≃ (∀ e, Bool → D e) :=
  (((Equiv.piCurry (fun e (_ : Bool) => D e)).symm.trans
    (Equiv.piCongrLeft' (fun k : Σ _ : Fin n, Bool => D k.1) p.symm)).trans
      (Equiv.piCurry (fun a j => Port p D a j))).symm

def assign (x : ∀ e, D e) := fun a => read p x a

theorem ends_assign (x : ∀ e, D e) :
    ends p D (assign p x) = fun e _ => x e := by
  apply (ends p D).eq_symm_apply.mp
  rfl

theorem injective : Function.Injective (assign p (D := D)) := by
  intro x y h
  have e := congrArg (ends p D) h
  rw [ends_assign,ends_assign] at e
  exact funext fun i => congrFun (congrFun e i) false

theorem full (z : ∀ a, State p D a)
    (h : ∀ i, ends p D z i true = ends p D z i false) :
    z ∈ Set.range (assign p (D := D)) := by
  refine ⟨fun i => ends p D z i false,(ends p D).injective ?_⟩
  rw [ends_assign]
  funext i b
  cases b with
  | false => rfl
  | true => exact (h i).symm

variable {k : Type} [Field k] [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)]

theorem identify (f : (∀ a, State p D a) → k) :
    (∑ z, f z * ∏ i, (1 : Matrix (D i) (D i) k) (ends p D z i true) (ends p D z i false)) =
      ∑ x, f (assign p x) := by
  symm
  refine Fintype.sum_of_injective (assign p) (injective p) _ _ ?_ ?_
  · intro z hz
    have bad : ∃ i, ends p D z i true ≠ ends p D z i false := by
      by_contra! h
      exact hz (full p z h)
    obtain ⟨i,hi⟩ := bad
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Matrix.one_apply,ite_eq_right hi]),mul_zero]
  · intro x
    rw [ends_assign]
    simp

variable [∀ e, Fintype (G e)]
  (U : ∀ e, Matrix (D e) (G e) k) (V : ∀ e, Matrix (G e) (D e) k)

def into (a : Fin v) (j : Fin (r a)) : Matrix (Port p G a j) (Port p D a j) k :=
  let u := p ⟨a,j⟩
  if u.2 then (U u.1)ᵀ else V u.1

def out (a : Fin v) (j : Fin (r a)) : Matrix (Port p D a j) (Port p G a j) k :=
  let u := p ⟨a,j⟩
  if u.2 then (V u.1)ᵀ else U u.1

omit [∀ e, Fintype (D e)] [∀ e, Fintype (G e)] [∀ e, DecidableEq (D e)] in
theorem factor (x : ∀ e, G e) (z : ∀ a, State p D a) :
    (∏ a, kron (into p U V a) (read p x a) (z a)) =
      ∏ e, V e (x e) (ends p D z e false) * U e (ends p D z e true) (x e) := by
  let y := ends p D z
  let h := fun u : (Σ _ : Fin n, Bool) =>
    if u.2 then U u.1 (y u.1 true) (x u.1) else V u.1 (x u.1) (y u.1 false)
  have e := Equiv.prod_comp p h
  rw [Fintype.prod_sigma,Fintype.prod_sigma] at e
  have w : z = (ends p D).symm y := ((ends p D).symm_apply_apply z).symm
  conv_lhs => rw [w]
  refine Eq.trans ?_ (e.trans ?_)
  · apply Finset.prod_congr rfl
    intro a _
    rw [kron,Matrix.of_apply]
    apply Finset.prod_congr rfl
    intro j _
    change (if (p ⟨a,j⟩).2 then (U (p ⟨a,j⟩).1)ᵀ else V (p ⟨a,j⟩).1)
      (x (p ⟨a,j⟩).1) (y (p ⟨a,j⟩).1 (p ⟨a,j⟩).2) = _
    unfold h
    cases (p ⟨a,j⟩).2 <;> rfl
  · exact Finset.prod_congr rfl fun i _ => by rw [Fintype.prod_bool,mul_comm]; rfl

end Holant.Quadratic.Mixed.WeylNetwork
