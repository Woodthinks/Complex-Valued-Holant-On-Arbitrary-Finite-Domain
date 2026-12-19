import Holant.MachineRegisteredCycleWiring
import Mathlib.Logic.Equiv.Set

/-! Zero padding a registered contraction into the uniform carriers of
the numerical transition tables leaves its value unchanged. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer.RegisteredCycle
open scoped Classical

variable {V E A K : Type} {I : V → Type} {D : E → Type} [CommSemiring K]
  (pin : (Σ v, I v) ≃ E × Bool) (spin : ∀ e, D e ↪ A)

abbrev localSpin (v : V) (i : I v) := spin (pin ⟨v,i⟩).1

def padded (row : ∀ v, (∀ i : I v, D (pin ⟨v,i⟩).1) → K) (v : V) (x : I v → A) : K :=
  if h : ∀ i, x i ∈ Set.range (localSpin pin spin v i) then
    row v (fun i => (Equiv.ofInjective _ (localSpin pin spin v i).injective).symm ⟨x i,h i⟩)
  else 0

theorem padded_at (row : ∀ v, (∀ i : I v, D (pin ⟨v,i⟩).1) → K) (v : V)
    (x : ∀ i : I v, D (pin ⟨v,i⟩).1) :
    padded pin spin row v (fun i => localSpin pin spin v i (x i)) = row v x := by
  unfold padded
  rw [dite_eq_left (fun i => ⟨x i,rfl⟩)]
  exact congrArg (row v) (funext fun i => Equiv.ofInjective_symm_apply (localSpin pin spin v i).injective (x i))

variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype A] [∀ e, Fintype (D e)]

theorem padded_contraction (row : ∀ v, (∀ i : I v, D (pin ⟨v,i⟩).1) → K) :
    (∑ x : E → A, ∏ v, padded pin spin row v (fun i => x (pin ⟨v,i⟩).1)) =
      ∑ x : ∀ e, D e, ∏ v, row v (fun i => x (pin ⟨v,i⟩).1) := by
  let good (x : E → A) := ∀ e, x e ∈ Set.range (spin e)
  let pack : (∀ e, D e) ≃ {x // good x} :=
    (Equiv.piCongrRight fun e => Equiv.ofInjective (spin e) (spin e).injective).trans
      ⟨fun x => ⟨fun e => (x e).val,fun e => (x e).property⟩,
        fun x e => ⟨x.val e,x.property e⟩,fun _ => rfl,fun _ => rfl⟩
  let f (x : E → A) := ∏ v, padded pin spin row v (fun i => x (pin ⟨v,i⟩).1)
  have hz (x : E → A) (h : ¬good x) : f x = 0 := by
    obtain ⟨e,he⟩ := not_forall.mp h
    let q := pin.symm (e,false)
    have hq : pin q = (e,false) := pin.apply_symm_apply _
    have hr : ¬∀ i, x (pin ⟨q.1,i⟩).1 ∈ Set.range (localSpin pin spin q.1 i) := by
      intro hg
      have hv := hg q.2
      change x (pin q).1 ∈ Set.range (spin (pin q).1) at hv
      rw [hq] at hv
      exact he hv
    exact Finset.prod_eq_zero (Finset.mem_univ q.1) (by
      unfold padded
      exact dite_eq_right hr)
  change (∑ x, f x) = _
  rw [← Fintype.sum_subtype_add_sum_subtype good f,
    show (∑ x : {x // ¬good x}, f x.val) = 0 from Finset.sum_eq_zero (fun x _ => hz x.val x.property), add_zero]
  symm
  apply Fintype.sum_equiv pack
  intro x
  exact Finset.prod_congr rfl fun v _ => (padded_at pin spin row v (fun i => x (pin ⟨v,i⟩).1)).symm

end Holant.Oracle.Transfer.RegisteredCycle
