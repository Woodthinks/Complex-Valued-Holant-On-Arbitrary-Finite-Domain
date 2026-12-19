import Holant.ScalarSandwich
import Holant.ScalarSheetBound
import Holant.ScalarCover

/-! Composition of an edge-labelled cover with a simultaneous
nonvanishing witness. Sheet permutations at the incoming ports
are inverse to the outgoing routing permutation. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Many.Local
open Finset Matrix
open scoped Classical
variable {E V Ω D : Type} {I : V → Type}
    [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] [Fintype Ω] [DecidableEq Ω]
    [Fintype D] [DecidableEq D] [Nonempty D]
    (pin : (Σ v,I v) ≃ E × Bool) (edge : E → Equiv.Perm Ω)

abbrev copies (Ω : Type) (I : V → Type) (v : Ω × V) := I v.2

def liftPin : (Σ v,copies Ω I v) ≃ (Ω × E) × Bool :=
  let u : (Σ v,copies Ω I v) ≃ Ω × (Σ v,I v) :=
    ⟨fun p => (p.1.1,⟨p.1.2,p.2⟩),fun a => ⟨(a.1,a.2.1),a.2.2⟩,fun _ => rfl,fun _ => rfl⟩
  let w : Ω × (E × Bool) ≃ (Ω × E) × Bool :=
    { toFun := fun x => ((if x.2.2 then (edge x.2.1).symm x.1 else x.1,x.2.1),x.2.2)
      invFun := fun x => (if x.2 then edge x.1.2 x.1.1 else x.1.1,x.1.2,x.2)
      left_inv := by rintro ⟨q,e,_|_⟩ <;> simp
      right_inv := by rintro ⟨⟨q,e⟩,_|_⟩ <;> simp }
  u.trans (((Equiv.refl Ω).prodCongr pin).trans w)

def repeatEdge (b : Sheets (Ω × E)) (e : E) : Equiv.Perm (Fin b.n × Ω) where
  toFun x := ((b.wire (x.2,e)).symm x.1, edge e x.2)
  invFun x := (b.wire ((edge e).symm x.2,e) x.1, (edge e).symm x.2)
  left_inv x := by simp
  right_inv x := by simp

def expandSheets (n : ℕ) : (Fin n → Ω × E → D) ≃ ((Fin n × Ω) × E → D) :=
  ⟨fun x a => x a.1.1 (a.1.2,a.2),fun x i a => x ((i,a.1),a.2),fun _ => rfl,fun _ => rfl⟩

variable (f : ∀ v : Ω × V,(I v.2 → D) → ℂ)

omit [DecidableEq D] [Nonempty D] [DecidableEq V] [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] in
theorem repeat_trace (b : Sheets (Ω × E)) :
    trace (tensor (liftPin pin (repeatEdge edge b)) (fun v => f (v.1.2,v.2))) =
      b.value (tensor (liftPin pin edge) f) := by
  rw [trace, value_formula]
  symm
  apply Fintype.sum_equiv (expandSheets b.n)
  intro x
  change (∏ i, ∏ v : Ω × V, f v (layout (liftPin pin edge)
    (x i,fun c => x (b.wire c i) c) v)) =
    ∏ v : (Fin b.n × Ω) × V, f (v.1.2,v.2) (layout (liftPin pin (repeatEdge edge b))
      (expandSheets b.n x,expandSheets b.n x) v)
  simp only [Fintype.prod_prod_type]
  refine prod_congr rfl fun i _ => prod_congr rfl fun q _ => prod_congr rfl fun v _ => ?_
  apply congrArg (f (q,v))
  funext j
  simp only [layout, liftPin, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.coe_fn_mk,
    Prod.map, Equiv.refl_apply, expandSheets, repeatEdge, Equiv.coe_fn_symm_mk]
  cases (pin ⟨v,j⟩).2 <;> rfl

end Holant.Many.Local
