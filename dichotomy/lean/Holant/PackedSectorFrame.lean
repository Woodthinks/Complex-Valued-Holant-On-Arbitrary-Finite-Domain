import Holant.PackedBlockSum

/-! A pair of rectangular frames can replace a fibre of the old wire
coordinates by its active coordinates. The two orientations are paired
by a left inverse, including on wires whose ends are at the same site. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration.Physical
open scoped Classical

variable {K C W : Type} {I : W → Type} (pin : (Σ v, I v) ≃ C × Bool) {A B : C → Type}

private def endsEquiv (B : C → Type) :
    (∀ e, B e × B e) ≃ (∀ v i, B (pin ⟨v,i⟩).1) :=
  (Equiv.piCongrRight fun e => Equiv.boolArrowEquivProd (B e)).symm.trans
    ((Equiv.piCurry (fun e (_ : Bool) => B e)).symm.trans
      ((Equiv.piCongrLeft (fun p : (Σ _ : C, Bool) => B p.1)
        (pin.trans (Equiv.sigmaEquivProd C Bool).symm)).symm.trans
          (Equiv.piCurry (fun v i => B (pin ⟨v,i⟩).1))))

private theorem endsEquiv_apply (y : ∀ e, B e × B e) (v : W) (i : I v) :
    endsEquiv pin B y v i = if (pin ⟨v,i⟩).2 then (y (pin ⟨v,i⟩).1).2 else (y (pin ⟨v,i⟩).1).1 := rfl

private theorem endsEquiv_diagonal (y : ∀ e, B e) :
    endsEquiv pin B (fun e => (y e,y e)) = fun v i => y (pin ⟨v,i⟩).1 := by
  funext v i
  rw [endsEquiv_apply, ite_self]

variable [Field K] [Fintype C] [Fintype W] [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [∀ e, Fintype (A e)] [∀ e, Fintype (B e)]

theorem contraction_frames
    (M : ∀ e, Bool → A e → B e → K)
    (F : ∀ v, (∀ i : I v, A (pin ⟨v,i⟩).1) → K)
    (G : ∀ v, (∀ i : I v, B (pin ⟨v,i⟩).1) → K)
    (paired : ∀ e i j, (∑ a, M e false a i * M e true a j) = if i = j then 1 else 0)
    (expand : ∀ v x, F v x = ∑ y, G v y *
      ∏ i, M (pin ⟨v,i⟩).1 (pin ⟨v,i⟩).2 (x i) (y i)) :
    (∑ x : ∀ e, A e, ∏ v, F v (fun i => x (pin ⟨v,i⟩).1)) =
      ∑ y : ∀ e, B e, ∏ v, G v (fun i => y (pin ⟨v,i⟩).1) := by
  simp_rw [expand]
  simp only [Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [← (endsEquiv pin B).sum_comp]
  have rearrange (x : ∀ e, A e) (y : ∀ e, B e × B e) :
      (∏ v, ∏ i, M (pin ⟨v,i⟩).1 (pin ⟨v,i⟩).2 (x (pin ⟨v,i⟩).1)
        (endsEquiv pin B y v i)) =
      ∏ e, M e true (x e) (y e).2 * M e false (x e) (y e).1 := by
    let kernel (p : C × Bool) := M p.1 p.2 (x p.1)
      (if p.2 then (y p.1).2 else (y p.1).1)
    trans ∏ v : (Σ v, I v), kernel (pin v)
    · rw [Fintype.prod_sigma]
      exact Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun i _ => by
        rw [endsEquiv_apply]
    rw [pin.prod_comp kernel, Fintype.prod_prod_type]
    simp only [kernel,Fintype.prod_bool,ite_true,Bool.false_eq_true,ite_false]
  have reduce (y : ∀ e, B e × B e) :
      (∑ x : ∀ e, A e, ∏ v, ∏ i, M (pin ⟨v,i⟩).1 (pin ⟨v,i⟩).2 (x (pin ⟨v,i⟩).1)
        (endsEquiv pin B y v i)) = if ∀ e, (y e).1 = (y e).2 then 1 else 0 := by
    simp only [rearrange, mul_comm (M _ true _ _)]
    rw [← Fintype.prod_sum (κ := A) (fun e a => M e false a (y e).1 * M e true a (y e).2)]
    simp only [paired, Fintype.prod_ite_zero, Finset.prod_const_one]
  simp only [reduce,mul_ite,mul_zero,mul_one]
  let diag : (∀ e, B e) ≃ {y : (∀ e, B e × B e) // ∀ e, (y e).1 = (y e).2} := {
    toFun y := ⟨fun e => (y e,y e),fun _ => rfl⟩
    invFun y e := (y.val e).1
    left_inv _ := rfl
    right_inv y := Subtype.ext (funext fun e => Prod.ext rfl (y.property e)) }
  rw [← Finset.sum_filter, Finset.sum_subtype _ (by simp : ∀ y : (∀ e, B e × B e),
    y ∈ Finset.univ.filter (fun z => ∀ e, (z e).1 = (z e).2) ↔ ∀ e, (y e).1 = (y e).2)]
  rw [← diag.sum_comp]
  simp only [diag, Equiv.coe_fn_mk, endsEquiv_diagonal]

end Holant.Channel.Filtration.Physical

namespace Holant.Channel.Filtration.Data
open Matrix
open scoped Classical

variable {D : Type} [Fintype D] (d : Data D) (b : d.C → D)
  {B : d.C → Type} [∀ e, Fintype (B e)]

abbrev FibreSlot (e : d.C) := Fiber.Slot d.K (d.label e) (b e)

theorem sectorValue_frames
    (U : ∀ e, Matrix (d.FibreSlot b e) (B e) d.K)
    (V : ∀ e, Matrix (B e) (d.FibreSlot b e) d.K)
    (h : ∀ e, V e * U e = 1)
    (G : ∀ v, (∀ i : d.I v, B (Physical.edge d.pin v i)) → d.K)
    (expand : ∀ v (x : ∀ i : d.I v, d.FibreSlot b (Physical.edge d.pin v i)), d.table v (fun i =>
      Fiber.coord d.K (d.label (Physical.edge d.pin v i)) (b (Physical.edge d.pin v i)) (x i)) =
      ∑ y, G v y * ∏ i, if Physical.dual d.pin v i then
        V (Physical.edge d.pin v i) (y i) (x i) else U (Physical.edge d.pin v i) (x i) (y i)) :
    d.sectorValue b = ∑ y : ∀ e, B e, ∏ v, G v (fun i => y (Physical.edge d.pin v i)) := by
  let M (e : d.C) (s : Bool) (x : d.FibreSlot b e) (y : B e) : d.K :=
    if s then V e y x else U e x y
  exact Physical.contraction_frames d.pin M _ G
    (fun e i j => by
      have he := congrArg (fun A : Matrix (B e) (B e) d.K => A j i) (h e)
      change (V e * U e) j i = (1 : Matrix (B e) (B e) d.K) j i at he
      simpa only [M, Bool.false_eq_true, ite_false, ite_true, Matrix.mul_apply,
        Matrix.one_apply, mul_comm, eq_comm] using he) expand

end Holant.Channel.Filtration.Data
