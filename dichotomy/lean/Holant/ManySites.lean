import Holant.ManyVertex
import Holant.ManyRho
import Holant.ClassicalValue

/-! A nonzero physical representative gives a balanced collection of
vertex kets. Contracting them recovers its trace up to the common factor. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many.Local
open Cook.Directed Matrix Pauli
variable {C D W : Type} {I : W → Type} {pin : (Σ v, I v) ≃ C × Bool}
  [Fintype W] [DecidableEq W] [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {T : Op C D} (p : ProductForm pin T)

theorem ProductForm.edge (hn : T ≠ 0) (h : Balanced T) (i) :
    ∃ c : ℂ, c ≠ 0 ∧ (marginal I (fun _ => D) p.ket (other pin i))ᵀ =
      c • marginal I (fun _ => D) p.ket i := by
  obtain ⟨x,hx,e⟩ := p.rho hn i
  obtain ⟨y,hy,f⟩ := p.rho hn (other pin i)
  have hv := rho_edge h (pin i)
  rw [← apply_other,f,transpose_smul,e] at hv
  exact ⟨y⁻¹ * x,mul_ne_zero (inv_ne_zero hy) hx,by
    rw [mul_smul,← hv,inv_smul_smul₀ hy]⟩

def ProductForm.sites (hn : T ≠ 0) (h : Balanced T) (H : Physical (start T)) :
    Sites (start T) I (fun _ => D) where
  σ := other pin
  invol := other_invol pin
  free := other_free pin
  e _ := Equiv.refl _
  cycle _ _ := HEq.rfl
  P v i := spot D (pin ⟨v,i⟩)
  dual i := by
    change Placement.Order (spot D (pin i)).dual (spot D (pin (other pin i))) (Equiv.refl D)
    rw [apply_other]
    exact spot_dual _
  ket := p.ket
  live := p.ket_ne
  available := p.available hn H
  balanced := p.edge hn h

omit [Fintype W] [DecidableEq W] [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D] in
theorem edge_ok (pin : (Σ v, I v) ≃ C × Bool) (x y : C → D) :
    (∀ i : Σ v, I v, layout pin (x,y) i.1 i.2 =
      layout pin (x,y) (other pin i).1 (other pin i).2) ↔ x = y := by
  have e (u : C × Bool) :
      (if u.2 then y u.1 else x u.1) =
        (if (opposite u).2 then y (opposite u).1 else x (opposite u).1) ↔
      x u.1 = y u.1 := by
    rcases u with ⟨c,_|_⟩
    · exact Iff.rfl
    exact eq_comm
  simp only [layout,Equiv.coe_fn_mk,Sigma.eta,apply_other,e]
  constructor
  · exact fun h => funext fun c => by simpa using h (pin.symm (c,false))
  exact fun h i => congrFun h _

theorem ProductForm.value (hn : T ≠ 0) (h : Balanced T) (H : Physical (start T)) :
    p.scale * (p.sites hn h H).value = trace T := by
  let f (a : Assignment I D) := if (∀ i : Σ v, I v, a i.1 i.2 =
      a (other pin i).1 (other pin i).2) then ∏ v, p.ket v (a v) else 0
  change p.scale * ∑ a, f a = trace T
  rw [← (layout pin).sum_comp f,Fintype.sum_prod_type,Finset.mul_sum,trace]
  apply Finset.sum_congr rfl
  intro x _
  have e (y : C → D) : p.scale * f (layout pin (x,y)) = if x = y then T x y else 0 := by
    simp only [f,edge_ok,mul_ite,← p.eq,unpack,Equiv.symm_apply_apply,mul_zero]
  rw [Finset.mul_sum]
  simp only [e,Fintype.sum_ite_eq]
  rfl

end Holant.Many.Local
