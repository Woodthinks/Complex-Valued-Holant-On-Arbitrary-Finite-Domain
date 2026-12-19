import Holant.ChannelFlagEquilibrium

/-!
# Physical site factorization without a prescribed coefficient field

A nonzero product limit over the complex numbers supplies all vertex
kets, their local availability and edge-balance relations. This is the
unrestricted scalar version of the product lemma in ManyUnpack.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Many.Restart

open Matrix Finset Pauli Cook.Directed
open scoped Classical MatrixOrder ComplexOrder

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {S : Set (Gate (root C) D)} {T U : Many.Op C D}

open Holant.Many.Local

variable {W : Type} {I : W → Type} (pin : (Σ v, I v) ≃ C × Bool) [Fintype W]

structure Pure (T : Many.Op C D) where
  scale : ℂ
  live : scale ≠ 0
  ket : ∀ v, (I v → D) → ℂ
  ket_ne : ∀ v, ket v ≠ 0
  eq : ∀ a, unpack pin T a = scale * ∏ v, ket v (a v)


theorem pure_limit [DecidableEq W] [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
    {g : ∀ v, (I v → D) → ℂ} (h : T ∈ closure (orbit (tensor pin g))) (hn : T ≠ 0) :
    Nonempty (Pure pin T) := by
  obtain ⟨a,he⟩ := unpack_ne pin hn
  exact ⟨⟨unpack pin T a, he, Product.factor (unpack pin T) a,Product.factor_ne he,
    Product.decompose (cross_limit pin h) he⟩⟩

variable {pin} (p : Pure pin T)

omit [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem Pure.split (x : C × Bool → D) :
    flat T x = p.scale * ∏ v, p.ket v (fun i => x (vpin pin v i)) := by
  have h := p.eq (layout pin (separate.symm x))
  rw [unpack,Equiv.symm_apply_apply] at h
  refine h.trans (congrArg (p.scale * ·) (Finset.prod_congr rfl fun v _ =>
    congrArg (p.ket v) (funext fun i => ?_)))
  exact congrFun (separate.apply_symm_apply x) (pin ⟨v,i⟩)

variable [DecidableEq W] [∀ v, Fintype (I v)]
  [Nonempty D]

omit [DecidableEq D] in

theorem Pure.block (hn : T ≠ 0) (v : W) :
    ∃ c : ℂ, c ≠ 0 ∧ Change.reduced (flat T) (Select.block (vpin pin v)) =
      c • vecMulVec (p.ket v) (star (p.ket v)) := by
  apply Select.pure _ _ _ (fun x => p.scale * ∏ u ∈ Finset.univ.erase v,
    p.ket u (fun i => x (vpin pin u i))) (flat_ne hn)
  · intro a
    rw [p.split,← Finset.mul_prod_erase _ _ (Finset.mem_univ v),mul_left_comm]
    rfl
  intro a b e
  congr 1
  refine Finset.prod_congr rfl fun u hu => congrArg (p.ket u) (funext fun i => e _ ?_)
  rintro hi
  obtain ⟨j,_,h⟩ := Finset.mem_map.mp hi
  exact (Finset.mem_erase.mp hu).1 (Sigma.mk.inj (pin.injective h)).1.symm


variable [∀ v, DecidableEq (I v)]

theorem Pure.available (hn : T ≠ 0) (H : Physical (start T)) (v) :
    Assembly.Available (fun i => spot D (pin ⟨v,i⟩)) (start T) (p.ket v) := by
  obtain ⟨c,hc,he⟩ := p.block hn v
  exact Select.local_of_product (spot D) (vpin pin v) (flat_available H) hc he

theorem Pure.rho (hn : T ≠ 0) (i : Σ v, I v) :
    ∃ c : ℂ, c ≠ 0 ∧ Select.rho (flat T) (pin i) =
      c • marginal I (fun _ => D) p.ket i := by
  obtain ⟨c,hc,he⟩ := p.block hn i.1
  exact ⟨c,hc,Select.rho_of_block (vpin pin i.1) he i.2⟩


theorem Pure.edge (hn : T ≠ 0) (h : Balanced T) (i) :
    ∃ c : ℂ, c ≠ 0 ∧ (marginal I (fun _ => D) p.ket (other pin i))ᵀ =
      c • marginal I (fun _ => D) p.ket i := by
  obtain ⟨x,hx,e⟩ := p.rho hn i
  obtain ⟨y,hy,f⟩ := p.rho hn (other pin i)
  have hv := rho_edge h (pin i)
  rw [← apply_other,f,transpose_smul,e] at hv
  exact ⟨y⁻¹ * x,mul_ne_zero (inv_ne_zero hy) hx,by
    rw [mul_smul,← hv,inv_smul_smul₀ hy]⟩

def Pure.sites (hn : T ≠ 0) (h : Balanced T) (H : Physical (start T)) :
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


end Holant.Many.Restart