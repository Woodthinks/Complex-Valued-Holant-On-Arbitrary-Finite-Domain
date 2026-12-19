import Holant.ManyUnpack
import Holant.ManySlice
import Holant.ManyBundle

/-! Positions of a packed operator and the local pure factors at each vertex. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Cook.Directed Matrix Pauli
variable {C D W : Type} {I : W → Type}

def separate : ((C → D) × (C → D)) ≃ (C × Bool → D) where
  toFun z i := if i.2 then z.2 i.1 else z.1 i.1
  invFun x := (fun c => x (c,false), fun c => x (c,true))
  left_inv _ := rfl
  right_inv x := by funext i; rcases i with ⟨_,_|_⟩ <;> rfl

def flat (T : Op C D) (x : C × Bool → D) := T (fun c => x (c,false)) (fun c => x (c,true))

theorem flat_ne {T : Op C D} (h : T ≠ 0) : flat T ≠ 0 := by
  intro e
  apply h
  ext i j
  exact congrFun e (separate (i,j))

def spot [DecidableEq C] (D : Type) (i : C × Bool) : Placement C D D where
  bundle := Input.bundle (root C) i
  sign _ _ := i.2
  basis := (Input.basis (root C) D i).trans
    { toFun := fun x => x ()
      invFun := fun x _ => x
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

def opposite (i : C × Bool) := (i.1,!i.2)

theorem spot_dual [DecidableEq C] (i : C × Bool) :
    Placement.Order (spot D i).dual (spot D (opposite i)) (Equiv.refl D) := by
  rcases i with ⟨c,_|_⟩ <;> exact ⟨fun _ => Equiv.refl _,fun _ _ => rfl⟩

set_option maxHeartbeats 900000 in
theorem flat_available [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {T : Op C D} (H : Physical (start T)) :
    Assembly.Available (spot D) (start T) (flat T) :=
  by
    have h := Input.generator H (start_gate T)
    rw [Assembly.Available] at h ⊢
    exact (show Assembly.array (spot D) (flat T) =
      Assembly.array (Input.position (root C) D) (Input.array (physical T)) from
        by ext x y; rfl).symm ▸ h

namespace Local
variable (pin : (Σ v, I v) ≃ C × Bool)
def vpin (v : W) : I v ↪ C × Bool :=
  ⟨fun i => pin ⟨v,i⟩, fun _ _ e => eq_of_heq (Sigma.mk.inj (pin.injective e)).2⟩

variable [Fintype W] {T : Op C D} {pin} (p : ProductForm pin T)

theorem ProductForm.split (x : C × Bool → D) :
    flat T x = p.scale * ∏ v, p.ket v (fun i => x (vpin pin v i)) := by
  have h := p.eq (layout pin (separate.symm x))
  rw [unpack,Equiv.symm_apply_apply] at h
  refine h.trans (congrArg (p.scale * ·) (Finset.prod_congr rfl fun v _ =>
    congrArg (p.ket v) (funext fun i => ?_)))
  exact congrFun (separate.apply_symm_apply x) (pin ⟨v,i⟩)

variable [DecidableEq W] [∀ v, Fintype (I v)]
  [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]

theorem ProductForm.block (hn : T ≠ 0) (v : W) :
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

end Local
end Holant.Many
