import Holant.ClassicalSites
import Holant.PlacementLayers

/-! Viewing an arbitrary selection of positions as one placement. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many.Select
open Pauli Pauli.Assembly Cook.Directed Matrix

variable {C D J I : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (P : I → Placement C D D) (r : J ↪ I)

abbrev part := Finset.univ.map r

omit [DecidableEq I] [DecidableEq J] [Fintype I] in
theorem mem_part (j) : r j ∈ part r := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩

variable [Nonempty D]

def block : Change.Bundle (fun _ : I => D) (part r) (J → D) where
  read a j := a (r j)
  onto x := by
    classical
    refine ⟨Function.extend r x (fun _ => Classical.arbitrary _),?_⟩
    exact funext fun _ => r.injective.extend_apply _ _ _
  eq a b := by
    constructor
    · intro h i hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      exact congrFun h j
    · exact fun h => funext fun j => h _ (mem_part r j)

def gather (c : C) : (ports P (part r)).port c ≃
    (ports (fun j => P (r j)) Finset.univ).port c :=
  (Equiv.ofBijective
    (fun x : (ports (fun j => P (r j)) Finset.univ).port c =>
      (⟨⟨r x.1.val,mem_part r _⟩,x.2⟩ : (ports P (part r)).port c))
    (by
      constructor
      · rintro ⟨⟨i,hi⟩,x⟩ ⟨⟨j,hj⟩,y⟩ h
        have e : r i = r j := congrArg Subtype.val (Sigma.mk.inj h).1
        obtain rfl := r.injective e
        have : x = y := eq_of_heq (Sigma.mk.inj h).2
        subst y
        rfl
      · rintro ⟨⟨i,hi⟩,x⟩
        obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
        exact ⟨⟨⟨j,Finset.mem_univ j⟩,x⟩,rfl⟩)).symm

def all (R : J → Placement C D D) : Placement C D (J → D) where
  bundle := ports R Finset.univ
  sign c p := (R p.1.val).sign c p.2
  basis :=
    (coordinate R Finset.univ).trans
      { toFun := fun x j => x ⟨j,Finset.mem_univ j⟩
        invFun := fun x j => x j.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

def layout : Layout P (block (D := D) r) (all (fun i => P (r i))) where
  slots := gather P r
  read x y a ha := by
    funext j
    have h (z : State (ports (fun i => P (r i)) Finset.univ) D) :
        pick P (gather P r) z (r j) (mem_part r j) =
        fun c u => z c ⟨⟨j,Finset.mem_univ j⟩,u⟩ := by
      funext c u
      exact congrArg (z c) ((gather P r c).apply_symm_apply ⟨⟨j,Finset.mem_univ j⟩,u⟩)
    have hh := ha (r j) (mem_part r j)
    exact hh.trans (congrArg₂ (P (r j)).view (h x) (h y))

variable [Fintype C] [DecidableEq C] [Fintype D] {A : Bundle C} {S : Set (Gate A D)}

omit [Nonempty D] in
theorem available_iff (R : J → Placement C D D) (g : (J → D) → ℂ) :
    Available R S g ↔ (all R).Allows S (vecMulVec g (star g)) := Iff.rfl

theorem local_of_product {f : (I → D) → ℂ} {g : (J → D) → ℂ} (hf : Available P S f)
    {c : ℂ} (hc : c ≠ 0) (he : Change.reduced f (block r) = c • vecMulVec g (star g)) :
    Available (fun i => P (r i)) S g := by
  have h := (layout P r).marginal hf
  rw [he,Placement.Allows,Placement.encode_smul] at h
  rw [available_iff,Placement.Allows]
  simpa only [inv_smul_smul₀ hc] using OpenCone.smul h c⁻¹

end Holant.Many.Select
