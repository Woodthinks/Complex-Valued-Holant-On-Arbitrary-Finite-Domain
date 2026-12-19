import Holant.ClassicalRelations

/-! Physical certificates may be established after extending the residue
field. Their values and indicator functions descend through a single
coefficient subring when the numerical table takes values in the smaller field. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Holant.ClassicalSum.Family
open scoped Classical

variable {A K L : Type} [CommRing A] [IsDomain A] [Field K] [Field L]
  (ρ : A →+* L) (j : K →+* L)

def residueDomain : Subring A := j.range.comap ρ

def residueRange : K ≃+* j.range := RingEquiv.ofBijective j.rangeRestrict
  ⟨fun _ _ h => j.injective (congrArg Subtype.val h),fun ⟨_,x,hx⟩ => ⟨x,Subtype.ext hx⟩⟩

def residueRestrict : residueDomain ρ j →+* K :=
  (residueRange j).symm.toRingHom.comp
    ((ρ.comp (residueDomain ρ j).subtype).codRestrict j.range fun z => z.property)

omit [IsDomain A] in
@[simp] theorem map_residueRestrict (z : residueDomain ρ j) :
    j (residueRestrict ρ j z) = ρ z :=
  congrArg Subtype.val ((residueRange j).apply_symm_apply ⟨ρ z,z.property⟩)

theorem restrict_rationalOrder (v : RationalOrder ρ) : RowTestSupply (residueRestrict ρ j) := by
  let w : RationalOrder (residueRestrict ρ j) := {
    val z := v.val z
    positive z := v.positive z
    cut z := by
      rw [v.cut,← map_residueRestrict ρ j z,map_ne_zero_iff j j.injective]
    add x y hx hy := v.add x y (fun h => hx (Subtype.ext h)) (fun h => hy (Subtype.ext h)) }
  intro X Z _ _ F φ hφ hc hp x y h
  exact w.rowTestSupply F φ hφ hc hp h

variable {σ I : Type} {D : σ → Type} [∀ a,Fintype (D a)] [Fintype I] {s : I → σ}
  (C : Family D) (φ : A →+* ℂ)

omit [Fintype I] [IsDomain A] in
theorem residue_restrict {f : Tuple D s → K}
    (h : C.residue φ ρ s (j ∘ f)) :
    C.residue (φ.comp (residueDomain ρ j).subtype) (residueRestrict ρ j) s f := by
  obtain ⟨g,hg,hg'⟩ := h
  let z (a : Tuple D s) : residueDomain ρ j := ⟨g a,⟨f a,congrFun hg' a⟩⟩
  refine ⟨z,hg,?_⟩
  funext a
  apply j.injective
  rw [Function.comp_apply,map_residueRestrict ρ j]
  exact congrFun hg' a

omit [Fintype I] [IsDomain A] in
theorem realizes_restrict {T : Set (Tuple D s)} (h : (C.integral φ).Realizes ρ s T) :
    (C.integral (φ.comp (residueDomain ρ j).subtype)).Realizes (residueRestrict ρ j) s T := by
  obtain ⟨g,hg,he⟩ := h
  let z (x : Tuple D s) : residueDomain ρ j :=
    ⟨g x,⟨if x ∈ T then 1 else 0,by rw [he]; split <;> simp⟩⟩
  refine ⟨z,hg,fun x => j.injective ?_⟩
  rw [map_residueRestrict ρ j]
  change ρ (g x) = _
  rw [he]
  split <;> simp

end Holant.ClassicalSum.Family
