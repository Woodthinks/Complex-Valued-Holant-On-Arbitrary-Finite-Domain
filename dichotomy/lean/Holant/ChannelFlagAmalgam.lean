import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.TensorProduct.Nontrivial

/-!
# Coincidence over a common field

Two parametrizations with the same polynomial relations meet over an
extension whenever their coordinate rings are represented by rings
of functions. Take one minimal prime of the common kernel, lift it on
both sides, and quotient the tensor product of the resulting domains.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Extension


open TensorProduct

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

theorem domains [IsDomain B] [IsDomain C] (f : A →+* B) (g : A →+* C)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ (R : Type) (_ : Field R) (i : B →+* R) (j : C →+* R), ∀ a, i (f a) = j (g a) := by
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  let _ : Nontrivial (B ⊗[A] C) :=
    Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_isDomain A B C hf hg
  obtain ⟨m,hm⟩ := Ideal.exists_maximal (B ⊗[A] C)
  let _ := Ideal.Quotient.field m
  let i : B →ₐ[A] B ⊗[A] C := Algebra.TensorProduct.includeLeft
  let j : C →ₐ[A] B ⊗[A] C := Algebra.TensorProduct.includeRight
  refine ⟨(B ⊗[A] C) ⧸ m,inferInstance,(Ideal.Quotient.mk m).comp i.toRingHom,
    (Ideal.Quotient.mk m).comp j.toRingHom,fun a => ?_⟩
  exact congrArg (Ideal.Quotient.mk m) ((i.commutes a).trans (j.commutes a).symm)

theorem leaves (f : A →+* B) (p : Ideal A) (h : p ∈ (RingHom.ker f).minimalPrimes) :
    ∃ q : Ideal B, q.IsPrime ∧
      ∃ i : (A ⧸ p) →+* (B ⧸ q), Function.Injective i ∧
        ∀ a, i (Ideal.Quotient.mk p a) = Ideal.Quotient.mk q (f a) := by
  obtain ⟨q,hq,_,he⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes (I := ⊥) f p h
  let g := (Ideal.Quotient.mk q).comp f
  have h₀ : RingHom.ker g = p := by
    rw [← he]
    ext a
    simp [RingHom.mem_ker,Ideal.mem_comap,g,Ideal.Quotient.eq_zero_iff_mem]
  have hk : ∀ a, a ∈ p → g a = 0 := fun _ h => RingHom.mem_ker.mp (h₀.symm ▸ h)
  exact ⟨q,hq,Ideal.Quotient.lift p g hk,
    RingHom.lift_injective_of_ker_le_ideal p hk h₀.le,fun a => Ideal.Quotient.lift_mk _ _ _⟩

theorem coincidence [Nontrivial B] (f : A →+* B) (g : A →+* C)
    (h : RingHom.ker f = RingHom.ker g) :
    ∃ (R : Type) (_ : Field R) (i : B →+* R) (j : C →+* R), ∀ a, i (f a) = j (g a) := by
  obtain ⟨p,hp⟩ := Ideal.nonempty_minimalPrimes (RingHom.ker_ne_top f)
  obtain ⟨b,hb,l,hl,he⟩ := leaves f p hp
  obtain ⟨c,hc,r,hr,hf⟩ := leaves g p (h ▸ hp)
  obtain ⟨R,s,i,j,eq⟩ := domains l r hl hr
  refine ⟨R,s,i.comp (Ideal.Quotient.mk b),j.comp (Ideal.Quotient.mk c),fun a => ?_⟩
  specialize eq (Ideal.Quotient.mk p a)
  rwa [he,hf] at eq


end Extension

end Holant.Channel.Filtration