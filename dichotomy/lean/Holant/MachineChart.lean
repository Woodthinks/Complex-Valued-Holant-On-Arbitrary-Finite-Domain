import Mathlib.RingTheory.Nullstellensatz

/-!
# Equations for bounded local charts

The coefficients and unknown entries may use any fixed finite index
types. A chart is specified by ring expressions, presented semantically
by compatibility with every ring homomorphism. Evaluating at polynomial
indeterminates recovers the formal expressions. The Nullstellensatz
specializes a solution to any algebraically closed field of coefficients.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart

structure System (A B J : Type) where
  run : ∀ {R : Type} [CommRing R], (A → R) → (B → R) → J → R
  map : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (a : A → R) (x : B → R) (j : J), f (run a x j) = run (f ∘ a) (f ∘ x) j

namespace System
open MvPolynomial

variable {A B J R S : Type} (E : System A B J)

def Holds [CommRing R] (a : A → R) (x : B → R) : Prop := ∀ j, E.run a x j = 0

theorem change [CommRing R] [CommRing S] (f : R →+* S) {a : A → R} {x : B → R}
    (h : E.Holds a x) : E.Holds (f ∘ a) (f ∘ x) := by
  intro j
  rw [← E.map, h j, map_zero]

theorem reflect [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Injective f)
    {a : A → R} {x : B → R} (h : E.Holds (f ∘ a) (f ∘ x)) : E.Holds a x := by
  intro j
  apply hf
  rw [E.map,h j,map_zero]

theorem components {I : Type} {Ω : I → Type} [∀ i, CommRing (Ω i)]
    (a : A → ∀ i, Ω i) (x : B → ∀ i, Ω i) (i : I) (j : J) :
    E.run a x j i = E.run (fun t => a t i) (fun t => x t i) j :=
  E.map (Pi.evalRingHom Ω i) a x j

def polynomial [CommRing S] (a : A → S) (j : J) : MvPolynomial B S :=
  E.run (C ∘ a) X j

theorem evaluate [CommRing S] [CommRing R] [Algebra S R] (a : A → S) (x : B → R) (j : J) :
    aeval x (E.polynomial a j) = E.run ((algebraMap S R) ∘ a) x j := by
  have h := E.map (aeval x : MvPolynomial B S →ₐ[S] R).toRingHom (C ∘ a) X j
  simpa only [polynomial,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,Function.comp_def,aeval_C,aeval_X]
    using h

theorem specialize [Finite B] [Field S] [Field R] [Algebra S R] [IsAlgClosed S]
    (a : A → S) (x : B → R) (h : E.Holds ((algebraMap S R) ∘ a) x) :
    ∃ y : B → S, E.Holds a y := by
  let v : MvPolynomial B S →+* R := (aeval x).toRingHom
  obtain ⟨M,hM,hle⟩ := Ideal.exists_le_maximal (RingHom.ker v) (RingHom.ker_ne_top _)
  obtain ⟨y,hy⟩ := eq_vanishingIdeal_singleton_of_isMaximal S hM
  refine ⟨y,fun j => ?_⟩
  have hj : E.polynomial a j ∈ M := by
    apply hle
    rw [RingHom.mem_ker]
    change aeval x (E.polynomial a j) = (0 : R)
    rw [E.evaluate,h j]
  rw [hy,mem_vanishingIdeal_singleton_iff,E.evaluate] at hj
  exact hj

end System
end Holant.Oracle.Chart
