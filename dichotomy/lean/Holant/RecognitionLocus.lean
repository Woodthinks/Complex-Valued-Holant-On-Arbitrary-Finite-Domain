import Holant.RecognitionFormat
import Holant.Noetherian

/-! Polynomial equations for structural tests. Universal quantification
over diagrams gives an arbitrary intersection. Finite alternative cuts
give a finite union. Only at the end are finitely many equations selected. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.Oracle.Recognition
open MvPolynomial _root_.Holant.Directed
open scoped Classical

variable {X ι : Type} {z : X → ι → ℂ} {P Q : X → Prop}

def Locus (z : X → ι → ℂ) (P : X → Prop) : Prop :=
  ∃ (I : Type) (e : I → MvPolynomial ι ℤ),
    ∀ a, P a ↔ ∀ i, eval₂Hom (algebraMap ℤ ℂ) (z a) (e i) = 0

theorem Locus.congr (h : Locus z P) (e : ∀ a, P a ↔ Q a) : Locus z Q := by
  obtain ⟨I,p,hp⟩ := h
  exact ⟨I,p,fun a => (e a).symm.trans (hp a)⟩

theorem Locus.zero (z : X → ι → ℂ) (p : MvPolynomial ι ℤ) :
    Locus z (fun a => eval₂Hom (algebraMap ℤ ℂ) (z a) p = 0) :=
  ⟨Unit,fun _ => p,fun _ => ⟨fun h _ => h,fun h => h ()⟩⟩

theorem Locus.all {J : Type} {R : X → J → Prop} (h : ∀ j, Locus z (fun a => R a j)) :
    Locus z (fun a => ∀ j, R a j) := by
  choose I p hp using h
  refine ⟨Σ j, I j,fun t => p t.1 t.2,fun a => ⟨?_,?_⟩⟩
  · exact fun e t => (hp t.1 a).mp (e t.1) t.2
  · exact fun e j => (hp j a).mpr fun i => e ⟨j,i⟩

theorem Locus.any {J : Type} [Fintype J] {R : X → J → Prop}
    (h : ∀ j, Locus z (fun a => R a j)) : Locus z (fun a => ∃ j, R a j) := by
  choose I p hp using h
  refine ⟨∀ j, I j,fun t => ∏ j, p j (t j),fun a => ⟨?_,?_⟩⟩
  · rintro ⟨j,e⟩ t
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) ((hp j a).mp e (t j))
  · intro e
    by_contra he
    have neg (j : J) : ∃ i, eval₂Hom (algebraMap ℤ ℂ) (z a) (p j i) ≠ 0 :=
      not_forall.mp (fun h => he ⟨j,(hp j a).mpr h⟩)
    choose t ht using neg
    have ht' := e t
    rw [map_prod] at ht'
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => ht j) ht'

theorem Locus.finite [Fintype ι] (h : Locus z P) :
    ∃ L : Finset (MvPolynomial ι ℤ),
      ∀ a, P a ↔ ∀ f ∈ L, eval₂ (algebraMap ℤ ℂ) (z a) f = 0 := by
  obtain ⟨I,p,hp⟩ := h
  obtain ⟨s,hs⟩ := finite_zero_subfamily p
  refine ⟨s.image p,fun a => ?_⟩
  rw [hp,hs,Finset.forall_mem_image]
  rfl

variable {D : Type} [Fintype D] {F : Alphabet D}

theorem Locus.test {R : Input F → Prop} (h : Locus Input.val R) :
    Tests Input.word R := by
  obtain ⟨L,hL⟩ := h.finite
  let v := fun a : Input F => fun f : L => eval₂ (algebraMap ℤ ℂ) a.val f.val = 0
  have known : Tests Input.word v := by
    apply Known.tuple
    intro i
    exact test_equation (access (fun a : Input F => a.table)) (fun a => a.correct) i.val
  apply (known.map (fun x => ∀ i, x i)).iff
  intro a
  exact (show (∀ i, v a i) ↔ ∀ f ∈ L, eval₂ (algebraMap ℤ ℂ) a.val f = 0 from
    ⟨fun e f hf => e ⟨f,hf⟩, fun e i => e _ i.property⟩).trans (hL a).symm

end Holant.Oracle.Recognition
