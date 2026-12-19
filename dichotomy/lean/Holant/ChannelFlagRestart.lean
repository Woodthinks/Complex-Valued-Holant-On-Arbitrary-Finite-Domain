import Holant.ManySites

/-!
# Minimization in the ambient physical cone

The minimum is taken over available operators in the closure of the
given orbit. This retains the whole family of ordinary tests on a
subsequent change of the local labels.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Many.Restart

open Matrix Finset Pauli Cook.Directed
open scoped Classical MatrixOrder ComplexOrder

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {A : Bundle C} {S : Set (Gate A D)} {T U : Many.Op C D}

def Has (S : Set (Gate A D)) (T : Many.Op C D) : Prop := OpenCone S (root C) (physical T)

theorem Has.generator (T : Many.Op C D) : Has (start T) T :=
  (one_shape (start_gate T)).openCone

omit [DecidableEq D] in
theorem Has.scalar (h : Has S T) (a : ℂ) : Has S (a • T) := OpenCone.smul h a

omit [DecidableEq D] in
theorem physical_mul (T U : Many.Op C D) :
    physical (T * U) = physical T * physical U := by
  ext x y
  simp only [physical,Matrix.of_apply,Matrix.mul_apply]
  exact (line.sum_comp (fun z => T (line x) z * U z (line y))).symm

omit [DecidableEq D] in
theorem Has.mul (h : Has S T) (g : Has S U) : Has S (T * U) := by
  rw [Has,physical_mul]
  exact OpenCone.mul h g

omit [DecidableEq D] in
theorem Has.closed (S : Set (Gate A D)) : IsClosed {T | Has S T} := by
  have hc : Continuous (fun T : Many.Op C D => Interpolation.tab (physical T)) :=
    continuous_pi fun i => continuous_id'.matrix_elem (line i.1) (line i.2)
  exact (Interpolation.hull_closed _).preimage hc

theorem Has.physical [Nonempty D] (H : Pauli.Physical S) (h : Has S T) (hb : Balanced T) :
    Pauli.Physical (start T) where
  identity := start_one T
  ports _ := ⟨()⟩
  adjoint := balanced_start hb
  positive P Q R hr := by
    have he : ∀ M ∈ start T, OpenCone S (root C) M := by
      rintro _ ⟨_|_,rfl⟩
      · obtain ⟨a,ha,e⟩ := realized_one (root C) H.identity H.ports
        exact OpenCone.of_scaled e ha
      exact h
    exact H.positive P Q (OpenCone.substitute he hr)

structure Minimum (S : Set (Gate A D)) (T U : Many.Op C D) : Prop where
  limit : U ∈ closure (orbit T)
  mem : Has S U
  norm : ∀ V ∈ closure (orbit T), Has S V → normSq U ≤ normSq V

theorem Has.minimum (h : Has S T) : ∃ U, Minimum S T U := by
  let F := closure (orbit T) ∩ {V | Has S V}
  let L := F ∩ {U | normSq U ≤ normSq T}
  have hL : IsCompact L := (compact_sublevel _).inter_left (isClosed_closure.inter (Has.closed S))
  have ht : T ∈ L := ⟨⟨subset_closure (mem_orbit T),h⟩,show normSq T ≤ normSq T from le_rfl⟩
  obtain ⟨V,hv,g⟩ := hL.exists_isMinOn ⟨T,ht⟩ norm_cont.continuousOn
  refine ⟨V,hv.1.1,hv.1.2,fun W hw he => ?_⟩
  rcases le_total (normSq W) (normSq T) with h|h
  · exact g (show W ∈ L from ⟨⟨hw,he⟩,h⟩)
  exact (g ht).trans h

theorem Minimum.limit_again (m : Minimum S T U) {V : Many.Op C D}
    (h : V ∈ closure (orbit U)) : V ∈ closure (orbit T) := by
  refine closure_minimal ?_ isClosed_closure h
  rintro _ ⟨g,rfl⟩
  exact translate m.limit g

end Holant.Many.Restart