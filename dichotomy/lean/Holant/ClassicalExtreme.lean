import Holant.ClassicalImage

/-!
# Extreme slice spaces force terminal matched cuts

Collinear slices leave only one shared coordinate. Surjective slices
leave only one spectator coordinate. These arguments use the concrete
orthonormal frame and apply to singular right marginals.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel ClassicalSum
open scoped MatrixOrder ComplexOrder Kronecker

namespace Center

open MatchedSpace ClassicalSum.Slice

variable {X Y : Type} [Fintype X] [Fintype Y]
  (M : Blocks X Y)

theorem proj_unit (s : M.AB) : M.L.unit s s ≠ 0 := by
  intro hz
  have he := M.L.unit_trace s s
  rw [hz,Matrix.trace_zero,ite_eq_left rfl] at he
  exact zero_ne_one he

theorem diagonal_mem (i : Fin M.n) (a : M.A i) :
    spectator M i a a ∈ slices M.rho := by
  have h := slices_mem M.rho (M.reverse.shared i a a)
  rw [Blocks.rho,contraction_choi,Slice.extract] at h
  exact (slices M.rho).smul_mem_iff (scalar_ne M i a a) |>.mp h

theorem scalar_terminal (hp : ∀ D ∈ slices M.rho,
    D = trace D • Channel.left M.rho) : Terminal M.rho := by
  have hj (i : Fin M.n) (a : M.A i) : spectator M i a a = Channel.left M.rho := by
    have ht : trace (spectator M i a a) = 1 := by
      simp [spectator,Matrix.trace_sum,Matrix.trace_smul,Frame.unit_trace]
    exact (hp _ (diagonal_mem M i a)).trans (by rw [ht,one_smul])
  have hh (i j : Fin M.n) (a : M.A i) (d : M.A j) :
      (⟨i,a⟩ : Tag M) = ⟨j,d⟩ := by
    by_contra hn
    obtain ⟨b⟩ := amplitude_nonempty (M.beta i)
    have hz := annihilate M i j a a d d hn
    rw [hj j d,← hj i a] at hz
    have he := congrArg (· * M.L.unit ⟨i,a,b⟩ ⟨i,a,b⟩) hz
    rw [Matrix.mul_assoc,slice_unit,Matrix.mul_smul,slice_unit,Matrix.zero_mul] at he
    exact smul_ne_zero ((M.beta i).mass_ne_zero b)
      (smul_ne_zero ((M.beta i).mass_ne_zero b) (proj_unit M _)) he
  obtain ⟨i⟩ := amplitude_nonempty M.p
  refine ⟨M,rfl,⟨fun j k => ?_⟩,i,Or.inl ⟨fun a d => ?_⟩⟩
  · obtain ⟨a⟩ := amplitude_nonempty (M.eta j)
    obtain ⟨d⟩ := amplitude_nonempty (M.eta k)
    exact congrArg Sigma.fst (hh j k a d)
  simpa using hh i i a d

abbrev Unshared := Σ i, M.B i

def label (s : M.AB) : Unshared M := ⟨s.1,s.2.2⟩

theorem zero_corner [DecidableEq X] [DecidableEq Y]
    (s t : M.AB) (h : label M s ≠ label M t) (D : Op Y) :
    M.L.unit s s * contraction M.rho D * M.L.unit t t = 0 := by
  rw [expanded]
  simp only [spectator,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a _ =>
    Finset.sum_eq_zero fun d _ => ?_
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  suffices (∑ b : M.B i, (M.beta i).mass b •
      (M.L.unit s s * M.L.unit ⟨i,a,b⟩ ⟨i,d,b⟩ * M.L.unit t t)) = 0 by
    simp only [this,smul_zero]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hs : s = ⟨i,a,b⟩
  · have ht : (⟨i,d,b⟩ : M.AB) ≠ t := fun he => h (by rw [hs,← he]; rfl)
    rw [Frame.unit_mul,ite_eq_left hs,Frame.unit_mul,ite_eq_right ht,smul_zero]
  rw [Frame.unit_mul,ite_eq_right hs,Matrix.zero_mul,smul_zero]

theorem onto_terminal (hf : ∀ D, D ∈ slices M.rho) : Terminal M.rho := by
  classical
  have hh (s t : M.AB) : label M s = label M t := by
    by_contra hn
    obtain ⟨D,hD⟩ := hf (M.L.unit s t)
    change contraction M.rho D = _ at hD
    have he := zero_corner M s t hn D
    rw [hD,Frame.unit_mul,ite_eq_left rfl,Frame.unit_mul,ite_eq_left rfl] at he
    have hz := congrArg (· * M.L.unit t s) he
    rw [Frame.unit_mul,ite_eq_left rfl,Matrix.zero_mul] at hz
    exact proj_unit M _ hz
  obtain ⟨i⟩ := amplitude_nonempty M.p
  refine ⟨M,rfl,⟨fun j k => ?_⟩,i,Or.inr ⟨fun b c => ?_⟩⟩
  · obtain ⟨a⟩ := amplitude_nonempty (M.eta j)
    obtain ⟨d⟩ := amplitude_nonempty (M.eta k)
    obtain ⟨b⟩ := amplitude_nonempty (M.beta j)
    obtain ⟨c⟩ := amplitude_nonempty (M.beta k)
    exact congrArg Sigma.fst (hh ⟨j,a,b⟩ ⟨k,d,c⟩)
  obtain ⟨a⟩ := amplitude_nonempty (M.eta i)
  simpa [label] using hh ⟨i,a,b⟩ ⟨i,a,c⟩

end Center

end Holant.Pauli

