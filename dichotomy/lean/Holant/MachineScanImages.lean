import Holant.MachineFitLift

/-!
# Recovering projections from primal flattenings

The first projection uses the opposite incidence of the same wire.
A later projection uses every old branch at one incidence. Distinct
branches can have the same image. A separator test distinguishes
different images without presupposing an order on the sectors.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Images
open Matrix
variable {A B C J K : Type} [Field K] [Fintype A] [Fintype B]
  {F : Matrix A B K} {G : Matrix A C K} {P : Matrix A A K}

structure Range (F : Matrix A B K) (P : Matrix A A K) : Prop where
  acts : P * F = F
  spans : ∃ V, F * V = P

theorem Range.idem (h : Range F P) : P * P = P := by
  obtain ⟨V,rfl⟩ := h.spans
  rw [← Matrix.mul_assoc,h.acts]

theorem Range.tests (h : Range F P) (U : Matrix A A K) :
    U * F = F ↔ U * P = P := by
  constructor
  · intro hu
    obtain ⟨V,rfl⟩ := h.spans
    rw [← Matrix.mul_assoc,hu]
  intro hu
  exact (congrArg (U * ·) h.acts).symm.trans (by rw [← Matrix.mul_assoc,hu,h.acts])

theorem Range.zeros (h : Range F P) (U : Matrix A A K) :
    U * F = 0 ↔ U * P = 0 := by
  constructor
  · intro hu
    obtain ⟨V,rfl⟩ := h.spans
    rw [← Matrix.mul_assoc,hu,Matrix.zero_mul]
  intro hu
  exact (congrArg (U * ·) h.acts).symm.trans (by rw [← Matrix.mul_assoc,hu,Matrix.zero_mul])

def Align (F : Matrix A B K) (G : Matrix A C K) (Q : Matrix A A K) :=
  (∃ V, F * V = Q) ∧ Qᵀ * G = G

theorem align_unique [Fintype C] (h : Range F P) (k : Range G Pᵀ)
    {Q : Matrix A A K} (r : Align F G Q) : Q = P := by
  have e : P * Q = P := by
    have t := (k.tests Qᵀ).mp r.2
    rw [← Matrix.transpose_mul] at t
    exact Matrix.transpose_injective t
  obtain ⟨V,rfl⟩ := r.1
  rwa [← Matrix.mul_assoc,h.acts] at e

variable {M : J → Matrix A B K} {Q : J → Matrix A A K}

def Separates (M : J → Matrix A B K) (i j : J) :=
  ∃ T : Matrix A A K, T * M i = M i ∧ T * M j = 0

def Rule (M : J → Matrix A B K) (P : Matrix A A K) (i : J) (N : Matrix A A K) :=
  N * P = N ∧ N * M i = M i ∧ ∀ j, Separates M i j → N * M j = 0

structure Scan (M : J → Matrix A B K) (P : Matrix A A K) (Q : J → Matrix A A K) : Prop where
  support : ∀ i, Range (M i) (Q i)
  inside : ∀ i, Q i * P = Q i
  disjoint : ∀ i j, Q i = Q j ∨ Q i * Q j = 0
  complete : ∀ U, (∀ j, U * Q j = 0) → U * P = 0

namespace Scan
variable (h : Scan M P Q) (i : J)
include h

theorem separate (j : J) : Separates M i j ↔ Q i * Q j = 0 := by
  constructor
  · rintro ⟨T,g,r⟩
    rcases h.disjoint i j with e | z
    · have a := ((h.support i).tests T).mp g
      rw [e,((h.support j).zeros T).mp r] at a
      rw [e,← a,Matrix.mul_zero]
    exact z
  intro z
  exact ⟨Q i,(h.support i).acts,((h.support j).zeros _).mpr z⟩

theorem rule : Rule M P i (Q i) :=
  ⟨h.inside i,(h.support i).acts,fun j z =>
    ((h.support j).zeros _).mpr ((h.separate i j).mp z)⟩

theorem unique {N : Matrix A A K} (r : Rule M P i N) : N = Q i := by
  have g : (N - Q i) * P = 0 := by
    apply h.complete
    intro j
    rw [Matrix.sub_mul,sub_eq_zero]
    rcases h.disjoint i j with e | z
    · rw [← e,((h.support i).tests _).mp r.2.1,(h.support i).idem]
    exact (((h.support j).zeros _).mp (r.2.2 _ ((h.separate i j).mpr z))).trans z.symm
  rwa [Matrix.sub_mul,r.1,h.inside,sub_eq_zero] at g

end Scan
end Holant.Oracle.Chart.Images
